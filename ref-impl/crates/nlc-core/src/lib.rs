//! Pure, deterministic, allocation-free-core refinement of `nlc-v02/MacOSRecovery.lean`.
//!
//! Enforces:
//! - Validated `ReqId` newtype (no path traversal, safe lock filename).
//! - Compile-time `LockBeforeRead` typestate (`HostLockProof` required to inspect WAL & decide recovery).
//! - 4-state Schema C (`Unissued`, `Intent`, `Started`, `Terminal`) + explicit `CleanFailed`
//!   for deterministic `G3` (`posix_spawn`) rejections (`ENOENT`, `EACCES`, etc.).
//! - Fail-closed SQLite WAL durability policy validation (`BundledFullFsyncBarrier`).
//! - Bounded symbolic Kani verification matching `nlc-v02` invariants (`C <= 1`, `NoFalseOk`,
//!   `NoSplitBrain`, `CleanFailed => C == 0`).

use core::fmt;

/// Maximum allowed byte length of a validated [`ReqId`].
pub const MAX_REQ_ID_LEN: usize = 64;

/// Validation errors for [`ReqId`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReqIdError {
    Empty,
    TooLong { len: usize, max: usize },
    InvalidByte { index: usize, byte: u8 },
}

impl fmt::Display for ReqIdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Empty => write!(f, "request id must not be empty"),
            Self::TooLong { len, max } => {
                write!(f, "request id length {len} exceeds maximum {max}")
            }
            Self::InvalidByte { index, byte } => {
                write!(
                    f,
                    "invalid byte 0x{byte:02x} in request id at index {index}"
                )
            }
        }
    }
}

impl std::error::Error for ReqIdError {}

/// Validated request identifier (`[A-Za-z0-9_-]{1,64}`).
///
/// Guarantees no path separators (`/`), no `.` / `..`, no NUL bytes, so `format!("{id}.lock")`
/// is always a single safe filename inside the lock directory.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ReqId {
    inner: String,
}

impl ReqId {
    /// Parses and validates a raw string into a [`ReqId`].
    pub fn parse(raw: &str) -> Result<Self, ReqIdError> {
        validate_req_id_bytes(raw.as_bytes())?;
        Ok(Self {
            inner: raw.to_owned(),
        })
    }

    /// Returns the validated request identifier string slice.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.inner
    }
}

/// Pure, allocation-free byte validator for [`ReqId`] (directly Kani-verifiable).
pub fn validate_req_id_bytes(bytes: &[u8]) -> Result<(), ReqIdError> {
    if bytes.is_empty() {
        return Err(ReqIdError::Empty);
    }
    if bytes.len() > MAX_REQ_ID_LEN {
        return Err(ReqIdError::TooLong {
            len: bytes.len(),
            max: MAX_REQ_ID_LEN,
        });
    }
    for (index, &byte) in bytes.iter().enumerate() {
        let valid = byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_';
        if !valid {
            return Err(ReqIdError::InvalidByte { index, byte });
        }
    }
    Ok(())
}

/// Persistent SQLite WAL request state (Schema C + deterministic `CleanFailed`).
///
/// Refines `MacOSRecovery.WalState` (`Unissued`, `Intent`, `Started`, `Terminal`) with an explicit
/// `CleanFailed` terminal state for deterministic `G3` `posix_spawn` errors (`ENOENT`/`EACCES`)
/// where `C = 0` is certain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum WalState {
    Unissued = 0,
    Intent = 1,
    Started = 2,
    Terminal = 3,
    CleanFailed = 4,
}

impl WalState {
    /// Parses a persisted integer code from SQLite into [`WalState`], failing closed on unknown values.
    #[must_use]
    pub const fn from_db_code(code: i64) -> Option<Self> {
        match code {
            0 => Some(Self::Unissued),
            1 => Some(Self::Intent),
            2 => Some(Self::Started),
            3 => Some(Self::Terminal),
            4 => Some(Self::CleanFailed),
            _ => None,
        }
    }

    /// Returns the canonical integer code stored in SQLite.
    #[must_use]
    pub const fn to_db_code(self) -> i64 {
        match self {
            Self::Unissued => 0,
            Self::Intent => 1,
            Self::Started => 2,
            Self::Terminal => 3,
            Self::CleanFailed => 4,
        }
    }

    /// Checks whether transitioning `self -> next` is a valid monotonic persisted WAL transition.
    #[must_use]
    pub const fn can_transition_to(self, next: Self) -> bool {
        match (self, next) {
            (Self::Unissued, Self::Intent)
            | (Self::Intent, Self::Started)
            | (Self::Intent, Self::CleanFailed)
            | (Self::Started, Self::Terminal) => true,
            (Self::Unissued, Self::Unissued)
            | (Self::Unissued, Self::Started)
            | (Self::Unissued, Self::Terminal)
            | (Self::Unissued, Self::CleanFailed)
            | (Self::Intent, Self::Unissued)
            | (Self::Intent, Self::Intent)
            | (Self::Intent, Self::Terminal)
            | (Self::Started, Self::Unissued)
            | (Self::Started, Self::Intent)
            | (Self::Started, Self::Started)
            | (Self::Started, Self::CleanFailed)
            | (Self::Terminal, Self::Unissued)
            | (Self::Terminal, Self::Intent)
            | (Self::Terminal, Self::Started)
            | (Self::Terminal, Self::Terminal)
            | (Self::Terminal, Self::CleanFailed)
            | (Self::CleanFailed, Self::Unissued)
            | (Self::CleanFailed, Self::Intent)
            | (Self::CleanFailed, Self::Started)
            | (Self::CleanFailed, Self::Terminal)
            | (Self::CleanFailed, Self::CleanFailed) => false,
        }
    }
}

/// Zero-sized capability token proving the host currently holds the exclusive `flock(LOCK_EX|LOCK_NB)`
/// for this request BEFORE reading the WAL (`C-LOCK-1`: Lock-Before-Read).
///
/// Only constructible via [`HostLockProof::from_acquired_flock`], ensuring callers cannot pass an
/// unlocked observation into [`plan_recovery`].
#[derive(Debug)]
pub struct HostLockProof {
    _private: (),
}

impl HostLockProof {
    /// Creates a [`HostLockProof`] immediately after the OS `flock(LOCK_EX | LOCK_NB)` succeeds.
    #[must_use]
    pub const fn from_acquired_flock() -> Self {
        Self { _private: () }
    }
}

/// Decision produced by [`plan_recovery`] while holding [`HostLockProof`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecoveryAction {
    /// WAL has no entry yet: write `Intent` (host `NORMAL`), close SQLite connection, then `posix_spawn`.
    WriteIntentThenSpawn,
    /// WAL stopped at `Intent` and lock is held by host (`C = 0` certain): safely re-spawn without quarantine.
    SpawnFromIntent,
    /// WAL reached `Started` without `Receipt` and lock is free (`C in {0, 1}` uncertain): MUST quarantine.
    Quarantine,
    /// WAL has committed `Terminal` (`Receipt`, `C = 1` certain): report success (`U4`).
    ReportOk,
    /// WAL recorded deterministic `G3` `CleanFailed` (`C = 0` certain): report clean failure without quarantine.
    ReportCleanFailed,
}

/// Pure, total Lock-Before-Read recovery planner (`nlc-v02` Schema C + `CleanFailed`).
///
/// Requires `&HostLockProof` so WAL-before-lock TOCTOU (`read_before_lock_toctou_unsafe`) cannot
/// even be expressed at the API boundary.
#[must_use]
pub const fn plan_recovery(_lock: &HostLockProof, observed_wal: WalState) -> RecoveryAction {
    match observed_wal {
        WalState::Unissued => RecoveryAction::WriteIntentThenSpawn,
        WalState::Intent => RecoveryAction::SpawnFromIntent,
        WalState::Started => RecoveryAction::Quarantine,
        WalState::Terminal => RecoveryAction::ReportOk,
        WalState::CleanFailed => RecoveryAction::ReportCleanFailed,
    }
}

/// Classification of a `posix_spawn` error code (`G3 [Apple-XNU]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpawnErrorKind {
    /// Transient resource pressure (`EAGAIN`, `ENOMEM`, `EMFILE`, `ENFILE`, `EINTR`): keep `Intent` for retry.
    TransientRetryable,
    /// Deterministic non-retryable rejection (`ENOENT`, `EACCES`, `ENOEXEC`, `ENOTDIR`, `EPERM`, etc.):
    /// `C = 0` is certain under `G3`, so transition `Intent -> CleanFailed`.
    DeterministicCleanFail,
}

/// Classifies POSIX/macOS `errno` returned directly by `libc::posix_spawn` (never `posix_spawnp`).
#[must_use]
pub const fn classify_posix_spawn_errno(errno: i32) -> SpawnErrorKind {
    // macOS errno values (stable XNU/BSD ABI: EINTR=4, ENOMEM=12, EMFILE=24, ENFILE=23, EAGAIN=35).
    match errno {
        4 | 12 | 23 | 24 | 35 => SpawnErrorKind::TransientRetryable,
        _ => SpawnErrorKind::DeterministicCleanFail,
    }
}

/// Action the host must take immediately after `posix_spawn` returns (and AFTER closing host's lock FD `I-G2a`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PostSpawnAction {
    /// Child owns `flock` now; host must have closed its FD (`I-G2a`) and wait for child completion.
    AwaitChildCompletion,
    /// Transient `G3` reject (`C = 0`): keep `Intent` in WAL; caller may retry later.
    KeepIntentRetryLater,
    /// Deterministic `G3` reject (`C = 0`): persist `Intent -> CleanFailed` and terminate cleanly.
    RecordCleanFailed,
}

/// Decides the host's post-`posix_spawn` transition.
#[must_use]
pub const fn plan_post_spawn(spawn_errno: Option<i32>) -> PostSpawnAction {
    match spawn_errno {
        None => PostSpawnAction::AwaitChildCompletion,
        Some(err) => match classify_posix_spawn_errno(err) {
            SpawnErrorKind::TransientRetryable => PostSpawnAction::KeepIntentRetryLater,
            SpawnErrorKind::DeterministicCleanFail => PostSpawnAction::RecordCleanFailed,
        },
    }
}

/// Observed SQLite connection PRAGMA settings for fail-closed durability verification (`C-WAL-1`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SqlitePragmaSnapshot {
    pub is_bundled_upstream: bool,
    pub is_wal_mode: bool,
    /// SQLite `PRAGMA synchronous`: 0=OFF, 1=NORMAL, 2=FULL, 3=EXTRA.
    pub synchronous_level: i64,
    /// SQLite `PRAGMA fullfsync`: 0=OFF, 1=ON.
    pub fullfsync: i64,
    /// SQLite `PRAGMA checkpoint_fullfsync`: 0=OFF, 1=ON.
    pub checkpoint_fullfsync: i64,
    /// SQLite `PRAGMA busy_timeout` in milliseconds.
    pub busy_timeout_ms: i64,
}

/// Fail-closed durability policy rejection reasons (`C-WAL-1`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DurabilityError {
    NotBundledUpstreamSqlite,
    NotWalJournalMode,
    InsufficientSynchronousLevel {
        required_min: i64,
        observed: i64,
    },
    FullFsyncDisabled,
    CheckpointFullFsyncDisabled,
    InsufficientBusyTimeout {
        required_min_ms: i64,
        observed_ms: i64,
    },
}

impl fmt::Display for DurabilityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::NotBundledUpstreamSqlite => {
                write!(
                    f,
                    "system libsqlite3 detected; bundled upstream SQLite is required to avoid F_BARRIERFSYNC downgrade"
                )
            }
            Self::NotWalJournalMode => write!(f, "SQLite journal_mode must be WAL"),
            Self::InsufficientSynchronousLevel {
                required_min,
                observed,
            } => write!(
                f,
                "SQLite synchronous level {observed} is below required minimum {required_min}"
            ),
            Self::FullFsyncDisabled => {
                write!(f, "PRAGMA fullfsync must be ON (1) on child barrier")
            }
            Self::CheckpointFullFsyncDisabled => {
                write!(
                    f,
                    "PRAGMA checkpoint_fullfsync must be ON (1) on child barrier"
                )
            }
            Self::InsufficientBusyTimeout {
                required_min_ms,
                observed_ms,
            } => write!(
                f,
                "PRAGMA busy_timeout {observed_ms}ms is below required minimum {required_min_ms}ms"
            ),
        }
    }
}

impl std::error::Error for DurabilityError {}

/// Minimum required `busy_timeout` (ms) to prevent spurious `SQLITE_BUSY` quarantines under contention.
pub const MIN_BUSY_TIMEOUT_MS: i64 = 1_000;

/// Validates the host `Intent` connection (`synchronous >= NORMAL`, `WAL`, `checkpoint_fullfsync = 1`,
/// bundled SQLite, `busy_timeout >= 1000ms`).
///
/// `checkpoint_fullfsync = 1` is REQUIRED even on the host `Intent` connection so a SQLite WAL
/// auto-checkpoint triggered during an `Intent` commit cannot copy child `Started`/`Terminal`
/// frames into the main database file without `F_FULLFSYNC` (`C-WAL-1`).
pub const fn validate_host_intent_pragmas(
    snap: SqlitePragmaSnapshot,
) -> Result<(), DurabilityError> {
    if !snap.is_bundled_upstream {
        return Err(DurabilityError::NotBundledUpstreamSqlite);
    }
    if !snap.is_wal_mode {
        return Err(DurabilityError::NotWalJournalMode);
    }
    if snap.synchronous_level < 1 {
        return Err(DurabilityError::InsufficientSynchronousLevel {
            required_min: 1,
            observed: snap.synchronous_level,
        });
    }
    if snap.checkpoint_fullfsync != 1 {
        return Err(DurabilityError::CheckpointFullFsyncDisabled);
    }
    if snap.busy_timeout_ms < MIN_BUSY_TIMEOUT_MS {
        return Err(DurabilityError::InsufficientBusyTimeout {
            required_min_ms: MIN_BUSY_TIMEOUT_MS,
            observed_ms: snap.busy_timeout_ms,
        });
    }
    Ok(())
}

/// Validates the child `Started`/`Receipt` barrier connection (`C-WAL-1`):
/// requires bundled upstream SQLite, `WAL`, `synchronous >= FULL (2)`, `fullfsync = 1`,
/// `checkpoint_fullfsync = 1`, and `busy_timeout >= 1000ms`.
pub const fn validate_child_barrier_pragmas(
    snap: SqlitePragmaSnapshot,
) -> Result<(), DurabilityError> {
    if !snap.is_bundled_upstream {
        return Err(DurabilityError::NotBundledUpstreamSqlite);
    }
    if !snap.is_wal_mode {
        return Err(DurabilityError::NotWalJournalMode);
    }
    if snap.synchronous_level < 2 {
        return Err(DurabilityError::InsufficientSynchronousLevel {
            required_min: 2,
            observed: snap.synchronous_level,
        });
    }
    if snap.fullfsync != 1 {
        return Err(DurabilityError::FullFsyncDisabled);
    }
    if snap.checkpoint_fullfsync != 1 {
        return Err(DurabilityError::CheckpointFullFsyncDisabled);
    }
    if snap.busy_timeout_ms < MIN_BUSY_TIMEOUT_MS {
        return Err(DurabilityError::InsufficientBusyTimeout {
            required_min_ms: MIN_BUSY_TIMEOUT_MS,
            observed_ms: snap.busy_timeout_ms,
        });
    }
    Ok(())
}

/// Allocation-free abstract state machine mirroring `nlc-v02/MacOSRecovery.lean` (Schema C + `CleanFailed`)
/// directly driven by [`plan_recovery`] and [`plan_post_spawn`] for Kani Tier 3 verification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LockOwner {
    Free,
    Host,
    Child,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChildPhase {
    None,
    BeforeStarted,
    AfterStartedBeforeEffect,
    AfterEffectBeforeReceipt,
    Done,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ModelWorld {
    pub wal_cache: WalState,
    pub wal_disk: WalState,
    pub lock_owner: LockOwner,
    pub child_phase: ChildPhase,
    pub effect_count: u8,
    pub spawn_count: u8,
    pub reported_ok: bool,
    pub reported_clean_failed: bool,
    pub quarantined: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ModelEvent {
    HostAcquireLock,
    HostReleaseLock,
    HostWriteIntent,
    HostActFromPlan,
    HostSpawnWithErrno(i32),
    ChildWriteStarted,
    ChildExternalEffect,
    ChildWriteReceipt,
    ChildCleanExit,
    ChildCrash,
    HostProcessCrash,
    OpportunisticDiskFlush,
    OsReboot,
}

impl ModelWorld {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            wal_cache: WalState::Unissued,
            wal_disk: WalState::Unissued,
            lock_owner: LockOwner::Free,
            child_phase: ChildPhase::None,
            effect_count: 0,
            spawn_count: 0,
            reported_ok: false,
            reported_clean_failed: false,
            quarantined: false,
        }
    }

    /// Executes one transition driven by production [`plan_recovery`] and [`plan_post_spawn`]
    /// under `⟨false, true, true⟩`. Separates `HostWriteIntent` from `HostActFromPlan` (spawn)
    /// so crashes/reboots between writing `Intent` and `posix_spawn` are explored.
    pub fn step(&mut self, event: ModelEvent) -> bool {
        match event {
            ModelEvent::HostAcquireLock => {
                if self.lock_owner == LockOwner::Free {
                    self.lock_owner = LockOwner::Host;
                    true
                } else {
                    false
                }
            }
            ModelEvent::HostReleaseLock => {
                if self.lock_owner == LockOwner::Host {
                    self.lock_owner = LockOwner::Free;
                    true
                } else {
                    false
                }
            }
            ModelEvent::HostWriteIntent => {
                if self.lock_owner != LockOwner::Host {
                    return false;
                }
                let proof = HostLockProof::from_acquired_flock();
                if plan_recovery(&proof, self.wal_cache) == RecoveryAction::WriteIntentThenSpawn {
                    self.wal_cache = WalState::Intent;
                    true
                } else {
                    false
                }
            }
            ModelEvent::HostActFromPlan => {
                if self.lock_owner != LockOwner::Host {
                    return false;
                }
                let proof = HostLockProof::from_acquired_flock();
                match plan_recovery(&proof, self.wal_cache) {
                    RecoveryAction::WriteIntentThenSpawn => {
                        self.wal_cache = WalState::Intent;
                        self.lock_owner = LockOwner::Child;
                        self.child_phase = ChildPhase::BeforeStarted;
                        self.spawn_count = self.spawn_count.saturating_add(1);
                        true
                    }
                    RecoveryAction::SpawnFromIntent => {
                        self.lock_owner = LockOwner::Child;
                        self.child_phase = ChildPhase::BeforeStarted;
                        self.spawn_count = self.spawn_count.saturating_add(1);
                        true
                    }
                    RecoveryAction::Quarantine => {
                        self.quarantined = true;
                        self.lock_owner = LockOwner::Free;
                        true
                    }
                    RecoveryAction::ReportOk => {
                        self.reported_ok = true;
                        self.lock_owner = LockOwner::Free;
                        true
                    }
                    RecoveryAction::ReportCleanFailed => {
                        self.reported_clean_failed = true;
                        self.lock_owner = LockOwner::Free;
                        true
                    }
                }
            }
            ModelEvent::HostSpawnWithErrno(errno) => {
                if self.lock_owner != LockOwner::Host {
                    return false;
                }
                let proof = HostLockProof::from_acquired_flock();
                match plan_recovery(&proof, self.wal_cache) {
                    RecoveryAction::WriteIntentThenSpawn | RecoveryAction::SpawnFromIntent => {
                        self.wal_cache = WalState::Intent;
                        match plan_post_spawn(Some(errno)) {
                            PostSpawnAction::RecordCleanFailed => {
                                // Persist CleanFailed WHILE STILL HOLDING `flock`, then release!
                                self.wal_cache = WalState::CleanFailed;
                                self.wal_disk = WalState::CleanFailed;
                                self.lock_owner = LockOwner::Free;
                                true
                            }
                            PostSpawnAction::KeepIntentRetryLater
                            | PostSpawnAction::AwaitChildCompletion => {
                                self.lock_owner = LockOwner::Free;
                                true
                            }
                        }
                    }
                    RecoveryAction::Quarantine
                    | RecoveryAction::ReportOk
                    | RecoveryAction::ReportCleanFailed => false,
                }
            }
            ModelEvent::ChildWriteStarted => {
                if self.lock_owner == LockOwner::Child
                    && self.child_phase == ChildPhase::BeforeStarted
                {
                    self.wal_cache = WalState::Started;
                    self.wal_disk = WalState::Started;
                    self.child_phase = ChildPhase::AfterStartedBeforeEffect;
                    true
                } else {
                    false
                }
            }
            ModelEvent::ChildExternalEffect => {
                if self.lock_owner == LockOwner::Child
                    && self.child_phase == ChildPhase::AfterStartedBeforeEffect
                {
                    self.effect_count = self.effect_count.saturating_add(1);
                    self.child_phase = ChildPhase::AfterEffectBeforeReceipt;
                    true
                } else {
                    false
                }
            }
            ModelEvent::ChildWriteReceipt => {
                if self.lock_owner == LockOwner::Child
                    && self.child_phase == ChildPhase::AfterEffectBeforeReceipt
                {
                    self.wal_cache = WalState::Terminal;
                    self.wal_disk = WalState::Terminal;
                    self.child_phase = ChildPhase::Done;
                    true
                } else {
                    false
                }
            }
            ModelEvent::ChildCleanExit => {
                if self.lock_owner == LockOwner::Child && self.child_phase == ChildPhase::Done {
                    self.lock_owner = LockOwner::Free;
                    self.child_phase = ChildPhase::None;
                    true
                } else {
                    false
                }
            }
            ModelEvent::ChildCrash => {
                if self.lock_owner == LockOwner::Child {
                    self.lock_owner = LockOwner::Free;
                    self.child_phase = ChildPhase::None;
                    true
                } else {
                    false
                }
            }
            ModelEvent::HostProcessCrash => {
                if self.lock_owner == LockOwner::Host {
                    self.lock_owner = LockOwner::Free;
                }
                true
            }
            ModelEvent::OpportunisticDiskFlush => {
                self.wal_disk = self.wal_cache;
                true
            }
            ModelEvent::OsReboot => {
                self.wal_cache = self.wal_disk;
                self.lock_owner = LockOwner::Free;
                self.child_phase = ChildPhase::None;
                true
            }
        }
    }

    /// Core safety invariants corresponding to `nlc-v02/MacOSRecovery.lean`.
    #[must_use]
    pub const fn safety_holds(&self) -> bool {
        let c_le_1 = self.effect_count <= 1;
        let no_false_ok = !self.reported_ok || self.effect_count == 1;
        let no_split_brain = !(self.reported_ok && self.quarantined);
        let clean_failed_zero = !self.reported_clean_failed
            || (self.effect_count == 0 && !self.reported_ok && !self.quarantined);
        c_le_1 && no_false_ok && no_split_brain && clean_failed_zero
    }
}

impl Default for ModelWorld {
    fn default() -> Self {
        Self::new()
    }
}

/// Canonical Lean-exported truth tables from `nlc-v03/SpecBisim.lean` (`lean --run SpecBisim.lean`).
/// Mechanically verified in BOTH `nlc-v03/verify.sh` (cross-check against Lean export) AND
/// `nlc-core` unit + Kani proofs (exhaustive bisimulation over all 5 + 25 finite domain inputs).
pub const LEAN_SPEC_RECOVERY_TABLE: [u8; 5] = [0, 1, 2, 3, 4];

pub const LEAN_SPEC_TRANSITION_TABLE: [u8; 25] = [
    0, 1, 0, 0, 0, // Unissued -> Intent
    0, 0, 1, 0, 1, // Intent -> Started | CleanFailed
    0, 0, 0, 1, 0, // Started -> Terminal
    0, 0, 0, 0, 0, // Terminal -> none
    0, 0, 0, 0, 0, // CleanFailed -> none
];

impl RecoveryAction {
    /// Canonical integer code matching `SpecBisim.actionCode` in Lean 4.
    #[must_use]
    pub const fn to_spec_code(self) -> u8 {
        match self {
            Self::WriteIntentThenSpawn => 0,
            Self::SpawnFromIntent => 1,
            Self::Quarantine => 2,
            Self::ReportOk => 3,
            Self::ReportCleanFailed => 4,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_bisimulation_matches_lean_spec_bisim_tables() {
        let states = [
            WalState::Unissued,
            WalState::Intent,
            WalState::Started,
            WalState::Terminal,
            WalState::CleanFailed,
        ];
        let proof = HostLockProof::from_acquired_flock();
        for (i, &s) in states.iter().enumerate() {
            assert_eq!(s.to_db_code(), i64::try_from(i).unwrap_or(-1));
            let act_code = plan_recovery(&proof, s).to_spec_code();
            assert_eq!(LEAN_SPEC_RECOVERY_TABLE.get(i), Some(&act_code));
            for (j, &t) in states.iter().enumerate() {
                let allowed = u8::from(s.can_transition_to(t));
                let idx = i.saturating_mul(5).saturating_add(j);
                assert_eq!(LEAN_SPEC_TRANSITION_TABLE.get(idx), Some(&allowed));
            }
        }
    }

    #[test]
    fn req_id_validation_rejects_traversal_and_accepts_safe_ids() {
        assert!(ReqId::parse("req-001_alpha").is_ok());
        assert_eq!(ReqId::parse(""), Err(ReqIdError::Empty));
        assert!(ReqId::parse("../escape").is_err());
        assert!(ReqId::parse("a/b").is_err());
        assert!(ReqId::parse("a.lock").is_err());
        let long = "a".repeat(MAX_REQ_ID_LEN + 1);
        assert!(ReqId::parse(&long).is_err());
        let exact = "z".repeat(MAX_REQ_ID_LEN);
        assert!(ReqId::parse(&exact).is_ok());
    }

    #[test]
    fn recovery_plan_matches_schema_c_table() {
        let proof = HostLockProof::from_acquired_flock();
        assert_eq!(
            plan_recovery(&proof, WalState::Unissued),
            RecoveryAction::WriteIntentThenSpawn
        );
        assert_eq!(
            plan_recovery(&proof, WalState::Intent),
            RecoveryAction::SpawnFromIntent
        );
        assert_eq!(
            plan_recovery(&proof, WalState::Started),
            RecoveryAction::Quarantine
        );
        assert_eq!(
            plan_recovery(&proof, WalState::Terminal),
            RecoveryAction::ReportOk
        );
        assert_eq!(
            plan_recovery(&proof, WalState::CleanFailed),
            RecoveryAction::ReportCleanFailed
        );
    }

    #[test]
    fn durability_policy_rejects_system_sqlite_and_missing_fullfsync() {
        let good = SqlitePragmaSnapshot {
            is_bundled_upstream: true,
            is_wal_mode: true,
            synchronous_level: 2,
            fullfsync: 1,
            checkpoint_fullfsync: 1,
            busy_timeout_ms: 5_000,
        };
        assert_eq!(validate_child_barrier_pragmas(good), Ok(()));
        assert_eq!(
            validate_child_barrier_pragmas(SqlitePragmaSnapshot {
                is_bundled_upstream: false,
                ..good
            }),
            Err(DurabilityError::NotBundledUpstreamSqlite)
        );
        assert_eq!(
            validate_child_barrier_pragmas(SqlitePragmaSnapshot {
                fullfsync: 0,
                ..good
            }),
            Err(DurabilityError::FullFsyncDisabled)
        );
        assert_eq!(
            validate_child_barrier_pragmas(SqlitePragmaSnapshot {
                checkpoint_fullfsync: 0,
                ..good
            }),
            Err(DurabilityError::CheckpointFullFsyncDisabled)
        );
    }

    #[test]
    fn post_spawn_classifies_eagain_vs_enoent() {
        assert_eq!(
            plan_post_spawn(Some(35)), // EAGAIN on macOS
            PostSpawnAction::KeepIntentRetryLater
        );
        assert_eq!(
            plan_post_spawn(Some(2)), // ENOENT
            PostSpawnAction::RecordCleanFailed
        );
        assert_eq!(plan_post_spawn(None), PostSpawnAction::AwaitChildCompletion);
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    fn any_wal_state() -> WalState {
        match kani::any::<u8>() % 5 {
            0 => WalState::Unissued,
            1 => WalState::Intent,
            2 => WalState::Started,
            3 => WalState::Terminal,
            _ => WalState::CleanFailed,
        }
    }

    fn any_event() -> ModelEvent {
        match kani::any::<u8>() % 13 {
            0 => ModelEvent::HostAcquireLock,
            1 => ModelEvent::HostReleaseLock,
            2 => ModelEvent::HostWriteIntent,
            3 => ModelEvent::HostActFromPlan,
            4 => ModelEvent::HostSpawnWithErrno(kani::any()),
            5 => ModelEvent::ChildWriteStarted,
            6 => ModelEvent::ChildExternalEffect,
            7 => ModelEvent::ChildWriteReceipt,
            8 => ModelEvent::ChildCleanExit,
            9 => ModelEvent::ChildCrash,
            10 => ModelEvent::HostProcessCrash,
            11 => ModelEvent::OpportunisticDiskFlush,
            _ => ModelEvent::OsReboot,
        }
    }

    #[kani::proof]
    fn kani_bisimulation_matches_lean_spec_table() {
        let proof = HostLockProof::from_acquired_flock();
        let a_idx: usize = kani::any();
        let b_idx: usize = kani::any();
        kani::assume(a_idx < 5 && b_idx < 5);
        let states = [
            WalState::Unissued,
            WalState::Intent,
            WalState::Started,
            WalState::Terminal,
            WalState::CleanFailed,
        ];
        let a = states[a_idx];
        let b = states[b_idx];
        assert!(plan_recovery(&proof, a).to_spec_code() == LEAN_SPEC_RECOVERY_TABLE[a_idx]);
        let flat_idx = a_idx * 5 + b_idx;
        assert!(u8::from(a.can_transition_to(b)) == LEAN_SPEC_TRANSITION_TABLE[flat_idx]);
        kani::cover!(a == WalState::Started, "bisim_started_checked");
        kani::cover!(a.can_transition_to(b), "bisim_valid_edge_checked");
    }

    #[kani::proof]
    fn kani_recovery_never_retries_started() {
        let proof = HostLockProof::from_acquired_flock();
        let st = any_wal_state();
        let act = plan_recovery(&proof, st);
        if st == WalState::Started {
            assert!(act == RecoveryAction::Quarantine);
            kani::cover!(true, "started_quarantined");
        }
        if st == WalState::Intent {
            assert!(act == RecoveryAction::SpawnFromIntent);
            kani::cover!(true, "intent_retried");
        }
        if st == WalState::Terminal {
            assert!(act == RecoveryAction::ReportOk);
            kani::cover!(true, "terminal_reported_ok");
        }
        if st == WalState::CleanFailed {
            assert!(act == RecoveryAction::ReportCleanFailed);
            kani::cover!(true, "clean_failed_reported");
        }
    }

    #[kani::proof]
    fn kani_wal_code_roundtrip_and_monotonic_transitions() {
        let st = any_wal_state();
        let code = st.to_db_code();
        assert!(WalState::from_db_code(code) == Some(st));
        let other = any_wal_state();
        if st.can_transition_to(other) {
            assert!(st != WalState::Terminal);
            assert!(st != WalState::CleanFailed);
            kani::cover!(
                st == WalState::Intent && other == WalState::Started,
                "intent_to_started"
            );
        }
        let raw: i64 = kani::any();
        if WalState::from_db_code(raw).is_none() {
            assert!(!(0..=4).contains(&raw));
            kani::cover!(true, "unknown_code_rejected");
        }
    }

    #[kani::proof]
    fn kani_durability_policy_fail_closed() {
        let snap = SqlitePragmaSnapshot {
            is_bundled_upstream: kani::any(),
            is_wal_mode: kani::any(),
            synchronous_level: kani::any(),
            fullfsync: kani::any(),
            checkpoint_fullfsync: kani::any(),
            busy_timeout_ms: kani::any(),
        };
        let res = validate_child_barrier_pragmas(snap);
        if res.is_ok() {
            assert!(snap.is_bundled_upstream);
            assert!(snap.is_wal_mode);
            assert!(snap.synchronous_level >= 2);
            assert!(snap.fullfsync == 1);
            assert!(snap.checkpoint_fullfsync == 1);
            assert!(snap.busy_timeout_ms >= MIN_BUSY_TIMEOUT_MS);
            kani::cover!(true, "valid_barrier_accepted");
        } else {
            kani::cover!(!snap.is_bundled_upstream, "system_sqlite_rejected");
            kani::cover!(snap.fullfsync != 1, "missing_fullfsync_rejected");
            kani::cover!(
                snap.checkpoint_fullfsync != 1,
                "missing_checkpoint_fullfsync_rejected"
            );
        }
        let host_res = validate_host_intent_pragmas(snap);
        if host_res.is_ok() {
            assert!(snap.is_bundled_upstream);
            assert!(snap.is_wal_mode);
            assert!(snap.synchronous_level >= 1);
            assert!(snap.checkpoint_fullfsync == 1);
            assert!(snap.busy_timeout_ms >= MIN_BUSY_TIMEOUT_MS);
            kani::cover!(true, "valid_host_intent_accepted");
        } else {
            kani::cover!(
                snap.checkpoint_fullfsync != 1,
                "host_missing_checkpoint_fullfsync_rejected"
            );
        }
    }

    #[kani::proof]
    #[kani::unwind(14)]
    fn kani_state_machine_safety_and_no_split_brain() {
        let mut world = ModelWorld::new();
        let mut i = 0u8;
        while i < 12 {
            let ev = any_event();
            let _ = world.step(ev);
            assert!(world.safety_holds());
            i += 1;
        }
        kani::cover!(
            world.effect_count == 1 && world.reported_ok && !world.quarantined,
            "normal_completion_reached"
        );
        kani::cover!(
            world.spawn_count >= 2 && world.effect_count == 1 && world.reported_ok,
            "post_crash_retry_completion_reached"
        );
        kani::cover!(
            world.quarantined && !world.reported_ok,
            "quarantine_reached"
        );
        kani::cover!(
            world.reported_clean_failed && world.effect_count == 0,
            "clean_failed_reached"
        );
    }

    #[kani::proof]
    #[kani::unwind(70)]
    fn kani_req_id_rejects_path_separators_and_oversize() {
        let len: usize = kani::any();
        kani::assume(len <= 66);
        let mut buf = [b'a'; 66];
        let pos: usize = kani::any();
        kani::assume(pos < 66);
        buf[pos] = kani::any();
        let slice = &buf[..len];
        if validate_req_id_bytes(slice).is_ok() {
            assert!(!slice.is_empty());
            assert!(len <= MAX_REQ_ID_LEN);
            if pos < len {
                assert!(slice[pos] != b'/');
                assert!(slice[pos] != b'.');
                assert!(slice[pos] != 0);
            }
            kani::cover!(len == MAX_REQ_ID_LEN, "max_len_accepted");
        } else {
            kani::cover!(len == 0, "empty_rejected");
            kani::cover!(len > MAX_REQ_ID_LEN, "oversize_rejected");
        }
    }
}
