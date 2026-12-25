//! Host & child execution driver refining `nlc-v02` onto macOS (`flock` + `posix_spawn` + SQLite WAL).

pub mod ledger;
pub mod strict_vfs;
pub mod sys;

use std::fmt;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread;
use std::time::{Duration, Instant};

use nlc_core::{PostSpawnAction, RecoveryAction, ReqId, WalState, plan_post_spawn, plan_recovery};

use crate::ledger::{
    LedgerError, LedgerRow, mark_quarantined, open_child_barrier_connection,
    open_host_intent_connection, read_row, transition_state,
};
use crate::sys::{FlockAttempt, FlockGuard, SpawnOutcome, open_and_try_lock};

/// Deterministic worker fault-injection scenarios for live macOS verification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WorkerScenario {
    Normal,
    CrashBeforeStarted,
    CrashAfterStartedBeforeEffect,
    CrashAfterEffectBeforeReceipt,
    SlowWithGrandchild,
    HoldThenFinish,
    KillWrapperWithLiveGrandchild,
}

impl WorkerScenario {
    #[must_use]
    pub const fn as_arg(self) -> &'static str {
        match self {
            Self::Normal => "normal",
            Self::CrashBeforeStarted => "crash-before-started",
            Self::CrashAfterStartedBeforeEffect => "crash-after-started-before-effect",
            Self::CrashAfterEffectBeforeReceipt => "crash-after-effect-before-receipt",
            Self::SlowWithGrandchild => "slow-with-grandchild",
            Self::HoldThenFinish => "hold-then-finish",
            Self::KillWrapperWithLiveGrandchild => "kill-wrapper-with-live-grandchild",
        }
    }

    #[must_use]
    pub fn parse_arg(s: &str) -> Option<Self> {
        match s {
            "normal" => Some(Self::Normal),
            "crash-before-started" => Some(Self::CrashBeforeStarted),
            "crash-after-started-before-effect" => Some(Self::CrashAfterStartedBeforeEffect),
            "crash-after-effect-before-receipt" => Some(Self::CrashAfterEffectBeforeReceipt),
            "slow-with-grandchild" => Some(Self::SlowWithGrandchild),
            "hold-then-finish" => Some(Self::HoldThenFinish),
            "kill-wrapper-with-live-grandchild" => Some(Self::KillWrapperWithLiveGrandchild),
            _ => None,
        }
    }
}

/// Terminal or intermediate outcome observed by the host step.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostStepOutcome {
    /// Child was spawned (`pid`) and now holds `flock` (`I-G2a`: host FD already closed).
    SpawnedChild(i32),
    /// Previous child is still alive holding `flock` (`EWOULDBLOCK`): do NOT retry or quarantine.
    ChildStillAlive,
    /// Wrapper died (`req.lock` free), but a descendant grandchild STILL holds `tree.lock`:
    /// host must NOT prematurely report `Quarantined` or launch colliding work until the subtree exits.
    OrphanGrandchildRunning,
    /// `Terminal` (`Receipt`) confirmed in WAL (`C = 1`): report Ok (`U4`).
    ReportedOk,
    /// `Started` without `Receipt` and both locks are free (`C in {0, 1}`): quarantined (`C <= 1` preserved).
    Quarantined,
    /// Deterministic `G3` `posix_spawn` failure (`C = 0` certain): recorded as `CleanFailed`.
    CleanFailed(Option<i32>),
    /// Transient `G3` `posix_spawn` failure (`EAGAIN`/`ENOMEM`): kept at `Intent` for retry.
    TransientRetryable(i32),
    /// Bounded wait/retry budget expired before terminal resolution.
    TimedOut,
}

/// Errors returned by the host/worker runtime.
#[derive(Debug)]
pub enum RuntimeError {
    Io(std::io::Error),
    Ledger(LedgerError),
}

impl fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "io error: {e}"),
            Self::Ledger(e) => write!(f, "ledger error: {e}"),
        }
    }
}

impl std::error::Error for RuntimeError {}

impl From<std::io::Error> for RuntimeError {
    fn from(e: std::io::Error) -> Self {
        Self::Io(e)
    }
}

impl From<LedgerError> for RuntimeError {
    fn from(e: LedgerError) -> Self {
        Self::Ledger(e)
    }
}

/// Runtime directory configuration for a single ledger + lock directory.
#[derive(Debug, Clone)]
pub struct HostConfig {
    pub db_path: PathBuf,
    pub lock_dir: PathBuf,
    pub effect_log_path: PathBuf,
    pub worker_exe: PathBuf,
}

impl HostConfig {
    /// Returns the per-`req_id` wrapper lock file path (never unlinked, `I-G2b`).
    #[must_use]
    pub fn lock_path(&self, req_id: &ReqId) -> PathBuf {
        self.lock_dir.join(format!("{}.lock", req_id.as_str()))
    }

    /// Returns the per-`req_id` descendant subtree lock file path (never unlinked, `I-G2b`).
    #[must_use]
    pub fn tree_lock_path(&self, req_id: &ReqId) -> PathBuf {
        self.lock_dir.join(format!("{}.tree.lock", req_id.as_str()))
    }
}

/// Executes ONE Lock-Before-Read host step (`nlc-v02` + 4 physical boundary rules).
///
/// Order is strictly locked:
/// 1. Fresh `open` + `flock(LOCK_EX | LOCK_NB)` (`G2 + I-G2a`, never unlink `I-G2b`).
/// 2. Only AFTER holding [`nlc_core::HostLockProof`], open SQLite and read WAL (`C-LOCK-1`).
/// 3. Consult pure `nlc_core::plan_recovery(&proof, row.state)`.
/// 4. On spawn: commit `Intent` (host `NORMAL`), **close SQLite connection BEFORE `posix_spawn`**
///    (boundary rule #1), call `libc::posix_spawn` (NEVER `posix_spawnp`), and immediately close
///    host lock FD (`I-G2a`).
pub fn host_step_once(
    cfg: &HostConfig,
    req_id: &ReqId,
    scenario: WorkerScenario,
) -> Result<HostStepOutcome, RuntimeError> {
    fs::create_dir_all(&cfg.lock_dir)?;
    let lock_path = cfg.lock_path(req_id);
    let tree_lock_path = cfg.tree_lock_path(req_id);

    // STEP 1: Lock-Before-Read (`G2`) — lifetime-bound `FlockGuard`.
    let lock_guard = match open_and_try_lock(&lock_path)? {
        FlockAttempt::HeldByOther => return Ok(HostStepOutcome::ChildStillAlive),
        FlockAttempt::Acquired(guard) => guard,
    };

    // STEP 2: Read WAL ONLY while holding `lock_guard.proof()`.
    let mut intent_conn = open_host_intent_connection(&cfg.db_path)?;
    let row: LedgerRow = read_row(&intent_conn, req_id)?;

    // STEP 3: Pure recovery decision.
    match plan_recovery(lock_guard.proof(), row.state) {
        RecoveryAction::ReportOk => {
            drop(intent_conn);
            lock_guard.unlock_and_close();
            Ok(HostStepOutcome::ReportedOk)
        }
        RecoveryAction::ReportCleanFailed => {
            drop(intent_conn);
            lock_guard.unlock_and_close();
            Ok(HostStepOutcome::CleanFailed(row.last_errno))
        }
        RecoveryAction::Quarantine => {
            drop(intent_conn);
            // Orphan grandchild check: if wrapper died (`req.lock` free) but a descendant STILL
            // holds `tree.lock`, refuse premature quarantine / workspace reuse until subtree exits!
            let tree_guard = match open_and_try_lock(&tree_lock_path)? {
                FlockAttempt::HeldByOther => {
                    lock_guard.unlock_and_close();
                    return Ok(HostStepOutcome::OrphanGrandchildRunning);
                }
                FlockAttempt::Acquired(g) => g,
            };
            if !row.quarantined {
                let mut barrier_conn = open_child_barrier_connection(&cfg.db_path)?;
                mark_quarantined(&mut barrier_conn, req_id)?;
                drop(barrier_conn);
            }
            tree_guard.unlock_and_close();
            lock_guard.unlock_and_close();
            Ok(HostStepOutcome::Quarantined)
        }
        RecoveryAction::WriteIntentThenSpawn => {
            let tree_guard = match open_and_try_lock(&tree_lock_path)? {
                FlockAttempt::HeldByOther => {
                    drop(intent_conn);
                    lock_guard.unlock_and_close();
                    return Ok(HostStepOutcome::OrphanGrandchildRunning);
                }
                FlockAttempt::Acquired(g) => g,
            };
            // Write `Intent` with `synchronous=NORMAL` (+ `checkpoint_fullfsync=ON`),
            // then close SQLite BEFORE `posix_spawn`!
            transition_state(
                &mut intent_conn,
                req_id,
                WalState::Unissued,
                WalState::Intent,
                None,
            )?;
            drop(intent_conn);
            spawn_after_intent(
                cfg,
                req_id,
                &lock_path,
                &tree_lock_path,
                scenario,
                lock_guard,
                tree_guard,
            )
        }
        RecoveryAction::SpawnFromIntent => {
            drop(intent_conn);
            let tree_guard = match open_and_try_lock(&tree_lock_path)? {
                FlockAttempt::HeldByOther => {
                    lock_guard.unlock_and_close();
                    return Ok(HostStepOutcome::OrphanGrandchildRunning);
                }
                FlockAttempt::Acquired(g) => g,
            };
            spawn_after_intent(
                cfg,
                req_id,
                &lock_path,
                &tree_lock_path,
                scenario,
                lock_guard,
                tree_guard,
            )
        }
    }
}

fn spawn_after_intent(
    cfg: &HostConfig,
    req_id: &ReqId,
    lock_path: &Path,
    tree_lock_path: &Path,
    scenario: WorkerScenario,
    lock_guard: FlockGuard,
    tree_guard: FlockGuard,
) -> Result<HostStepOutcome, RuntimeError> {
    let args = vec![
        "--worker".to_owned(),
        cfg.db_path.to_string_lossy().into_owned(),
        req_id.as_str().to_owned(),
        lock_path.to_string_lossy().into_owned(),
        tree_lock_path.to_string_lossy().into_owned(),
        cfg.effect_log_path.to_string_lossy().into_owned(),
        scenario.as_arg().to_owned(),
    ];

    // On `Spawned`: both host lock FDs are closed immediately (`I-G2a`).
    // On `CleanReject`: both guards are returned STILL HELD so `CleanFailed` commits under `flock`!
    let outcome = sys::posix_spawn_with_locks(&cfg.worker_exe, &args, lock_guard, tree_guard)?;
    match outcome {
        SpawnOutcome::Spawned(pid) => match plan_post_spawn(None) {
            PostSpawnAction::AwaitChildCompletion
            | PostSpawnAction::KeepIntentRetryLater
            | PostSpawnAction::RecordCleanFailed => Ok(HostStepOutcome::SpawnedChild(pid)),
        },
        SpawnOutcome::CleanReject {
            errno,
            lock_guard,
            tree_guard,
        } => match plan_post_spawn(Some(errno)) {
            PostSpawnAction::AwaitChildCompletion | PostSpawnAction::KeepIntentRetryLater => {
                tree_guard.unlock_and_close();
                lock_guard.unlock_and_close();
                Ok(HostStepOutcome::TransientRetryable(errno))
            }
            PostSpawnAction::RecordCleanFailed => {
                // Persist `CleanFailed` WHILE STILL HOLDING both `flock`s, then explicitly unlock & close.
                let mut barrier_conn = open_child_barrier_connection(&cfg.db_path)?;
                transition_state(
                    &mut barrier_conn,
                    req_id,
                    WalState::Intent,
                    WalState::CleanFailed,
                    Some(errno),
                )?;
                drop(barrier_conn);
                tree_guard.unlock_and_close();
                lock_guard.unlock_and_close();
                Ok(HostStepOutcome::CleanFailed(Some(errno)))
            }
        },
    }
}

/// Runs the host recovery/polling loop until the request reaches a terminal resolution
/// (`ReportedOk`, `Quarantined`, or `CleanFailed`) or `timeout` elapses.
///
/// Enforces `timeout` across EVERY branch (including bounded `WNOHANG` reaping on `SpawnedChild`)
/// so repeated pre-`Started` worker deaths or hung children cannot cause an infinite spawn loop.
pub fn host_run_to_resolution(
    cfg: &HostConfig,
    req_id: &ReqId,
    scenario: WorkerScenario,
    timeout: Duration,
) -> Result<HostStepOutcome, RuntimeError> {
    let started_at = Instant::now();
    loop {
        if started_at.elapsed() >= timeout {
            return Ok(HostStepOutcome::TimedOut);
        }
        match host_step_once(cfg, req_id, scenario)? {
            HostStepOutcome::SpawnedChild(pid) => {
                // G4-normal with deadline bound: reap child we spawned; always verify truth via WAL.
                if sys::waitpid_reap_bounded(pid, started_at, timeout)?.is_none() {
                    return Ok(HostStepOutcome::TimedOut);
                }
            }
            HostStepOutcome::ChildStillAlive => {
                if started_at.elapsed() >= timeout {
                    return Ok(HostStepOutcome::ChildStillAlive);
                }
                thread::sleep(Duration::from_millis(15));
            }
            HostStepOutcome::OrphanGrandchildRunning => {
                if started_at.elapsed() >= timeout {
                    return Ok(HostStepOutcome::OrphanGrandchildRunning);
                }
                thread::sleep(Duration::from_millis(15));
            }
            HostStepOutcome::TransientRetryable(errno) => {
                if started_at.elapsed() >= timeout {
                    return Ok(HostStepOutcome::TransientRetryable(errno));
                }
                thread::sleep(Duration::from_millis(15));
            }
            terminal @ (HostStepOutcome::ReportedOk
            | HostStepOutcome::Quarantined
            | HostStepOutcome::CleanFailed(_)
            | HostStepOutcome::TimedOut) => return Ok(terminal),
        }
    }
}

/// Executes the worker child entrypoint inside the `posix_spawn`ed process:
/// 1. Verifies `CHILD_LOCK_FD` inode matches `lock_path` and sets `FD_CLOEXEC` (`I-G2c`).
/// 2. Opens bundled SQLite child barrier connection (`synchronous=FULL`, `fullfsync=ON`, `checkpoint_fullfsync=ON`).
/// 3. Commits `Intent -> Started` (`F_FULLFSYNC` barrier before any external effect!).
/// 4. Executes external effect (single atomic `write_all` + `sync_all` `F_FULLFSYNC`).
/// 5. Commits `Started -> Terminal` (`F_FULLFSYNC` receipt barrier).
/// 6. Exits cleanly (kernel automatically releases `flock`).
pub fn run_worker_process(
    db_path: &Path,
    req_id: &ReqId,
    lock_path: &Path,
    tree_lock_path: &Path,
    effect_log_path: &Path,
    scenario: WorkerScenario,
) -> Result<(), RuntimeError> {
    // `I-G2c` + orphan-grandchild tree lock hygiene:
    // - seal `CHILD_LOCK_FD` (fd 3) with `FD_CLOEXEC` (wrapper-only)
    // - keep `TREE_LOCK_FD` (fd 4) WITHOUT `FD_CLOEXEC` (inherited by grandchildren)
    sys::child_seal_inherited_lock_fds(lock_path, tree_lock_path)?;

    if scenario == WorkerScenario::CrashBeforeStarted {
        sys::raise_sigkill_now();
    }

    let mut conn = open_child_barrier_connection(db_path)?;
    transition_state(&mut conn, req_id, WalState::Intent, WalState::Started, None)?;

    if scenario == WorkerScenario::CrashAfterStartedBeforeEffect {
        sys::raise_sigkill_now();
    }

    if scenario == WorkerScenario::KillWrapperWithLiveGrandchild {
        // Spawn a grandchild that inherits `TREE_LOCK_FD` (fd 4) while NOT inheriting
        // `CHILD_LOCK_FD` (fd 3), then immediately kill ONLY the wrapper via `SIGKILL`.
        let _grandchild = Command::new("/bin/sleep").arg("0.6").spawn()?;
        sys::raise_sigkill_now();
    }

    if scenario == WorkerScenario::SlowWithGrandchild {
        // Spawn a detached grandchild that outlives this worker by 2 seconds.
        // Because `I-G2c` set `FD_CLOEXEC` on `CHILD_LOCK_FD`, the grandchild MUST NOT inherit `flock`.
        let _grandchild = Command::new("/bin/sleep").arg("2").spawn()?;
    }

    if scenario == WorkerScenario::HoldThenFinish {
        thread::sleep(Duration::from_millis(200));
    }

    // External side effect (`C += 1`): append one atomic line containing `req_id`.
    append_external_effect(effect_log_path, req_id)?;

    if scenario == WorkerScenario::CrashAfterEffectBeforeReceipt {
        sys::raise_sigkill_now();
    }

    transition_state(
        &mut conn,
        req_id,
        WalState::Started,
        WalState::Terminal,
        None,
    )?;

    Ok(())
}

fn append_external_effect(effect_log_path: &Path, req_id: &ReqId) -> std::io::Result<()> {
    let mut f = OpenOptions::new()
        .create(true)
        .append(true)
        .open(effect_log_path)?;
    // Single `write_all` syscall avoids concurrent O_APPEND line interleaving; `sync_all` invokes F_FULLFSYNC on macOS.
    let line = format!("{}\n", req_id.as_str());
    f.write_all(line.as_bytes())?;
    f.sync_all()?;
    Ok(())
}

/// Counts how many times `req_id` appears in `effect_log_path` (ground-truth `C`).
pub fn count_external_effects(effect_log_path: &Path, req_id: &ReqId) -> std::io::Result<usize> {
    if !effect_log_path.exists() {
        return Ok(0);
    }
    let content = fs::read_to_string(effect_log_path)?;
    Ok(content
        .lines()
        .filter(|line| *line == req_id.as_str())
        .count())
}

/// APFS latency benchmark measuring real `c_cache`, `c_fsync`, `c_flock`, and `c_spawn` on macOS.
#[derive(Debug, Clone)]
pub struct ApfsBenchResult {
    pub samples: usize,
    pub sqlite_image: String,
    pub sqlite_version: String,
    pub c_cache_median_us: u128,
    pub c_cache_p95_us: u128,
    pub c_fsync_median_us: u128,
    pub c_fsync_p95_us: u128,
    pub c_flock_median_us: u128,
    pub c_spawn_median_us: u128,
    pub fsync_to_cache_ratio: f64,
}

fn percentile_us(samples: &mut [u128], num: usize, den: usize) -> u128 {
    samples.sort_unstable();
    if samples.is_empty() {
        return 0;
    }
    let last = samples.len().saturating_sub(1);
    let idx = last
        .saturating_mul(num)
        .checked_div(den.max(1))
        .unwrap_or(0);
    samples.get(idx).copied().unwrap_or(0)
}

/// Runs the APFS microbenchmark inside `bench_dir` and returns empirical latencies in microseconds.
pub fn run_apfs_benchmark(
    bench_dir: &Path,
    worker_exe: &Path,
    samples: usize,
) -> Result<ApfsBenchResult, RuntimeError> {
    fs::create_dir_all(bench_dir)?;
    let db_path = bench_dir.join("bench.sqlite3");
    let lock_dir = bench_dir.join("locks");
    let effect_log_path = bench_dir.join("effects.log");
    fs::create_dir_all(&lock_dir)?;

    let (is_bundled, sqlite_image) = sys::verify_bundled_upstream_sqlite()?;
    if !is_bundled {
        return Err(RuntimeError::Ledger(LedgerError::Durability(
            nlc_core::DurabilityError::NotBundledUpstreamSqlite,
        )));
    }
    let _snap = ledger::init_database(&db_path)?;

    let mut cache_us = Vec::with_capacity(samples);
    let mut fsync_us = Vec::with_capacity(samples);
    let mut flock_us = Vec::with_capacity(samples);

    let mut intent_conn = open_host_intent_connection(&db_path)?;
    let mut barrier_conn = open_child_barrier_connection(&db_path)?;

    let run_tag = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let steady_lock_path = lock_dir.join(format!("steady-{run_tag}.lock"));
    if let FlockAttempt::Acquired(guard) = open_and_try_lock(&steady_lock_path)? {
        guard.unlock_and_close();
    }
    sys::sync_dir_fullfsync(&lock_dir)?;

    for i in 0..samples {
        let id_str = format!("bw-{run_tag}-{i}");
        let Ok(req_id) = ReqId::parse(&id_str) else {
            return Err(RuntimeError::Io(std::io::Error::other("invalid bench id")));
        };

        let t0 = Instant::now();
        transition_state(
            &mut intent_conn,
            &req_id,
            WalState::Unissued,
            WalState::Intent,
            None,
        )?;
        cache_us.push(t0.elapsed().as_micros());

        let t1 = Instant::now();
        transition_state(
            &mut barrier_conn,
            &req_id,
            WalState::Intent,
            WalState::Started,
            None,
        )?;
        fsync_us.push(t1.elapsed().as_micros());

        let t2 = Instant::now();
        if let FlockAttempt::Acquired(guard) = open_and_try_lock(&steady_lock_path)? {
            guard.unlock_and_close();
        }
        flock_us.push(t2.elapsed().as_micros());
    }
    drop(intent_conn);
    drop(barrier_conn);

    // Measure end-to-end `posix_spawn` + child barrier (`Started` + effect + `Receipt`) round-trip.
    let spawn_samples = samples.min(20);
    let mut spawn_us = Vec::with_capacity(spawn_samples);
    let cfg = HostConfig {
        db_path,
        lock_dir,
        effect_log_path,
        worker_exe: worker_exe.to_path_buf(),
    };
    for i in 0..spawn_samples {
        let id_str = format!("bs-{run_tag}-{i}");
        let Ok(req_id) = ReqId::parse(&id_str) else {
            return Err(RuntimeError::Io(std::io::Error::other("invalid spawn id")));
        };
        let t0 = Instant::now();
        let out = host_run_to_resolution(
            &cfg,
            &req_id,
            WorkerScenario::Normal,
            Duration::from_secs(10),
        )?;
        if out != HostStepOutcome::ReportedOk {
            return Err(RuntimeError::Io(std::io::Error::other(format!(
                "unexpected bench spawn outcome: {out:?}"
            ))));
        }
        spawn_us.push(t0.elapsed().as_micros());
    }

    let c_cache_median_us = percentile_us(&mut cache_us, 1, 2);
    let c_cache_p95_us = percentile_us(&mut cache_us, 95, 100);
    let c_fsync_median_us = percentile_us(&mut fsync_us, 1, 2);
    let c_fsync_p95_us = percentile_us(&mut fsync_us, 95, 100);
    let c_flock_median_us = percentile_us(&mut flock_us, 1, 2);
    let c_spawn_median_us = percentile_us(&mut spawn_us, 1, 2);
    #[allow(clippy::cast_precision_loss)]
    let ratio = if c_cache_median_us == 0 {
        0.0
    } else {
        (c_fsync_median_us as f64) / (c_cache_median_us as f64)
    };

    Ok(ApfsBenchResult {
        samples,
        sqlite_image,
        sqlite_version: rusqlite::version().to_owned(),
        c_cache_median_us,
        c_cache_p95_us,
        c_fsync_median_us,
        c_fsync_p95_us,
        c_flock_median_us,
        c_spawn_median_us,
        fsync_to_cache_ratio: ratio,
    })
}
