//! SQLite WAL ledger enforcing `nlc-v02` Schema C + `CleanFailed` and the 4 physical boundary rules:
//! 1. Host `Intent` (`synchronous=NORMAL`) commits and closes connection BEFORE `posix_spawn`.
//! 2. Child barrier (`synchronous=FULL`, `fullfsync=ON`, `checkpoint_fullfsync=ON`) fails closed
//!    unless bundled upstream SQLite is verified via `dladdr` and all PRAGMAs pass `nlc_core`.
//! 3. `BEGIN IMMEDIATE` retry loop + `busy_timeout = 5000ms` prevents spurious `SQLITE_BUSY` quarantines.

use std::fmt;
use std::path::Path;
use std::thread;
use std::time::Duration;

use nlc_core::{
    DurabilityError, ReqId, SqlitePragmaSnapshot, WalState, validate_child_barrier_pragmas,
    validate_host_intent_pragmas,
};
use rusqlite::{Connection, ErrorCode, OpenFlags, OptionalExtension, params};

const DEFAULT_BUSY_TIMEOUT_MS: u64 = 5_000;
const MAX_BUSY_RETRIES: u32 = 24;
const WAL_JOURNAL_SIZE_LIMIT_BYTES: i64 = 67_108_864; // 64 MiB cap against WAL bloat under readers

/// Persisted request row snapshot from SQLite WAL.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LedgerRow {
    pub state: WalState,
    pub quarantined: bool,
    pub last_errno: Option<i32>,
}

/// Errors returned by the SQLite WAL ledger.
#[derive(Debug)]
pub enum LedgerError {
    Sqlite(rusqlite::Error),
    Io(std::io::Error),
    Durability(DurabilityError),
    CorruptWalCode(i64),
    InvalidTransition { from: WalState, to: WalState },
    AlreadyQuarantined,
    CannotQuarantineState(WalState),
    BusyExhausted,
}

impl fmt::Display for LedgerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Sqlite(e) => write!(f, "sqlite error: {e}"),
            Self::Io(e) => write!(f, "io error: {e}"),
            Self::Durability(e) => write!(f, "durability policy violation: {e}"),
            Self::CorruptWalCode(c) => write!(f, "corrupt persisted wal_state code: {c}"),
            Self::InvalidTransition { from, to } => {
                write!(f, "illegal WAL state transition {from:?} -> {to:?}")
            }
            Self::AlreadyQuarantined => {
                write!(
                    f,
                    "cannot mutate WAL state of an already-quarantined request (Split-Brain guard)"
                )
            }
            Self::CannotQuarantineState(st) => {
                write!(
                    f,
                    "cannot quarantine request in state {st:?} (only Started may be quarantined)"
                )
            }
            Self::BusyExhausted => write!(f, "SQLITE_BUSY retries exhausted"),
        }
    }
}

impl std::error::Error for LedgerError {}

impl From<rusqlite::Error> for LedgerError {
    fn from(err: rusqlite::Error) -> Self {
        Self::Sqlite(err)
    }
}

impl From<std::io::Error> for LedgerError {
    fn from(err: std::io::Error) -> Self {
        Self::Io(err)
    }
}

impl From<DurabilityError> for LedgerError {
    fn from(err: DurabilityError) -> Self {
        Self::Durability(err)
    }
}

fn is_busy_error(err: &rusqlite::Error) -> bool {
    if let rusqlite::Error::SqliteFailure(f, _) = err {
        f.code == ErrorCode::DatabaseBusy || f.code == ErrorCode::DatabaseLocked
    } else {
        false
    }
}

fn with_busy_retry<T, F>(mut op: F) -> Result<T, LedgerError>
where
    F: FnMut() -> Result<T, LedgerError>,
{
    let mut attempt: u32 = 0;
    loop {
        match op() {
            Ok(val) => return Ok(val),
            Err(LedgerError::Sqlite(e)) if is_busy_error(&e) => {
                attempt = attempt.saturating_add(1);
                if attempt >= MAX_BUSY_RETRIES {
                    return Err(LedgerError::BusyExhausted);
                }
                let backoff_ms = u64::from(attempt).saturating_mul(10).min(150);
                thread::sleep(Duration::from_millis(backoff_ms));
            }
            Err(other) => return Err(other),
        }
    }
}

fn read_pragma_snapshot(conn: &Connection) -> Result<SqlitePragmaSnapshot, LedgerError> {
    let (is_bundled_upstream, _image_path) = crate::sys::verify_bundled_upstream_sqlite()?;
    with_busy_retry(|| {
        let journal_mode: String = conn.pragma_query_value(None, "journal_mode", |r| r.get(0))?;
        let synchronous_level: i64 = conn.pragma_query_value(None, "synchronous", |r| r.get(0))?;
        let fullfsync: i64 = conn.pragma_query_value(None, "fullfsync", |r| r.get(0))?;
        let checkpoint_fullfsync: i64 =
            conn.pragma_query_value(None, "checkpoint_fullfsync", |r| r.get(0))?;
        let busy_timeout_ms: i64 = conn.pragma_query_value(None, "busy_timeout", |r| r.get(0))?;

        Ok(SqlitePragmaSnapshot {
            is_bundled_upstream,
            is_wal_mode: journal_mode.eq_ignore_ascii_case("wal"),
            synchronous_level,
            fullfsync,
            checkpoint_fullfsync,
            busy_timeout_ms,
        })
    })
}

fn ensure_wal_mode(conn: &Connection) -> Result<(), LedgerError> {
    with_busy_retry(|| {
        let mode: String = conn.pragma_query_value(None, "journal_mode", |r| r.get(0))?;
        if !mode.eq_ignore_ascii_case("wal") {
            conn.pragma_update(None, "journal_mode", "WAL")?;
        }
        Ok(())
    })
}

fn ensure_schema(conn: &Connection) -> Result<(), LedgerError> {
    with_busy_retry(|| {
        let exists: Option<i64> = conn
            .query_row(
                "SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = 'requests'",
                [],
                |row| row.get(0),
            )
            .optional()?;
        if exists.is_some() {
            return Ok(());
        }
        conn.execute_batch(
            "CREATE TABLE IF NOT EXISTS requests (
                req_id TEXT PRIMARY KEY NOT NULL,
                state INTEGER NOT NULL CHECK (state IN (0, 1, 2, 3, 4)),
                quarantined INTEGER NOT NULL DEFAULT 0 CHECK (quarantined IN (0, 1)),
                last_errno INTEGER,
                CHECK (quarantined = 0 OR state = 2)
            ) STRICT;",
        )?;
        Ok(())
    })
}

/// Initializes the SQLite WAL database schema with bundled upstream SQLite verification
/// AND physically flushes the parent directory via pure `F_FULLFSYNC` (`sync_dir_fullfsync`),
/// closing SQLite `os_unix.c`'s `full_fsync(dirfd, 0, 0)` gap and failing closed on unsupported mounts.
pub fn init_database(db_path: &Path) -> Result<SqlitePragmaSnapshot, LedgerError> {
    let conn = open_child_barrier_connection(db_path)?;
    ensure_schema(&conn)?;
    let snap = read_pragma_snapshot(&conn)?;
    if let Some(parent) = db_path.parent() {
        crate::sys::sync_dir_fullfsync(parent)?;
    }
    Ok(snap)
}

/// Opens a host `Intent` connection (`synchronous = NORMAL`, `checkpoint_fullfsync = ON`,
/// `journal_size_limit = 64 MiB`, `WAL`, `busy_timeout = 5000ms`), validated fail-closed via
/// [`validate_host_intent_pragmas`].
pub fn open_host_intent_connection(db_path: &Path) -> Result<Connection, LedgerError> {
    let conn = Connection::open(db_path)?;
    conn.busy_timeout(Duration::from_millis(DEFAULT_BUSY_TIMEOUT_MS))?;
    ensure_wal_mode(&conn)?;
    with_busy_retry(|| {
        conn.pragma_update(None, "synchronous", "NORMAL")?;
        conn.pragma_update(None, "checkpoint_fullfsync", true)?;
        conn.pragma_update(None, "journal_size_limit", WAL_JOURNAL_SIZE_LIMIT_BYTES)?;
        Ok(())
    })?;
    let snap = read_pragma_snapshot(&conn)?;
    validate_host_intent_pragmas(snap)?;
    ensure_schema(&conn)?;
    Ok(conn)
}

/// Opens a child barrier connection (`synchronous = FULL`, `fullfsync = ON`,
/// `checkpoint_fullfsync = ON`, `journal_size_limit = 64 MiB`, `WAL`, `busy_timeout = 5000ms`)
/// over the custom `"nlc_strict_fullfsync"` VFS (direct `F_FULLFSYNC` with ZERO silent `fsync()`
/// fallback), validated fail-closed via [`validate_child_barrier_pragmas`].
pub fn open_child_barrier_connection(db_path: &Path) -> Result<Connection, LedgerError> {
    crate::strict_vfs::ensure_strict_vfs_registered()?;
    let conn = Connection::open_with_flags_and_vfs(
        db_path,
        OpenFlags::default(),
        crate::strict_vfs::STRICT_VFS_NAME,
    )?;
    conn.busy_timeout(Duration::from_millis(DEFAULT_BUSY_TIMEOUT_MS))?;
    ensure_wal_mode(&conn)?;
    with_busy_retry(|| {
        conn.pragma_update(None, "synchronous", "FULL")?;
        conn.pragma_update(None, "fullfsync", true)?;
        conn.pragma_update(None, "checkpoint_fullfsync", true)?;
        conn.pragma_update(None, "journal_size_limit", WAL_JOURNAL_SIZE_LIMIT_BYTES)?;
        Ok(())
    })?;
    let snap = read_pragma_snapshot(&conn)?;
    validate_child_barrier_pragmas(snap)?;
    ensure_schema(&conn)?;
    Ok(conn)
}

/// Reads the current persisted row for `req_id` (absent row maps to `WalState::Unissued`).
pub fn read_row(conn: &Connection, req_id: &ReqId) -> Result<LedgerRow, LedgerError> {
    with_busy_retry(|| {
        let maybe: Option<(i64, i64, Option<i32>)> = conn
            .query_row(
                "SELECT state, quarantined, last_errno FROM requests WHERE req_id = ?1",
                params![req_id.as_str()],
                |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)),
            )
            .optional()?;
        match maybe {
            None => Ok(LedgerRow {
                state: WalState::Unissued,
                quarantined: false,
                last_errno: None,
            }),
            Some((code, quar, last_errno)) => {
                let state =
                    WalState::from_db_code(code).ok_or(LedgerError::CorruptWalCode(code))?;
                Ok(LedgerRow {
                    state,
                    quarantined: quar != 0,
                    last_errno,
                })
            }
        }
    })
}

/// Atomically transitions `req_id` from `expected_from` to `next` inside `BEGIN IMMEDIATE` with
/// busy retries and `WalState::can_transition_to` enforcement.
pub fn transition_state(
    conn: &mut Connection,
    req_id: &ReqId,
    expected_from: WalState,
    next: WalState,
    errno: Option<i32>,
) -> Result<(), LedgerError> {
    if !expected_from.can_transition_to(next) {
        return Err(LedgerError::InvalidTransition {
            from: expected_from,
            to: next,
        });
    }
    with_busy_retry(|| {
        let tx = conn.transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)?;
        let current_row: Option<(i64, i64)> = tx
            .query_row(
                "SELECT state, quarantined FROM requests WHERE req_id = ?1",
                params![req_id.as_str()],
                |row| Ok((row.get(0)?, row.get(1)?)),
            )
            .optional()?;
        let (current, is_quarantined) = match current_row {
            None => (WalState::Unissued, false),
            Some((c, q)) => (
                WalState::from_db_code(c).ok_or(LedgerError::CorruptWalCode(c))?,
                q != 0,
            ),
        };
        if is_quarantined {
            return Err(LedgerError::AlreadyQuarantined);
        }
        if current != expected_from {
            return Err(LedgerError::InvalidTransition {
                from: current,
                to: next,
            });
        }
        if current == WalState::Unissued {
            tx.execute(
                "INSERT INTO requests (req_id, state, quarantined, last_errno) VALUES (?1, ?2, 0, ?3)",
                params![req_id.as_str(), next.to_db_code(), errno],
            )?;
        } else {
            tx.execute(
                "UPDATE requests SET state = ?2, last_errno = ?3 WHERE req_id = ?1 AND quarantined = 0",
                params![req_id.as_str(), next.to_db_code(), errno],
            )?;
        }
        tx.commit()?;
        Ok(())
    })
}

/// Marks a request as `quarantined = 1` ONLY if its persisted WAL state is `Started`
/// (prevents Split-Brain overwrite of `Terminal`). Uses child-barrier fullfsync durability.
pub fn mark_quarantined(conn: &mut Connection, req_id: &ReqId) -> Result<(), LedgerError> {
    with_busy_retry(|| {
        let tx = conn.transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)?;
        let current_code: Option<i64> = tx
            .query_row(
                "SELECT state FROM requests WHERE req_id = ?1",
                params![req_id.as_str()],
                |row| row.get(0),
            )
            .optional()?;
        let current = match current_code {
            None => WalState::Unissued,
            Some(c) => WalState::from_db_code(c).ok_or(LedgerError::CorruptWalCode(c))?,
        };
        if current != WalState::Started {
            return Err(LedgerError::CannotQuarantineState(current));
        }
        tx.execute(
            "UPDATE requests SET quarantined = 1 WHERE req_id = ?1",
            params![req_id.as_str()],
        )?;
        tx.commit()?;
        Ok(())
    })
}
