//! Live macOS fault-injection integration test suite verifying `nlc-v02` + 4 physical boundary rules:
//! 1. Normal lifecycle + bundled upstream SQLite (`dladdr`) + `fullfsync`/`checkpoint_fullfsync` PRAGMAs
//! 2. `SIGKILL` before `Started` -> safe retry -> `C = 1`, `ReportedOk`, zero quarantine
//! 3. `SIGKILL` after `Started` before effect -> `Quarantined`, `C = 0`, never retried
//! 4. `SIGKILL` after effect before `Receipt` -> `Quarantined`, `C = 1` (never `C = 2`!)
//! 5. D1 host-only crash while child holds `flock` -> `ChildStillAlive` -> converges to `ReportedOk`, `C = 1`, zero quarantine
//! 6. Grandchild `/bin/sleep 2` does NOT inherit `flock` (`I-G2c`): host acquires lock immediately after child exits
//! 7. Deterministic `posix_spawn` `ENOENT` (`G3`) -> `CleanFailed`, `C = 0`, lock immediately free
//! 8. Multi-request concurrent `SQLITE_BUSY` contention (8 parallel workers on 1 WAL DB) -> 8/8 `ReportedOk`, `C = 1` each

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use nlc_core::{ReqId, WalState};
use nlc_macos_ref::ledger::{
    LedgerError, init_database, open_child_barrier_connection, open_host_intent_connection,
    read_row, transition_state,
};
use nlc_macos_ref::strict_vfs::{ScopedFullfsyncFaultGuard, strict_fullfsync_call_count};
use nlc_macos_ref::sys::{
    FlockAttempt, open_and_try_lock, verify_bundled_upstream_sqlite, waitpid_reap,
};
use nlc_macos_ref::{
    HostConfig, HostStepOutcome, WorkerScenario, count_external_effects, host_run_to_resolution,
    host_step_once,
};

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempTestDir {
    path: PathBuf,
}

impl TempTestDir {
    fn new(label: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("nlc-ref-test-{label}-{pid}-{seq}"));
        if dir.exists() {
            fs::remove_dir_all(&dir).expect("clean stale temp test dir");
        }
        fs::create_dir_all(&dir).expect("create temp test dir");
        let canonical = fs::canonicalize(&dir).expect("canonicalize temp test dir");
        Self { path: canonical }
    }

    fn host_config(&self) -> HostConfig {
        HostConfig {
            db_path: self.path.join("ledger.sqlite3"),
            lock_dir: self.path.join("locks"),
            effect_log_path: self.path.join("effects.log"),
            worker_exe: PathBuf::from(env!("CARGO_BIN_EXE_nlc-macos-ref")),
        }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempTestDir {
    fn drop(&mut self) {
        if self.path.exists()
            && let Err(err) = fs::remove_dir_all(&self.path)
        {
            eprintln!(
                "warning: failed to clean temp test dir {:?}: {err}",
                self.path
            );
        }
    }
}

#[test]
fn test_1_normal_lifecycle_and_bundled_sqlite_pragmas() {
    let tmp = TempTestDir::new("normal");
    let cfg = tmp.host_config();

    let (is_bundled, image) = verify_bundled_upstream_sqlite().expect("dladdr check");
    assert!(
        is_bundled,
        "expected bundled upstream SQLite, got system dylib: {image}"
    );
    let snap = init_database(&cfg.db_path).expect("init_database");
    assert!(snap.is_wal_mode);
    assert_eq!(snap.synchronous_level, 2);
    assert_eq!(snap.fullfsync, 1);
    assert_eq!(snap.checkpoint_fullfsync, 1);

    let req = ReqId::parse("req-normal-1").unwrap();
    let out = host_run_to_resolution(&cfg, &req, WorkerScenario::Normal, Duration::from_secs(5))
        .expect("run normal");
    assert_eq!(out, HostStepOutcome::ReportedOk);
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        1
    );

    // Idempotent second call after Terminal must report Ok without re-spawning (`C` stays 1).
    let out2 = host_step_once(&cfg, &req, WorkerScenario::Normal).expect("idempotent step");
    assert_eq!(out2, HostStepOutcome::ReportedOk);
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        1
    );
}

#[test]
fn test_2_crash_before_started_recovers_cleanly_c1() {
    let tmp = TempTestDir::new("crash-before-started");
    let cfg = tmp.host_config();
    let req = ReqId::parse("req-pre-started").unwrap();

    // First attempt: child dies by SIGKILL before writing `Started`.
    let step1 = host_step_once(&cfg, &req, WorkerScenario::CrashBeforeStarted).expect("step1");
    let HostStepOutcome::SpawnedChild(pid) = step1 else {
        panic!("expected SpawnedChild, got {step1:?}");
    };
    let status = waitpid_reap(pid).expect("reap killed child");
    assert_ne!(status, 0, "expected SIGKILL non-zero status");

    // WAL must still be at `Intent` and external effect count MUST be 0.
    let conn = open_host_intent_connection(&cfg.db_path).unwrap();
    let row = read_row(&conn, &req).unwrap();
    assert_eq!(row.state, WalState::Intent);
    assert!(!row.quarantined);
    drop(conn);
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        0
    );

    // Recovery attempt (normal scenario): MUST retry safely from Intent without quarantine!
    let recovered =
        host_run_to_resolution(&cfg, &req, WorkerScenario::Normal, Duration::from_secs(5))
            .expect("recover");
    assert_eq!(recovered, HostStepOutcome::ReportedOk);
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        1
    );
}

#[test]
fn test_3_crash_after_started_before_effect_quarantines_c0() {
    let tmp = TempTestDir::new("crash-after-started");
    let cfg = tmp.host_config();
    let req = ReqId::parse("req-started-crash").unwrap();

    let step1 =
        host_step_once(&cfg, &req, WorkerScenario::CrashAfterStartedBeforeEffect).expect("step1");
    let HostStepOutcome::SpawnedChild(pid) = step1 else {
        panic!("expected SpawnedChild, got {step1:?}");
    };
    let _status = waitpid_reap(pid).expect("reap killed child");

    // Recovery MUST quarantine and NEVER re-spawn!
    let step2 = host_step_once(&cfg, &req, WorkerScenario::Normal).expect("step2");
    assert_eq!(step2, HostStepOutcome::Quarantined);
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        0
    );

    let conn = open_host_intent_connection(&cfg.db_path).unwrap();
    let row = read_row(&conn, &req).unwrap();
    assert_eq!(row.state, WalState::Started);
    assert!(row.quarantined);
}

#[test]
fn test_4_crash_after_effect_before_receipt_quarantines_c1_no_double_effect() {
    let tmp = TempTestDir::new("crash-after-effect");
    let cfg = tmp.host_config();
    let req = ReqId::parse("req-mid-effect").unwrap();

    let step1 =
        host_step_once(&cfg, &req, WorkerScenario::CrashAfterEffectBeforeReceipt).expect("step1");
    let HostStepOutcome::SpawnedChild(pid) = step1 else {
        panic!("expected SpawnedChild, got {step1:?}");
    };
    let _status = waitpid_reap(pid).expect("reap killed child");

    // Effect already happened once (`C = 1`), no Receipt yet.
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        1
    );

    // Recovery MUST quarantine and MUST NOT execute the effect a second time (`C` remains 1)!
    let step2 = host_step_once(&cfg, &req, WorkerScenario::Normal).expect("step2");
    assert_eq!(step2, HostStepOutcome::Quarantined);
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        1
    );
}

#[test]
fn test_5_host_only_crash_while_child_alive_never_quarantines() {
    let tmp = TempTestDir::new("host-crash-child-alive");
    let cfg = tmp.host_config();
    let req = ReqId::parse("req-host-crash").unwrap();

    // Spawn child that holds lock for 200ms after writing `Started`, then finishes cleanly.
    let step1 = host_step_once(&cfg, &req, WorkerScenario::HoldThenFinish).expect("step1");
    let HostStepOutcome::SpawnedChild(pid) = step1 else {
        panic!("expected SpawnedChild, got {step1:?}");
    };

    // Simulate a restarted host probing immediately while child is still alive (without calling waitpid!).
    // Host MUST observe `ChildStillAlive` (`EWOULDBLOCK`) — proving `I-G2a` closed host's FD!
    let probe = host_step_once(&cfg, &req, WorkerScenario::Normal).expect("immediate probe");
    assert_eq!(probe, HostStepOutcome::ChildStillAlive);

    // Restarted host keeps polling via Lock-Before-Read (never calling waitpid on reparented child)
    // and converges cleanly to `ReportedOk` with zero quarantine!
    let resolved =
        host_run_to_resolution(&cfg, &req, WorkerScenario::Normal, Duration::from_secs(5))
            .expect("converge");
    assert_eq!(resolved, HostStepOutcome::ReportedOk);
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        1
    );

    // Cleanly reap child in test process.
    let _status = waitpid_reap(pid).expect("reap");
}

#[test]
fn test_6_grandchild_does_not_inherit_flock_i_g2c() {
    let tmp = TempTestDir::new("grandchild-fd-cloexec");
    let cfg = tmp.host_config();
    let req = ReqId::parse("req-grandchild").unwrap();

    // Worker spawns `/bin/sleep 2` as a detached grandchild, writes Receipt, and exits immediately.
    let step1 = host_step_once(&cfg, &req, WorkerScenario::SlowWithGrandchild).expect("step1");
    let HostStepOutcome::SpawnedChild(pid) = step1 else {
        panic!("expected SpawnedChild, got {step1:?}");
    };
    let _status = waitpid_reap(pid).expect("reap worker");

    // Immediately after worker exits (while `/bin/sleep 2` grandchild is STILL running!),
    // host MUST acquire `flock` without blocking (`I-G2c` FD_CLOEXEC proof).
    let t0 = Instant::now();
    let attempt = open_and_try_lock(&cfg.lock_path(&req)).expect("flock probe");
    let elapsed = t0.elapsed();
    let FlockAttempt::Acquired(guard) = attempt else {
        panic!("grandchild leaked flock! got {attempt:?}");
    };
    assert!(
        elapsed < Duration::from_millis(500),
        "flock took too long ({elapsed:?}), grandchild may have held lock"
    );
    guard.unlock_and_close();

    let out = host_step_once(&cfg, &req, WorkerScenario::Normal).expect("observe terminal");
    assert_eq!(out, HostStepOutcome::ReportedOk);
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        1
    );
}

#[test]
fn test_7_deterministic_spawn_enoent_maps_to_clean_failed() {
    let tmp = TempTestDir::new("enoent-clean-fail");
    let mut cfg = tmp.host_config();
    cfg.worker_exe = tmp.path().join("definitely-missing-binary-for-g3-test");
    let req = ReqId::parse("req-enoent").unwrap();

    let out = host_step_once(&cfg, &req, WorkerScenario::Normal).expect("step enoent");
    assert_eq!(out, HostStepOutcome::CleanFailed(Some(libc::ENOENT)));
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        0
    );

    // Lock must be immediately free after CleanReject (`I-G2a` + explicit `unlock_and_close`).
    let attempt = open_and_try_lock(&cfg.lock_path(&req)).expect("lock free");
    let FlockAttempt::Acquired(guard) = attempt else {
        panic!("expected lock free immediately after CleanReject, got {attempt:?}");
    };
    guard.unlock_and_close();

    // Subsequent host recovery step must observe `CleanFailed` (NOT Quarantine, NOT retry).
    let out2 = host_step_once(&cfg, &req, WorkerScenario::Normal).expect("re-observe");
    assert_eq!(out2, HostStepOutcome::CleanFailed(Some(libc::ENOENT)));
}

#[test]
fn test_8_multi_request_sqlite_busy_contention_zero_spurious_quarantine() {
    let tmp = TempTestDir::new("multi-req-contention");
    let cfg = tmp.host_config();
    let _snap = init_database(&cfg.db_path).expect("init db");

    let mut handles = Vec::new();
    for i in 0..12usize {
        let cfg_clone = cfg.clone();
        handles.push(thread::spawn(move || {
            let req = ReqId::parse(&format!("req-concurrent-{i}")).unwrap();
            let out = host_run_to_resolution(
                &cfg_clone,
                &req,
                WorkerScenario::Normal,
                Duration::from_secs(15),
            )
            .expect("concurrent run");
            (req, out)
        }));
    }

    for h in handles {
        let (req, out) = h.join().expect("thread join");
        assert_eq!(
            out,
            HostStepOutcome::ReportedOk,
            "req {} failed",
            req.as_str()
        );
        assert_eq!(
            count_external_effects(&cfg.effect_log_path, &req).unwrap(),
            1,
            "req {} effect count != 1",
            req.as_str()
        );
    }
}

#[test]
fn test_9_host_timeout_bounds_repeated_pre_started_crash_loop() {
    let tmp = TempTestDir::new("timeout-crash-loop");
    let cfg = tmp.host_config();
    let req = ReqId::parse("req-crash-loop").unwrap();

    let t0 = Instant::now();
    let out = host_run_to_resolution(
        &cfg,
        &req,
        WorkerScenario::CrashBeforeStarted,
        Duration::from_millis(180),
    )
    .expect("bounded crash loop");
    assert_eq!(out, HostStepOutcome::TimedOut);
    assert!(
        t0.elapsed() < Duration::from_secs(2),
        "host_run_to_resolution ignored timeout"
    );
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        0
    );
    // Allow any final in-flight timed-out worker to terminate before dropping TempTestDir.
    thread::sleep(Duration::from_millis(40));
}

#[test]
fn test_10_db_rejects_split_brain_terminal_after_quarantine() {
    let tmp = TempTestDir::new("split-brain-db-guard");
    let cfg = tmp.host_config();
    let req = ReqId::parse("req-sb-guard").unwrap();

    let step1 =
        host_step_once(&cfg, &req, WorkerScenario::CrashAfterStartedBeforeEffect).expect("step1");
    let HostStepOutcome::SpawnedChild(pid) = step1 else {
        panic!("expected SpawnedChild");
    };
    let _status = waitpid_reap(pid).expect("reap");

    assert_eq!(
        host_step_once(&cfg, &req, WorkerScenario::Normal).expect("quarantine"),
        HostStepOutcome::Quarantined
    );

    // An out-of-band attempt to transition Quarantined(Started) -> Terminal MUST fail closed!
    let mut conn = open_child_barrier_connection(&cfg.db_path).expect("barrier conn");
    let err = transition_state(&mut conn, &req, WalState::Started, WalState::Terminal, None);
    assert!(
        matches!(err, Err(LedgerError::AlreadyQuarantined)),
        "expected AlreadyQuarantined split-brain guard, got {err:?}"
    );
}

#[test]
fn test_11_orphan_grandchild_detected_before_quarantine() {
    let tmp = TempTestDir::new("orphan-grandchild-guard");
    let cfg = tmp.host_config();
    let req = ReqId::parse("req-orphan-gc").unwrap();

    // Worker writes `Started`, spawns `/bin/sleep 0.6` grandchild inheriting `tree.lock` (fd 4)
    // but NOT `req.lock` (fd 3), then wrapper immediately terminates via `SIGKILL`.
    let step1 = host_step_once(&cfg, &req, WorkerScenario::KillWrapperWithLiveGrandchild)
        .expect("spawn wrapper");
    let HostStepOutcome::SpawnedChild(pid) = step1 else {
        panic!("expected SpawnedChild, got {step1:?}");
    };
    let status = waitpid_reap(pid).expect("reap killed wrapper");
    assert_ne!(status, 0, "expected SIGKILL non-zero status");

    // Wrapper is dead -> `req.lock` is FREE, yet orphan grandchild is STILL alive holding `tree.lock`!
    // Host MUST observe `OrphanGrandchildRunning` (refusing premature `Quarantined` / workspace reuse).
    let probe = host_step_once(&cfg, &req, WorkerScenario::Normal).expect("probe orphan");
    assert_eq!(probe, HostStepOutcome::OrphanGrandchildRunning);

    // Once the orphan grandchild exits (~0.6s), `host_run_to_resolution` cleanly converges to `Quarantined`.
    let resolved =
        host_run_to_resolution(&cfg, &req, WorkerScenario::Normal, Duration::from_secs(5))
            .expect("converge after orphan exits");
    assert_eq!(resolved, HostStepOutcome::Quarantined);
    assert_eq!(
        count_external_effects(&cfg.effect_log_path, &req).unwrap(),
        0
    );
}

#[test]
fn test_12_strict_vfs_executes_fullfsync_and_fails_closed_no_fallback() {
    let tmp = TempTestDir::new("strict-vfs-fullfsync");
    let cfg = tmp.host_config();
    let _snap = init_database(&cfg.db_path).expect("init_database");

    let req_ok = ReqId::parse("req-vfs-ok").unwrap();
    let before = strict_fullfsync_call_count();
    let mut barrier = open_child_barrier_connection(&cfg.db_path).expect("open strict vfs barrier");
    transition_state(
        &mut barrier,
        &req_ok,
        WalState::Unissued,
        WalState::Intent,
        None,
    )
    .expect("intent write via strict vfs");
    transition_state(
        &mut barrier,
        &req_ok,
        WalState::Intent,
        WalState::Started,
        None,
    )
    .expect("started barrier via strict vfs");
    let after = strict_fullfsync_call_count();
    assert!(
        after > before,
        "expected direct F_FULLFSYNC calls via nlc_strict_fullfsync (before={before}, after={after})"
    );

    // Inject F_FULLFSYNC error on THIS thread only: MUST fail closed with SQLITE_IOERR_FSYNC
    // instead of silently falling back to `fsync()` and returning SQLITE_OK!
    let req_fail = ReqId::parse("req-vfs-fail").unwrap();
    let _fault = ScopedFullfsyncFaultGuard::activate();
    let err = transition_state(
        &mut barrier,
        &req_fail,
        WalState::Unissued,
        WalState::Intent,
        None,
    );
    match err {
        Err(LedgerError::Sqlite(rusqlite::Error::SqliteFailure(f, _))) => {
            assert_eq!(
                f.extended_code,
                rusqlite::ffi::SQLITE_IOERR_FSYNC,
                "expected SQLITE_IOERR_FSYNC ({}), got extended_code={}",
                rusqlite::ffi::SQLITE_IOERR_FSYNC,
                f.extended_code
            );
        }
        other => panic!("expected fail-closed SQLITE_IOERR_FSYNC, got {other:?}"),
    }
}
