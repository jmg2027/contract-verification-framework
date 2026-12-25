//! Minimal, locally audited macOS FFI wrappers (`G2 + I-G2a~c`, `G3`, `G4-normal`, bundled SQLite check).
//!
//! All `unsafe` blocks in `nlc-macos-ref` are strictly isolated in this module with `// SAFETY:` proofs.

// SAFETY: `sys.rs` is the macOS syscall FFI boundary (`flock`, `fcntl`, `fstat`, `posix_spawn`,
// `waitpid`, `raise`, `dladdr`); every `unsafe` block below carries an individual `// SAFETY:` proof,
// and all core/driver modules (`nlc-core`, `ledger.rs`, `lib.rs`, `main.rs`) contain zero `unsafe`.
#![allow(unsafe_code)]

use std::ffi::{CStr, CString, c_char, c_void};
use std::fs::OpenOptions;
use std::io;
use std::os::fd::{AsRawFd, BorrowedFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::Path;
use std::ptr;
use std::thread;
use std::time::{Duration, Instant};

use nlc_core::HostLockProof;

/// Fixed file descriptor slot inherited by the spawned child process for wrapper-only `flock` (`G2`).
/// Child seals this FD with `FD_CLOEXEC` immediately upon entry (`I-G2c`).
pub const CHILD_LOCK_FD: RawFd = 3;

/// Fixed file descriptor slot inherited by the child AND intentionally left WITHOUT `FD_CLOEXEC`
/// so descendant grandchildren inherit `tree.lock` (`OrphanGrandchildRunning` guard).
pub const TREE_LOCK_FD: RawFd = 4;

/// RAII guard tying [`HostLockProof`] strictly to the lifetime of the owned `flock` descriptor.
///
/// Safety invariant (Reviewer §2.2): `Drop` ONLY closes the descriptor (reducing this process's
/// reference count) and NEVER calls `flock(LOCK_UN)` automatically, so a panic or early-`?` unwind
/// cannot strip a newly spawned live child's shared Open File Description lock (`G2: Alive ≤ 1`).
///
/// On confirmed non-spawn release paths (`ReportOk`, `Quarantine`, `CleanFailed`, `TransientRetryable`),
/// callers invoke [`FlockGuard::unlock_and_close`] explicitly to release the kernel lock immediately
/// without waiting for another thread's in-progress macOS XNU `posix_spawn` (`fdcopy` → `fdexec`).
#[derive(Debug)]
pub struct FlockGuard {
    fd: Option<OwnedFd>,
    proof: HostLockProof,
}

impl FlockGuard {
    /// Borrows the [`HostLockProof`] bound to `&self` (cannot outlive the held `flock`).
    #[must_use]
    pub const fn proof(&self) -> &HostLockProof {
        &self.proof
    }

    /// Consumes the guard and returns the underlying [`OwnedFd`] WITHOUT unlocking
    /// (for ownership transfer to `posix_spawn`).
    #[must_use]
    pub fn into_owned_fd(mut self) -> Option<OwnedFd> {
        self.fd.take()
    }

    /// Explicitly unlocks (`flock(LOCK_UN)`) and closes the descriptor on a confirmed non-spawn
    /// host path (never call after `posix_spawn` succeeds!).
    pub fn unlock_and_close(mut self) {
        if let Some(fd) = self.fd.take() {
            // SAFETY: `fd` is a valid open descriptor owned exclusively on a confirmed non-spawn
            // release path; `LOCK_UN` before `close` avoids XNU `fdcopy` transient refcount retention.
            let _rc = unsafe { libc::flock(fd.as_raw_fd(), libc::LOCK_UN) };
            drop(fd);
        }
    }
}

impl Drop for FlockGuard {
    fn drop(&mut self) {
        // Fail-safe G2 default: ONLY close our own FD; never call `flock(LOCK_UN)` on unwind.
        drop(self.fd.take());
    }
}

/// Physically flushes a parent directory entry via Rust's `File::sync_all()` (pure macOS
/// `F_FULLFSYNC` with NO silent `fsync()` fallback). Fails closed with `ENOTTY`/`ENOTSUP` on
/// filesystems that do not honor `F_FULLFSYNC` (closing SQLite `os_unix.c`'s `full_fsync(dirfd, 0, 0)` gap).
pub fn sync_dir_fullfsync(dir: &Path) -> io::Result<()> {
    let dir_file = OpenOptions::new().read(true).open(dir)?;
    dir_file.sync_all()
}

/// Result of a non-blocking `flock(LOCK_EX | LOCK_NB)` attempt.
#[derive(Debug)]
pub enum FlockAttempt {
    /// Exclusive lock acquired; lifetime-bound via [`FlockGuard`].
    Acquired(FlockGuard),
    /// Lock is currently held by a live child process (`EWOULDBLOCK`): host must NOT spawn or quarantine.
    HeldByOther,
}

/// Opens (without ever unlinking, `I-G2b`) a fresh file descriptor with `O_CLOEXEC` and tries
/// `flock(LOCK_EX | LOCK_NB)` (`G2 + I-G2a`), retrying cleanly on `EINTR`.
pub fn open_and_try_lock(lock_path: &Path) -> io::Result<FlockAttempt> {
    // Rust std OpenOptions on Unix always sets O_CLOEXEC on the newly opened file descriptor.
    let file = OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .truncate(false)
        .mode(0o600)
        .open(lock_path)?;

    let raw_fd = file.as_raw_fd();
    loop {
        // SAFETY: `raw_fd` is a valid open file descriptor owned by `file` for the duration of the call.
        let rc = unsafe { libc::flock(raw_fd, libc::LOCK_EX | libc::LOCK_NB) };
        if rc == 0 {
            return Ok(FlockAttempt::Acquired(FlockGuard {
                fd: Some(OwnedFd::from(file)),
                proof: HostLockProof::from_acquired_flock(),
            }));
        }
        let err = io::Error::last_os_error();
        if err.raw_os_error() == Some(libc::EINTR) {
            continue;
        }
        if err.raw_os_error() == Some(libc::EWOULDBLOCK) {
            return Ok(FlockAttempt::HeldByOther);
        }
        return Err(err);
    }
}

/// Result of `libc::posix_spawn` (`G3 [Apple-XNU]`).
#[derive(Debug)]
pub enum SpawnOutcome {
    /// Child process spawned and inherited `CHILD_LOCK_FD` + `TREE_LOCK_FD`; host's own FDs are already closed (`I-G2a`).
    Spawned(libc::pid_t),
    /// Atomic `G3` kernel rejection (`C = 0` guaranteed; no child exists).
    /// Returns both still-locked `FlockGuard`s so the host can persist `CleanFailed` WHILE holding `flock`!
    CleanReject {
        errno: i32,
        lock_guard: FlockGuard,
        tree_guard: FlockGuard,
    },
}

struct SpawnFileActions {
    raw: libc::posix_spawn_file_actions_t,
}

impl SpawnFileActions {
    fn new() -> io::Result<Self> {
        let mut raw: libc::posix_spawn_file_actions_t = ptr::null_mut();
        // SAFETY: `raw` is a valid stack pointer initialized by `posix_spawn_file_actions_init`.
        let rc = unsafe { libc::posix_spawn_file_actions_init(&mut raw) };
        if rc != 0 {
            return Err(io::Error::from_raw_os_error(rc));
        }
        Ok(Self { raw })
    }

    fn add_dup2(&mut self, from: RawFd, to: RawFd) -> io::Result<()> {
        // SAFETY: `self.raw` was initialized by `posix_spawn_file_actions_init` and has not been destroyed.
        let rc = unsafe { libc::posix_spawn_file_actions_adddup2(&mut self.raw, from, to) };
        if rc != 0 {
            return Err(io::Error::from_raw_os_error(rc));
        }
        Ok(())
    }
}

impl Drop for SpawnFileActions {
    fn drop(&mut self) {
        // SAFETY: `self.raw` was initialized by `posix_spawn_file_actions_init` and is destroyed once here.
        let _rc = unsafe { libc::posix_spawn_file_actions_destroy(&mut self.raw) };
    }
}

struct SpawnAttr {
    raw: libc::posix_spawnattr_t,
}

impl SpawnAttr {
    fn new_cloexec_default() -> io::Result<Self> {
        let mut raw: libc::posix_spawnattr_t = ptr::null_mut();
        // SAFETY: `raw` is a valid stack pointer initialized by `posix_spawnattr_init`.
        let rc = unsafe { libc::posix_spawnattr_init(&mut raw) };
        if rc != 0 {
            return Err(io::Error::from_raw_os_error(rc));
        }
        let mut attr = Self { raw };
        #[allow(clippy::cast_possible_truncation)]
        let flags: libc::c_short = libc::POSIX_SPAWN_CLOEXEC_DEFAULT as libc::c_short;
        // SAFETY: `attr.raw` is initialized; `POSIX_SPAWN_CLOEXEC_DEFAULT` ensures ONLY explicitly
        // dup2'd FDs survive into the child (preventing accidental host FD leaks).
        let rc2 = unsafe { libc::posix_spawnattr_setflags(&mut attr.raw, flags) };
        if rc2 != 0 {
            return Err(io::Error::from_raw_os_error(rc2));
        }
        Ok(attr)
    }
}

impl Drop for SpawnAttr {
    fn drop(&mut self) {
        // SAFETY: `self.raw` was initialized by `posix_spawnattr_init` and is destroyed once here.
        let _rc = unsafe { libc::posix_spawnattr_destroy(&mut self.raw) };
    }
}

/// Ensures `src_fd >= min_fd` (above `{CHILD_LOCK_FD, TREE_LOCK_FD}`) so
/// `posix_spawn_file_actions_adddup2` NEVER collides across targets and ALWAYS clears `FD_CLOEXEC`
/// in the child while keeping `O_CLOEXEC` on the host's own FD.
fn relocate_fd_at_least(lock_fd: OwnedFd, min_fd: RawFd) -> io::Result<OwnedFd> {
    let raw = lock_fd.as_raw_fd();
    if raw >= min_fd {
        return Ok(lock_fd);
    }
    // SAFETY: `raw` is a valid open file descriptor owned by `lock_fd`. `F_DUPFD_CLOEXEC` creates
    // a duplicate descriptor >= `min_fd` sharing the same Open File Description (preserving `flock`).
    let dup_fd = unsafe { libc::fcntl(raw, libc::F_DUPFD_CLOEXEC, min_fd) };
    if dup_fd < 0 {
        return Err(io::Error::last_os_error());
    }
    drop(lock_fd);
    // SAFETY: `dup_fd` is a newly created valid file descriptor returned by `fcntl(F_DUPFD_CLOEXEC)`
    // with exclusive ownership transferred to `OwnedFd`.
    Ok(unsafe { OwnedFd::from_raw_fd(dup_fd) })
}

/// Spawns `exe` with `args` using **`libc::posix_spawn`** directly (NEVER `posix_spawnp`, per `G3`)
/// with `POSIX_SPAWN_CLOEXEC_DEFAULT` while transferring:
/// - `lock_guard` to `CHILD_LOCK_FD` (fd 3, sealed `FD_CLOEXEC` by child per `I-G2c`), and
/// - `tree_guard` to `TREE_LOCK_FD` (fd 4, kept inheritable across grandchildren for orphan detection).
///
/// - On `rc == 0` (`Spawned`): host immediately closes both lock FDs (`I-G2a`) before returning.
/// - On `rc != 0` (`CleanReject`): returns both still-held [`FlockGuard`]s so host can persist
///   `CleanFailed` atomically under `flock` before releasing them!
pub fn posix_spawn_with_locks(
    exe: &Path,
    args: &[String],
    lock_guard: FlockGuard,
    tree_guard: FlockGuard,
) -> io::Result<SpawnOutcome> {
    let c_exe = CString::new(exe.as_os_str().as_bytes())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "exe path contains NUL byte"))?;

    let mut c_args: Vec<CString> = Vec::with_capacity(args.len().saturating_add(1));
    c_args.push(c_exe.clone());
    for arg in args {
        let c_arg = CString::new(arg.as_bytes()).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidInput, "argument contains NUL byte")
        })?;
        c_args.push(c_arg);
    }
    let mut argv: Vec<*mut c_char> = c_args.iter().map(|s| s.as_ptr().cast_mut()).collect();
    argv.push(ptr::null_mut());

    let mut c_envs: Vec<CString> = Vec::new();
    for (k, v) in std::env::vars_os() {
        let mut entry = Vec::with_capacity(k.len().saturating_add(v.len()).saturating_add(1));
        entry.extend_from_slice(k.as_bytes());
        entry.push(b'=');
        entry.extend_from_slice(v.as_bytes());
        if let Ok(c_entry) = CString::new(entry) {
            c_envs.push(c_entry);
        }
    }
    let mut envp: Vec<*mut c_char> = c_envs.iter().map(|s| s.as_ptr().cast_mut()).collect();
    envp.push(ptr::null_mut());

    let raw_lock = lock_guard
        .into_owned_fd()
        .ok_or_else(|| io::Error::other("lock FlockGuard already consumed"))?;
    let raw_tree = tree_guard
        .into_owned_fd()
        .ok_or_else(|| io::Error::other("tree FlockGuard already consumed"))?;
    let min_safe_fd = TREE_LOCK_FD.saturating_add(1);
    let host_lock_fd = relocate_fd_at_least(raw_lock, min_safe_fd)?;
    let host_tree_fd = relocate_fd_at_least(raw_tree, min_safe_fd)?;

    let mut actions = SpawnFileActions::new()?;
    // Under POSIX_SPAWN_CLOEXEC_DEFAULT on macOS, `adddup2(fd, fd)` preserves stdin/stdout/stderr
    // while every other unspecified host FD is closed atomically in the kernel.
    actions.add_dup2(0, 0)?;
    actions.add_dup2(1, 1)?;
    actions.add_dup2(2, 2)?;
    actions.add_dup2(host_lock_fd.as_raw_fd(), CHILD_LOCK_FD)?;
    actions.add_dup2(host_tree_fd.as_raw_fd(), TREE_LOCK_FD)?;

    let attr = SpawnAttr::new_cloexec_default()?;

    let mut pid: libc::pid_t = 0;
    // SAFETY: `pid` is a valid writable stack `pid_t` (no EFAULT copyout under G3); `c_exe` is
    // NUL-terminated; `actions.raw` and `attr.raw` are initialized; `argv` and `envp` are
    // NULL-terminated arrays of valid NUL-terminated pointers outliving this syscall.
    let rc = unsafe {
        libc::posix_spawn(
            &mut pid,
            c_exe.as_ptr(),
            &actions.raw,
            &attr.raw,
            argv.as_ptr(),
            envp.as_ptr(),
        )
    };

    drop(actions);
    drop(attr);

    if rc == 0 {
        // `I-G2a`: Host MUST close its own lock FDs immediately after successful `posix_spawn`.
        drop(host_lock_fd);
        drop(host_tree_fd);
        Ok(SpawnOutcome::Spawned(pid))
    } else {
        // Keep both `flock`s held so caller can persist `Intent -> CleanFailed` without releasing locks!
        Ok(SpawnOutcome::CleanReject {
            errno: rc,
            lock_guard: FlockGuard {
                fd: Some(host_lock_fd),
                proof: HostLockProof::from_acquired_flock(),
            },
            tree_guard: FlockGuard {
                fd: Some(host_tree_fd),
                proof: HostLockProof::from_acquired_flock(),
            },
        })
    }
}

fn verify_fd_matches_path_inode(fd: RawFd, expected_path: &Path, label: &str) -> io::Result<()> {
    let expected_meta = std::fs::metadata(expected_path)?;
    let mut st: libc::stat = {
        // SAFETY: `libc::stat` is a plain C struct of integers where zero-initialization is valid.
        unsafe { std::mem::zeroed() }
    };
    // SAFETY: `st` is a valid mutable stack `libc::stat` pointer; `fstat` writes to it if `fd` is open.
    let stat_rc = unsafe { libc::fstat(fd, &mut st) };
    if stat_rc < 0 {
        return Err(io::Error::last_os_error());
    }
    // INVARIANT: macOS `st_dev` is non-negative device id (`dev_t` -> `u64` matches `MetadataExt::dev()`).
    #[allow(clippy::cast_sign_loss)]
    let fd_dev = st.st_dev as u64;
    let fd_ino = st.st_ino;
    if fd_dev != expected_meta.dev() || fd_ino != expected_meta.ino() {
        return Err(io::Error::other(format!(
            "{label} inode does not match expected request lock file"
        )));
    }
    Ok(())
}

/// Child-side `I-G2c` + orphan-grandchild tree lock hygiene:
/// 1. Verifies `CHILD_LOCK_FD` (fd 3) inode matches `expected_lock_path` and sets `FD_CLOEXEC`
///    so grandchildren CANNOT inherit the wrapper lock (`I-G2c`).
/// 2. Verifies `TREE_LOCK_FD` (fd 4) inode matches `expected_tree_lock_path` and ensures
///    `FD_CLOEXEC` is CLEARED so descendant grandchildren DO inherit `tree.lock`, enabling the
///    host to distinguish `OrphanGrandchildRunning` from a dead subtree before quarantining.
pub fn child_seal_inherited_lock_fds(
    expected_lock_path: &Path,
    expected_tree_lock_path: &Path,
) -> io::Result<()> {
    verify_fd_matches_path_inode(CHILD_LOCK_FD, expected_lock_path, "CHILD_LOCK_FD")?;
    verify_fd_matches_path_inode(TREE_LOCK_FD, expected_tree_lock_path, "TREE_LOCK_FD")?;

    // 1. Seal wrapper lock (`FD_CLOEXEC` ON).
    // SAFETY: `CHILD_LOCK_FD` was just verified open via `fstat`.
    let flags = unsafe { libc::fcntl(CHILD_LOCK_FD, libc::F_GETFD) };
    if flags < 0 {
        return Err(io::Error::last_os_error());
    }
    let new_flags = flags | libc::FD_CLOEXEC;
    // SAFETY: setting `FD_CLOEXEC` on verified open `CHILD_LOCK_FD` blocks grandchild inheritance.
    let rc = unsafe { libc::fcntl(CHILD_LOCK_FD, libc::F_SETFD, new_flags) };
    if rc < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: read-back verification on verified open `CHILD_LOCK_FD`.
    let verify = unsafe { libc::fcntl(CHILD_LOCK_FD, libc::F_GETFD) };
    if verify < 0 || (verify & libc::FD_CLOEXEC) == 0 {
        return Err(io::Error::other(
            "failed to verify FD_CLOEXEC on CHILD_LOCK_FD",
        ));
    }

    // 2. Ensure tree lock (`FD_CLOEXEC` OFF) remains inheritable by grandchildren.
    // SAFETY: `TREE_LOCK_FD` was just verified open via `fstat`.
    let tree_flags = unsafe { libc::fcntl(TREE_LOCK_FD, libc::F_GETFD) };
    if tree_flags < 0 {
        return Err(io::Error::last_os_error());
    }
    if (tree_flags & libc::FD_CLOEXEC) != 0 {
        let cleared = tree_flags & !libc::FD_CLOEXEC;
        // SAFETY: clearing `FD_CLOEXEC` on verified open `TREE_LOCK_FD` preserves grandchild inheritance.
        let rc2 = unsafe { libc::fcntl(TREE_LOCK_FD, libc::F_SETFD, cleared) };
        if rc2 < 0 {
            return Err(io::Error::last_os_error());
        }
    }
    Ok(())
}

/// Queries whether a file descriptor currently has `FD_CLOEXEC` set.
pub fn is_fd_cloexec(fd: BorrowedFd<'_>) -> io::Result<bool> {
    // SAFETY: `fd` is a valid borrowed open file descriptor; `F_GETFD` reads no pointers.
    let flags = unsafe { libc::fcntl(fd.as_raw_fd(), libc::F_GETFD) };
    if flags < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok((flags & libc::FD_CLOEXEC) != 0)
}

/// Non-crash normal lifecycle `waitpid` (`G4-normal`). Never used for crash recovery.
pub fn waitpid_reap(pid: libc::pid_t) -> io::Result<i32> {
    let mut status: libc::c_int = 0;
    loop {
        // SAFETY: `status` is a valid writable `c_int` pointer; `pid` is a child spawned by this process.
        let rc = unsafe { libc::waitpid(pid, &mut status, 0) };
        if rc < 0 {
            let err = io::Error::last_os_error();
            if err.raw_os_error() == Some(libc::EINTR) {
                continue;
            }
            return Err(err);
        }
        return Ok(status);
    }
}

/// Non-blocking deadline-bounded `waitpid(..., WNOHANG)` for `host_run_to_resolution`.
/// Returns `Ok(Some(status))` once reaped, or `Ok(None)` if `started_at.elapsed() >= timeout`.
pub fn waitpid_reap_bounded(
    pid: libc::pid_t,
    started_at: Instant,
    timeout: Duration,
) -> io::Result<Option<i32>> {
    let mut status: libc::c_int = 0;
    loop {
        // SAFETY: `status` is a valid writable `c_int` pointer; `WNOHANG` returns immediately.
        let rc = unsafe { libc::waitpid(pid, &mut status, libc::WNOHANG) };
        if rc < 0 {
            let err = io::Error::last_os_error();
            if err.raw_os_error() == Some(libc::EINTR) {
                continue;
            }
            return Err(err);
        }
        if rc > 0 {
            return Ok(Some(status));
        }
        if started_at.elapsed() >= timeout {
            return Ok(None);
        }
        thread::sleep(Duration::from_millis(5));
    }
}

/// Deterministic fault-injection helper: terminates the current worker process immediately via `SIGKILL`.
pub fn raise_sigkill_now() -> ! {
    // SAFETY: `libc::raise(SIGKILL)` terminates the current process immediately without unwinding.
    let _rc = unsafe { libc::raise(libc::SIGKILL) };
    std::process::abort()
}

/// Verifies at runtime via `dladdr` base-address equality (`dli_fbase`) that `sqlite3_libversion`
/// is statically bundled inside our own executable image (NOT loaded from `/usr/lib/libsqlite3.dylib`
/// or any external Homebrew `libsqlite3.*.dylib`) (`C-WAL-1`).
pub fn verify_bundled_upstream_sqlite() -> io::Result<(bool, String)> {
    let mut sqlite_info = libc::Dl_info {
        dli_fname: ptr::null(),
        dli_fbase: ptr::null_mut(),
        dli_sname: ptr::null(),
        dli_saddr: ptr::null_mut(),
    };
    let mut self_info = libc::Dl_info {
        dli_fname: ptr::null(),
        dli_fbase: ptr::null_mut(),
        dli_sname: ptr::null(),
        dli_saddr: ptr::null_mut(),
    };
    let sqlite_sym: *const c_void = rusqlite::ffi::sqlite3_libversion as *const c_void;
    let self_sym: *const c_void = verify_bundled_upstream_sqlite as *const c_void;
    // SAFETY: `sqlite_sym` and `self_sym` are valid function pointers; `sqlite_info` and `self_info`
    // are valid mutable stack `Dl_info` structs.
    let ok1 = unsafe { libc::dladdr(sqlite_sym, &mut sqlite_info) };
    // SAFETY: same as above for `self_sym` and `self_info`.
    let ok2 = unsafe { libc::dladdr(self_sym, &mut self_info) };
    if ok1 == 0 || ok2 == 0 || sqlite_info.dli_fname.is_null() {
        return Err(io::Error::other("dladdr failed for sqlite3_libversion"));
    }
    // SAFETY: `dladdr` succeeded and `sqlite_info.dli_fname` is a non-null static C string.
    let image_path = unsafe { CStr::from_ptr(sqlite_info.dli_fname) }
        .to_string_lossy()
        .into_owned();
    let is_same_image =
        !sqlite_info.dli_fbase.is_null() && sqlite_info.dli_fbase == self_info.dli_fbase;
    Ok((is_same_image, image_path))
}
