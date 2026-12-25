//! Custom SQLite VFS wrapper (`"nlc_strict_fullfsync"`) eliminating upstream SQLite `os_unix.c`'s
//! silent `F_FULLFSYNC -> fsync()` fallback (`C-WAL-1` residual TCB closure).
//!
//! All `unsafe` FFI code for SQLite's public `sqlite3_vfs` / `sqlite3_io_methods` C ABI is
//! strictly isolated in this module with individual `// SAFETY:` proofs.

// SAFETY: `strict_vfs.rs` implements SQLite's public C VFS ABI (`sqlite3_vfs`, `sqlite3_io_methods`)
// to invoke `fcntl(fd, F_FULLFSYNC, 0)` directly and return `SQLITE_IOERR_FSYNC` on any error
// without ever falling back to `fsync()`. Every `unsafe` construct below carries a `// SAFETY:` proof.
#![allow(unsafe_code)]

use std::cell::Cell;
use std::ffi::{CStr, c_char, c_int, c_void};
use std::io;
use std::mem::{align_of, size_of};
use std::os::fd::RawFd;
use std::ptr;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

use rusqlite::ffi;

// SAFETY: Exact C ABI function-pointer type matching `sqlite3_vfs::xDlSym` return type.
type DlSymResult = Option<unsafe extern "C" fn(*mut ffi::sqlite3_vfs, *mut c_void, *const c_char)>;

/// Public SQLite VFS name registered once per process for child barrier connections.
pub const STRICT_VFS_NAME: &str = "nlc_strict_fullfsync";
const STRICT_VFS_NAME_C: &CStr = c"nlc_strict_fullfsync";

static STRICT_FULLFSYNC_CALL_COUNT: AtomicU64 = AtomicU64::new(0);
static REGISTERED_VFS: OnceLock<Result<usize, i32>> = OnceLock::new();

thread_local! {
    static INJECT_FULLFSYNC_FAIL_THIS_THREAD: Cell<bool> = const { Cell::new(false) };
}

/// Returns the total number of direct `fcntl(fd, F_FULLFSYNC, 0)` barriers completed through
/// `"nlc_strict_fullfsync"` in this process.
#[must_use]
pub fn strict_fullfsync_call_count() -> u64 {
    STRICT_FULLFSYNC_CALL_COUNT.load(Ordering::SeqCst)
}

/// Thread-local RAII guard that forces `strict_sync` on the current thread to simulate an
/// `F_FULLFSYNC` kernel error (`ENOTTY`/`EIO`) and verify fail-closed `SQLITE_IOERR_FSYNC`
/// without affecting concurrent test threads.
#[derive(Debug)]
pub struct ScopedFullfsyncFaultGuard {
    prev: bool,
}

impl ScopedFullfsyncFaultGuard {
    /// Activates simulated `F_FULLFSYNC` failure on the current thread until dropped.
    #[must_use]
    pub fn activate() -> Self {
        let prev = INJECT_FULLFSYNC_FAIL_THIS_THREAD.with(|flag| {
            let old = flag.get();
            flag.set(true);
            old
        });
        Self { prev }
    }
}

impl Drop for ScopedFullfsyncFaultGuard {
    fn drop(&mut self) {
        INJECT_FULLFSYNC_FAIL_THIS_THREAD.with(|flag| flag.set(self.prev));
    }
}

#[repr(C)]
struct StrictVfsFile {
    /// Must be first field so `*mut ffi::sqlite3_file` casts directly to `*mut StrictVfsFile`.
    base: ffi::sqlite3_file,
    /// Independent `O_CLOEXEC` descriptor opened on the same vnode for direct `F_FULLFSYNC`
    /// (`-1` only for anonymous/temporary SQLite files).
    sync_fd: RawFd,
    /// Inner default `"unix"` VFS `sqlite3_file` located immediately after `StrictVfsFile`.
    inner: *mut ffi::sqlite3_file,
}

const fn header_aligned_size() -> usize {
    let raw = size_of::<StrictVfsFile>();
    let align = if align_of::<StrictVfsFile>() > 16 {
        align_of::<StrictVfsFile>()
    } else {
        16
    };
    let mask = align.saturating_sub(1);
    raw.saturating_add(mask) & !mask
}

const PERSISTENT_FILE_MASK: c_int = ffi::SQLITE_OPEN_MAIN_DB
    | ffi::SQLITE_OPEN_WAL
    | ffi::SQLITE_OPEN_MAIN_JOURNAL
    | ffi::SQLITE_OPEN_SUPER_JOURNAL;

// SAFETY: Caller passes a valid `StrictVfsFile` pointer initialized by `strict_open`.
#[inline]
unsafe fn inner_file(p_file: *mut ffi::sqlite3_file) -> *mut ffi::sqlite3_file {
    // SAFETY: `p_file` is `#[repr(C)]` starting with `sqlite3_file` and initialized by `strict_open`.
    unsafe { (*p_file.cast::<StrictVfsFile>()).inner }
}

// SAFETY: Caller passes a valid `StrictVfsFile` pointer whose `inner` was initialized by `strict_open`.
#[inline]
unsafe fn inner_methods(p_file: *mut ffi::sqlite3_file) -> *const ffi::sqlite3_io_methods {
    // SAFETY: `inner_file(p_file)` is non-null and initialized by `base_vfs.xOpen`.
    unsafe { (*inner_file(p_file)).pMethods }
}

// SAFETY: Caller passes our registered `sqlite3_vfs` pointer whose `pAppData` stores the base `"unix"` VFS.
#[inline]
unsafe fn base_vfs(p_vfs: *mut ffi::sqlite3_vfs) -> *mut ffi::sqlite3_vfs {
    // SAFETY: `pAppData` was initialized with a valid static `*mut sqlite3_vfs` during registration.
    unsafe { (*p_vfs).pAppData.cast::<ffi::sqlite3_vfs>() }
}

// SAFETY: SQLite invokes `xClose` once with a valid `StrictVfsFile` initialized by `strict_open`.
unsafe extern "C" fn strict_close(p_file: *mut ffi::sqlite3_file) -> c_int {
    let wrapper = p_file.cast::<StrictVfsFile>();
    // SAFETY: `p_file` is an open `StrictVfsFile`; `inner` and `sync_fd` were initialized by `strict_open`.
    let (inner, sync_fd) = unsafe { ((*wrapper).inner, (*wrapper).sync_fd) };
    let rc = if !inner.is_null() {
        // SAFETY: `inner` is valid when non-null; check `pMethods` and `xClose` before calling.
        let methods = unsafe { (*inner).pMethods };
        if !methods.is_null() {
            // SAFETY: `methods` is non-null and owned by the underlying `"unix"` VFS.
            if let Some(close_fn) = unsafe { (*methods).xClose } {
                // SAFETY: Delegating `xClose` once to the underlying VFS file handle.
                unsafe { close_fn(inner) }
            } else {
                ffi::SQLITE_OK
            }
        } else {
            ffi::SQLITE_OK
        }
    } else {
        ffi::SQLITE_OK
    };
    if sync_fd >= 0 {
        // SAFETY: `sync_fd` was opened exclusively by `strict_open` and is closed once here.
        let _close_rc = unsafe { libc::close(sync_fd) };
        // SAFETY: Clearing `sync_fd` to `-1` prevents any double-close.
        unsafe { (*wrapper).sync_fd = -1 };
    }
    rc
}

// SAFETY: SQLite invokes `xRead` with a valid open `StrictVfsFile` and valid output buffer `z_buf`.
unsafe extern "C" fn strict_read(
    p_file: *mut ffi::sqlite3_file,
    z_buf: *mut c_void,
    i_amt: c_int,
    i_ofst: ffi::sqlite3_int64,
) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile`; delegate directly to inner VFS `xRead`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xRead } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, z_buf, i_amt, i_ofst) }
    } else {
        ffi::SQLITE_IOERR_READ
    }
}

// SAFETY: SQLite invokes `xWrite` with a valid open `StrictVfsFile` and valid input buffer `z_buf`.
unsafe extern "C" fn strict_write(
    p_file: *mut ffi::sqlite3_file,
    z_buf: *const c_void,
    i_amt: c_int,
    i_ofst: ffi::sqlite3_int64,
) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile`; delegate directly to inner VFS `xWrite`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xWrite } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, z_buf, i_amt, i_ofst) }
    } else {
        ffi::SQLITE_IOERR_WRITE
    }
}

// SAFETY: SQLite invokes `xTruncate` with a valid open `StrictVfsFile`.
unsafe extern "C" fn strict_truncate(
    p_file: *mut ffi::sqlite3_file,
    size: ffi::sqlite3_int64,
) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile`; delegate directly to inner VFS `xTruncate`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xTruncate } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, size) }
    } else {
        ffi::SQLITE_IOERR_TRUNCATE
    }
}

// SAFETY: SQLite invokes `xSync` with a valid open `StrictVfsFile`.
unsafe extern "C" fn strict_sync(p_file: *mut ffi::sqlite3_file, _flags: c_int) -> c_int {
    if INJECT_FULLFSYNC_FAIL_THIS_THREAD.with(Cell::get) {
        return ffi::SQLITE_IOERR_FSYNC;
    }

    let wrapper = p_file.cast::<StrictVfsFile>();
    // SAFETY: `p_file` is an open `StrictVfsFile` initialized by `strict_open`.
    let (sync_fd, inner) = unsafe { ((*wrapper).sync_fd, (*wrapper).inner) };

    if sync_fd >= 0 {
        // Direct macOS `F_FULLFSYNC` on the file's vnode — ZERO silent fallback to `fsync()`!
        // SAFETY: `sync_fd` is a valid open descriptor owned by `StrictVfsFile`; `F_FULLFSYNC` takes
        // no pointer arguments.
        let rc = unsafe { libc::fcntl(sync_fd, libc::F_FULLFSYNC, 0) };
        if rc < 0 {
            return ffi::SQLITE_IOERR_FSYNC;
        }
        STRICT_FULLFSYNC_CALL_COUNT.fetch_add(1, Ordering::SeqCst);
    }

    // Invoke inner `xSync` with `SQLITE_SYNC_NORMAL` so SQLite's `unixSync` clears any internal
    // `UNIXFILE_DIRSYNC` flag without issuing a redundant second `F_FULLFSYNC`.
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xSync } {
        // SAFETY: Delegating post-barrier `SQLITE_SYNC_NORMAL` cleanup to inner file.
        unsafe { f(inner, ffi::SQLITE_SYNC_NORMAL) }
    } else {
        ffi::SQLITE_OK
    }
}

// SAFETY: SQLite invokes `xFileSize` with a valid open `StrictVfsFile` and writable `p_size`.
unsafe extern "C" fn strict_file_size(
    p_file: *mut ffi::sqlite3_file,
    p_size: *mut ffi::sqlite3_int64,
) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile`; delegate directly to inner VFS `xFileSize`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xFileSize } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, p_size) }
    } else {
        ffi::SQLITE_IOERR_FSTAT
    }
}

// SAFETY: SQLite invokes `xLock` with a valid open `StrictVfsFile`.
unsafe extern "C" fn strict_lock(p_file: *mut ffi::sqlite3_file, lock_type: c_int) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile`; delegate directly to inner VFS `xLock`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xLock } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, lock_type) }
    } else {
        ffi::SQLITE_IOERR_LOCK
    }
}

// SAFETY: SQLite invokes `xUnlock` with a valid open `StrictVfsFile`.
unsafe extern "C" fn strict_unlock(p_file: *mut ffi::sqlite3_file, lock_type: c_int) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile`; delegate directly to inner VFS `xUnlock`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xUnlock } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, lock_type) }
    } else {
        ffi::SQLITE_IOERR_UNLOCK
    }
}

// SAFETY: SQLite invokes `xCheckReservedLock` with a valid open `StrictVfsFile` and writable `p_res_out`.
unsafe extern "C" fn strict_check_reserved_lock(
    p_file: *mut ffi::sqlite3_file,
    p_res_out: *mut c_int,
) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile`; delegate directly to inner VFS.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xCheckReservedLock } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, p_res_out) }
    } else {
        ffi::SQLITE_IOERR_CHECKRESERVEDLOCK
    }
}

// SAFETY: SQLite invokes `xFileControl` with a valid open `StrictVfsFile` and valid `p_arg` for `op`.
unsafe extern "C" fn strict_file_control(
    p_file: *mut ffi::sqlite3_file,
    op: c_int,
    p_arg: *mut c_void,
) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile`; delegate directly to inner VFS.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xFileControl } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, op, p_arg) }
    } else {
        ffi::SQLITE_NOTFOUND
    }
}

// SAFETY: SQLite invokes `xSectorSize` with a valid open `StrictVfsFile`.
unsafe extern "C" fn strict_sector_size(p_file: *mut ffi::sqlite3_file) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile`; delegate directly to inner VFS.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xSectorSize } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner) }
    } else {
        4096
    }
}

// SAFETY: SQLite invokes `xDeviceCharacteristics` with a valid open `StrictVfsFile`.
unsafe extern "C" fn strict_device_characteristics(p_file: *mut ffi::sqlite3_file) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile`; delegate directly to inner VFS.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xDeviceCharacteristics } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner) }
    } else {
        0
    }
}

// SAFETY: SQLite invokes `xShmMap` with a valid open `StrictVfsFile` and writable `pp`.
unsafe extern "C" fn strict_shm_map(
    p_file: *mut ffi::sqlite3_file,
    i_pg: c_int,
    pgsz: c_int,
    b_extend: c_int,
    pp: *mut *mut c_void,
) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile` whose inner VFS exposes `xShmMap`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xShmMap } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, i_pg, pgsz, b_extend, pp) }
    } else {
        ffi::SQLITE_IOERR_SHMMAP
    }
}

// SAFETY: SQLite invokes `xShmLock` with a valid open `StrictVfsFile`.
unsafe extern "C" fn strict_shm_lock(
    p_file: *mut ffi::sqlite3_file,
    offset: c_int,
    n: c_int,
    flags: c_int,
) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile` whose inner VFS exposes `xShmLock`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xShmLock } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, offset, n, flags) }
    } else {
        ffi::SQLITE_IOERR_SHMLOCK
    }
}

// SAFETY: SQLite invokes `xShmBarrier` with a valid open `StrictVfsFile`.
unsafe extern "C" fn strict_shm_barrier(p_file: *mut ffi::sqlite3_file) {
    // SAFETY: `p_file` is an open `StrictVfsFile` whose inner VFS exposes `xShmBarrier`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xShmBarrier } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner) };
    }
}

// SAFETY: SQLite invokes `xShmUnmap` with a valid open `StrictVfsFile`.
unsafe extern "C" fn strict_shm_unmap(p_file: *mut ffi::sqlite3_file, delete_flag: c_int) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile` whose inner VFS exposes `xShmUnmap`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xShmUnmap } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, delete_flag) }
    } else {
        ffi::SQLITE_IOERR_CLOSE
    }
}

// SAFETY: SQLite invokes `xFetch` with a valid open `StrictVfsFile` and writable `pp`.
unsafe extern "C" fn strict_fetch(
    p_file: *mut ffi::sqlite3_file,
    i_ofst: ffi::sqlite3_int64,
    i_amt: c_int,
    pp: *mut *mut c_void,
) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile` whose inner VFS exposes `xFetch`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xFetch } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, i_ofst, i_amt, pp) }
    } else {
        ffi::SQLITE_IOERR_READ
    }
}

// SAFETY: SQLite invokes `xUnfetch` with a valid open `StrictVfsFile` and previously fetched `p`.
unsafe extern "C" fn strict_unfetch(
    p_file: *mut ffi::sqlite3_file,
    i_ofst: ffi::sqlite3_int64,
    p: *mut c_void,
) -> c_int {
    // SAFETY: `p_file` is an open `StrictVfsFile` whose inner VFS exposes `xUnfetch`.
    let inner = unsafe { inner_file(p_file) };
    // SAFETY: `inner` has valid `pMethods` initialized by `base_vfs.xOpen`.
    if let Some(f) = unsafe { (*inner_methods(p_file)).xUnfetch } {
        // SAFETY: Forwarding identical SQLite ABI arguments to inner file.
        unsafe { f(inner, i_ofst, p) }
    } else {
        ffi::SQLITE_OK
    }
}

static STRICT_IO_V1: ffi::sqlite3_io_methods = ffi::sqlite3_io_methods {
    iVersion: 1,
    xClose: Some(strict_close),
    xRead: Some(strict_read),
    xWrite: Some(strict_write),
    xTruncate: Some(strict_truncate),
    xSync: Some(strict_sync),
    xFileSize: Some(strict_file_size),
    xLock: Some(strict_lock),
    xUnlock: Some(strict_unlock),
    xCheckReservedLock: Some(strict_check_reserved_lock),
    xFileControl: Some(strict_file_control),
    xSectorSize: Some(strict_sector_size),
    xDeviceCharacteristics: Some(strict_device_characteristics),
    xShmMap: None,
    xShmLock: None,
    xShmBarrier: None,
    xShmUnmap: None,
    xFetch: None,
    xUnfetch: None,
};

static STRICT_IO_V2: ffi::sqlite3_io_methods = ffi::sqlite3_io_methods {
    iVersion: 2,
    xClose: Some(strict_close),
    xRead: Some(strict_read),
    xWrite: Some(strict_write),
    xTruncate: Some(strict_truncate),
    xSync: Some(strict_sync),
    xFileSize: Some(strict_file_size),
    xLock: Some(strict_lock),
    xUnlock: Some(strict_unlock),
    xCheckReservedLock: Some(strict_check_reserved_lock),
    xFileControl: Some(strict_file_control),
    xSectorSize: Some(strict_sector_size),
    xDeviceCharacteristics: Some(strict_device_characteristics),
    xShmMap: Some(strict_shm_map),
    xShmLock: Some(strict_shm_lock),
    xShmBarrier: Some(strict_shm_barrier),
    xShmUnmap: Some(strict_shm_unmap),
    xFetch: None,
    xUnfetch: None,
};

static STRICT_IO_V3: ffi::sqlite3_io_methods = ffi::sqlite3_io_methods {
    iVersion: 3,
    xClose: Some(strict_close),
    xRead: Some(strict_read),
    xWrite: Some(strict_write),
    xTruncate: Some(strict_truncate),
    xSync: Some(strict_sync),
    xFileSize: Some(strict_file_size),
    xLock: Some(strict_lock),
    xUnlock: Some(strict_unlock),
    xCheckReservedLock: Some(strict_check_reserved_lock),
    xFileControl: Some(strict_file_control),
    xSectorSize: Some(strict_sector_size),
    xDeviceCharacteristics: Some(strict_device_characteristics),
    xShmMap: Some(strict_shm_map),
    xShmLock: Some(strict_shm_lock),
    xShmBarrier: Some(strict_shm_barrier),
    xShmUnmap: Some(strict_shm_unmap),
    xFetch: Some(strict_fetch),
    xUnfetch: Some(strict_unfetch),
};

// SAFETY: SQLite invokes `xOpen` with our registered `p_vfs` and a `p_file` buffer of size `szOsFile`.
unsafe extern "C" fn strict_open(
    p_vfs: *mut ffi::sqlite3_vfs,
    z_name: ffi::sqlite3_filename,
    p_file: *mut ffi::sqlite3_file,
    flags: c_int,
    p_out_flags: *mut c_int,
) -> c_int {
    // SAFETY: `p_vfs` is our registered `sqlite3_vfs` wrapping the default `"unix"` VFS.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: `base` is non-null and initialized by SQLite.
    let Some(base_open) = (unsafe { (*base).xOpen }) else {
        return ffi::SQLITE_CANTOPEN;
    };

    let wrapper = p_file.cast::<StrictVfsFile>();
    // SAFETY: SQLite allocated `szOsFile = header_aligned_size() + (*base).szOsFile` bytes at `p_file`.
    let inner = unsafe {
        p_file
            .cast::<u8>()
            .add(header_aligned_size())
            .cast::<ffi::sqlite3_file>()
    };
    // SAFETY: `base` has positive `szOsFile`; zero-initialize header and inner buffer before `base_open`.
    let base_sz = usize::try_from(unsafe { (*base).szOsFile }).unwrap_or(0);
    // SAFETY: `wrapper` lies within the SQLite-allocated `p_file` buffer.
    unsafe {
        (*wrapper).base.pMethods = ptr::null();
        (*wrapper).sync_fd = -1;
        (*wrapper).inner = inner;
        ptr::write_bytes(inner.cast::<u8>(), 0, base_sz);
    }

    // SAFETY: Delegating open of `inner` to the default `"unix"` VFS.
    let rc = unsafe { base_open(base, z_name, inner, flags, p_out_flags) };
    if rc != ffi::SQLITE_OK {
        return rc;
    }

    // Open an independent `O_CLOEXEC` FD on named files for direct `F_FULLFSYNC` in `strict_sync`.
    // SAFETY: Checking whether `z_name` is non-null and non-empty C string provided by SQLite.
    let has_name = !z_name.is_null() && unsafe { *z_name != 0 };
    let mut sync_fd: RawFd = -1;
    if has_name {
        let want_rw = (flags & ffi::SQLITE_OPEN_READWRITE) != 0;
        let primary_flags = if want_rw {
            libc::O_RDWR | libc::O_CLOEXEC
        } else {
            libc::O_RDONLY | libc::O_CLOEXEC
        };
        // SAFETY: `z_name` is a valid NUL-terminated path just opened by `base_open`.
        let mut fd = unsafe { libc::open(z_name, primary_flags) };
        if fd < 0 && want_rw {
            // SAFETY: Fallback to `O_RDONLY | O_CLOEXEC` only when SQLite downgraded a read-only file.
            fd = unsafe { libc::open(z_name, libc::O_RDONLY | libc::O_CLOEXEC) };
        }
        if fd < 0 {
            let is_persistent = (flags & PERSISTENT_FILE_MASK) != 0;
            if is_persistent {
                // Fail closed for persistent DB/WAL/journal files: close `inner` and reject open.
                // SAFETY: `inner` was just opened by `base_open`.
                let inner_m = unsafe { (*inner).pMethods };
                if !inner_m.is_null() {
                    // SAFETY: `inner_m` is non-null.
                    if let Some(close_fn) = unsafe { (*inner_m).xClose } {
                        // SAFETY: Closing `inner` before failing `strict_open`.
                        let _close_rc = unsafe { close_fn(inner) };
                    }
                }
                return ffi::SQLITE_CANTOPEN;
            }
        } else {
            sync_fd = fd;
        }
    }

    // Mirror the inner VFS's exact `sqlite3_io_methods` capability tier (v1 / v2 / v3).
    // SAFETY: `base_open` returned `SQLITE_OK`, so `(*inner).pMethods` is a valid static method table.
    let inner_m = unsafe { (*inner).pMethods };
    if inner_m.is_null() {
        if sync_fd >= 0 {
            // SAFETY: Closing `sync_fd` on error path.
            let _rc = unsafe { libc::close(sync_fd) };
        }
        return ffi::SQLITE_CANTOPEN;
    }
    // SAFETY: `inner_m` was verified non-null above.
    let (inner_ver, has_shm, has_fetch) = unsafe {
        (
            (*inner_m).iVersion,
            (*inner_m).xShmMap.is_some(),
            (*inner_m).xFetch.is_some(),
        )
    };
    let table: *const ffi::sqlite3_io_methods = if inner_ver >= 3 && has_shm && has_fetch {
        ptr::addr_of!(STRICT_IO_V3)
    } else if inner_ver >= 2 && has_shm {
        ptr::addr_of!(STRICT_IO_V2)
    } else {
        ptr::addr_of!(STRICT_IO_V1)
    };

    // SAFETY: `wrapper` is uniquely initialized here before returning `SQLITE_OK` to SQLite.
    unsafe {
        (*wrapper).sync_fd = sync_fd;
        (*wrapper).base.pMethods = table;
    }
    ffi::SQLITE_OK
}

// SAFETY: SQLite invokes `xDelete` with our registered `p_vfs` and NUL-terminated `z_name`.
unsafe extern "C" fn strict_delete(
    p_vfs: *mut ffi::sqlite3_vfs,
    z_name: *const c_char,
    sync_dir: c_int,
) -> c_int {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xDelete` to underlying VFS.
    if let Some(f) = unsafe { (*base).xDelete } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, z_name, sync_dir) }
    } else {
        ffi::SQLITE_IOERR_DELETE
    }
}

// SAFETY: SQLite invokes `xAccess` with our registered `p_vfs`, `z_name`, and writable `p_res_out`.
unsafe extern "C" fn strict_access(
    p_vfs: *mut ffi::sqlite3_vfs,
    z_name: *const c_char,
    flags: c_int,
    p_res_out: *mut c_int,
) -> c_int {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xAccess` to underlying VFS.
    if let Some(f) = unsafe { (*base).xAccess } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, z_name, flags, p_res_out) }
    } else {
        ffi::SQLITE_IOERR_ACCESS
    }
}

// SAFETY: SQLite invokes `xFullPathname` with our registered `p_vfs`, `z_name`, and output buffer `z_out`.
unsafe extern "C" fn strict_full_pathname(
    p_vfs: *mut ffi::sqlite3_vfs,
    z_name: *const c_char,
    n_out: c_int,
    z_out: *mut c_char,
) -> c_int {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xFullPathname` to underlying VFS.
    if let Some(f) = unsafe { (*base).xFullPathname } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, z_name, n_out, z_out) }
    } else {
        ffi::SQLITE_CANTOPEN
    }
}

// SAFETY: SQLite invokes `xDlOpen` with our registered `p_vfs` and NUL-terminated `z_filename`.
unsafe extern "C" fn strict_dl_open(
    p_vfs: *mut ffi::sqlite3_vfs,
    z_filename: *const c_char,
) -> *mut c_void {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xDlOpen` to underlying VFS.
    if let Some(f) = unsafe { (*base).xDlOpen } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, z_filename) }
    } else {
        ptr::null_mut()
    }
}

// SAFETY: SQLite invokes `xDlError` with our registered `p_vfs` and output buffer `z_err_msg`.
unsafe extern "C" fn strict_dl_error(
    p_vfs: *mut ffi::sqlite3_vfs,
    n_byte: c_int,
    z_err_msg: *mut c_char,
) {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xDlError` to underlying VFS.
    if let Some(f) = unsafe { (*base).xDlError } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, n_byte, z_err_msg) };
    }
}

// SAFETY: SQLite invokes `xDlSym` with our registered `p_vfs`, handle, and symbol name.
unsafe extern "C" fn strict_dl_sym(
    p_vfs: *mut ffi::sqlite3_vfs,
    p_handle: *mut c_void,
    z_symbol: *const c_char,
) -> DlSymResult {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xDlSym` to underlying VFS.
    if let Some(f) = unsafe { (*base).xDlSym } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, p_handle, z_symbol) }
    } else {
        None
    }
}

// SAFETY: SQLite invokes `xDlClose` with our registered `p_vfs` and a handle opened by `xDlOpen`.
unsafe extern "C" fn strict_dl_close(p_vfs: *mut ffi::sqlite3_vfs, p_handle: *mut c_void) {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xDlClose` to underlying VFS.
    if let Some(f) = unsafe { (*base).xDlClose } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, p_handle) };
    }
}

// SAFETY: SQLite invokes `xRandomness` with our registered `p_vfs` and output buffer `z_out`.
unsafe extern "C" fn strict_randomness(
    p_vfs: *mut ffi::sqlite3_vfs,
    n_byte: c_int,
    z_out: *mut c_char,
) -> c_int {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xRandomness` to underlying VFS.
    if let Some(f) = unsafe { (*base).xRandomness } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, n_byte, z_out) }
    } else {
        0
    }
}

// SAFETY: SQLite invokes `xSleep` with our registered `p_vfs`.
unsafe extern "C" fn strict_sleep(p_vfs: *mut ffi::sqlite3_vfs, microseconds: c_int) -> c_int {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xSleep` to underlying VFS.
    if let Some(f) = unsafe { (*base).xSleep } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, microseconds) }
    } else {
        0
    }
}

// SAFETY: SQLite invokes `xCurrentTime` with our registered `p_vfs` and writable `pr_now`.
unsafe extern "C" fn strict_current_time(p_vfs: *mut ffi::sqlite3_vfs, pr_now: *mut f64) -> c_int {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xCurrentTime` to underlying VFS.
    if let Some(f) = unsafe { (*base).xCurrentTime } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, pr_now) }
    } else {
        ffi::SQLITE_ERROR
    }
}

// SAFETY: SQLite invokes `xGetLastError` with our registered `p_vfs` and output buffer `z_buf`.
unsafe extern "C" fn strict_get_last_error(
    p_vfs: *mut ffi::sqlite3_vfs,
    n_buf: c_int,
    z_buf: *mut c_char,
) -> c_int {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xGetLastError` to underlying VFS.
    if let Some(f) = unsafe { (*base).xGetLastError } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, n_buf, z_buf) }
    } else {
        0
    }
}

// SAFETY: SQLite invokes `xCurrentTimeInt64` with our registered `p_vfs` and writable `pi_now`.
unsafe extern "C" fn strict_current_time_int64(
    p_vfs: *mut ffi::sqlite3_vfs,
    pi_now: *mut ffi::sqlite3_int64,
) -> c_int {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xCurrentTimeInt64` to underlying VFS.
    if let Some(f) = unsafe { (*base).xCurrentTimeInt64 } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, pi_now) }
    } else {
        ffi::SQLITE_ERROR
    }
}

// SAFETY: SQLite invokes `xSetSystemCall` with our registered `p_vfs` and syscall name.
unsafe extern "C" fn strict_set_system_call(
    p_vfs: *mut ffi::sqlite3_vfs,
    z_name: *const c_char,
    p_new_func: ffi::sqlite3_syscall_ptr,
) -> c_int {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xSetSystemCall` to underlying VFS.
    if let Some(f) = unsafe { (*base).xSetSystemCall } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, z_name, p_new_func) }
    } else {
        ffi::SQLITE_NOTFOUND
    }
}

// SAFETY: SQLite invokes `xGetSystemCall` with our registered `p_vfs` and syscall name.
unsafe extern "C" fn strict_get_system_call(
    p_vfs: *mut ffi::sqlite3_vfs,
    z_name: *const c_char,
) -> ffi::sqlite3_syscall_ptr {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xGetSystemCall` to underlying VFS.
    if let Some(f) = unsafe { (*base).xGetSystemCall } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, z_name) }
    } else {
        None
    }
}

// SAFETY: SQLite invokes `xNextSystemCall` with our registered `p_vfs` and nullable `z_name`.
unsafe extern "C" fn strict_next_system_call(
    p_vfs: *mut ffi::sqlite3_vfs,
    z_name: *const c_char,
) -> *const c_char {
    // SAFETY: `p_vfs` wraps the default `"unix"` VFS stored in `pAppData`.
    let base = unsafe { base_vfs(p_vfs) };
    // SAFETY: Delegating `xNextSystemCall` to underlying VFS.
    if let Some(f) = unsafe { (*base).xNextSystemCall } {
        // SAFETY: Forwarding identical SQLite ABI arguments.
        unsafe { f(base, z_name) }
    } else {
        ptr::null()
    }
}

/// Registers `"nlc_strict_fullfsync"` once per process, wrapping SQLite's default `"unix"` VFS.
pub fn ensure_strict_vfs_registered() -> io::Result<()> {
    let res = *REGISTERED_VFS.get_or_init(|| {
        // SAFETY: `sqlite3_initialize` is idempotent and thread-safe in SQLite.
        let init_rc = unsafe { ffi::sqlite3_initialize() };
        if init_rc != ffi::SQLITE_OK {
            return Err(init_rc);
        }
        // SAFETY: Passing NULL requests SQLite's default VFS (`"unix"` on macOS).
        let base = unsafe { ffi::sqlite3_vfs_find(ptr::null()) };
        if base.is_null() {
            return Err(ffi::SQLITE_NOTFOUND);
        }
        // SAFETY: `base` is non-null and lives for the entire lifetime of SQLite.
        let (base_ver, base_sz, base_mx) =
            unsafe { ((*base).iVersion, (*base).szOsFile, (*base).mxPathname) };
        let Ok(header_i32) = c_int::try_from(header_aligned_size()) else {
            return Err(ffi::SQLITE_NOMEM);
        };
        let Some(total_sz) = base_sz.checked_add(header_i32) else {
            return Err(ffi::SQLITE_NOMEM);
        };

        let vfs = Box::new(ffi::sqlite3_vfs {
            iVersion: base_ver.min(3),
            szOsFile: total_sz,
            mxPathname: base_mx,
            pNext: ptr::null_mut(),
            zName: STRICT_VFS_NAME_C.as_ptr(),
            pAppData: base.cast::<c_void>(),
            xOpen: Some(strict_open),
            xDelete: Some(strict_delete),
            xAccess: Some(strict_access),
            xFullPathname: Some(strict_full_pathname),
            xDlOpen: Some(strict_dl_open),
            xDlError: Some(strict_dl_error),
            xDlSym: Some(strict_dl_sym),
            xDlClose: Some(strict_dl_close),
            xRandomness: Some(strict_randomness),
            xSleep: Some(strict_sleep),
            xCurrentTime: Some(strict_current_time),
            xGetLastError: Some(strict_get_last_error),
            xCurrentTimeInt64: Some(strict_current_time_int64),
            xSetSystemCall: Some(strict_set_system_call),
            xGetSystemCall: Some(strict_get_system_call),
            xNextSystemCall: Some(strict_next_system_call),
        });
        let raw_vfs = Box::into_raw(vfs);
        // SAFETY: `raw_vfs` is heap-allocated and intentionally leaked for process lifetime as
        // required by `sqlite3_vfs_register` (`makeDflt = 0`: opt-in for barrier connections).
        let reg_rc = unsafe { ffi::sqlite3_vfs_register(raw_vfs, 0) };
        if reg_rc != ffi::SQLITE_OK {
            // SAFETY: Registration failed, so SQLite did not retain `raw_vfs`; reclaim it.
            let _reclaimed = unsafe { Box::from_raw(raw_vfs) };
            return Err(reg_rc);
        }
        Ok(raw_vfs as usize)
    });

    match res {
        Ok(_) => Ok(()),
        Err(rc) => Err(io::Error::other(format!(
            "failed to register SQLite strict VFS (sqlite rc={rc})"
        ))),
    }
}
