#[cfg(windows)]
mod imp {
//! Minimal hand-written Win32 FFI (kernel32 only) and a small file wrapper.
//!
//! Everything the CAS and WAL need: `CreateFileW`, `ReadFile`, `WriteFile`,
//! `SetFilePointerEx`, `GetFileSizeEx`, `SetEndOfFile`, `FlushFileBuffers`,
//! `LockFileEx`/`UnlockFileEx`, `MoveFileExW`, `DeleteFileW`, `CloseHandle`,
//! `GetLastError`, `TerminateProcess`.

use crate::WireError;
use std::ffi::c_void;
use std::os::windows::ffi::OsStrExt;
use std::path::Path;

type Handle = isize;

#[repr(C)]
struct Overlapped {
    internal: usize,
    internal_high: usize,
    offset: u32,
    offset_high: u32,
    h_event: Handle,
}

#[link(name = "kernel32")]
unsafe extern "system" {
    fn CreateFileW(
        name: *const u16,
        access: u32,
        share: u32,
        sa: *mut c_void,
        disp: u32,
        flags: u32,
        template: Handle,
    ) -> Handle;
    fn CloseHandle(h: Handle) -> i32;
    fn ReadFile(h: Handle, buf: *mut u8, n: u32, read: *mut u32, ov: *mut c_void) -> i32;
    fn WriteFile(h: Handle, buf: *const u8, n: u32, written: *mut u32, ov: *mut c_void) -> i32;
    fn SetFilePointerEx(h: Handle, dist: i64, newpos: *mut i64, method: u32) -> i32;
    fn GetFileSizeEx(h: Handle, size: *mut i64) -> i32;
    fn SetEndOfFile(h: Handle) -> i32;
    fn FlushFileBuffers(h: Handle) -> i32;
    fn LockFileEx(
        h: Handle,
        flags: u32,
        reserved: u32,
        lo: u32,
        hi: u32,
        ov: *mut Overlapped,
    ) -> i32;
    fn UnlockFileEx(h: Handle, reserved: u32, lo: u32, hi: u32, ov: *mut Overlapped) -> i32;
    fn MoveFileExW(from: *const u16, to: *const u16, flags: u32) -> i32;
    fn DeleteFileW(name: *const u16) -> i32;
    fn GetLastError() -> u32;
    fn GetCurrentProcess() -> Handle;
    fn GetCurrentProcessId() -> u32;
    fn TerminateProcess(h: Handle, code: u32) -> i32;
}

pub const ERROR_FILE_NOT_FOUND: u32 = 2;
pub const ERROR_PATH_NOT_FOUND: u32 = 3;
pub const ERROR_ACCESS_DENIED: u32 = 5;
pub const ERROR_SHARING_VIOLATION: u32 = 32;
pub const ERROR_FILE_EXISTS: u32 = 80;
pub const ERROR_ALREADY_EXISTS: u32 = 183;

const GENERIC_READ: u32 = 0x8000_0000;
const GENERIC_WRITE: u32 = 0x4000_0000;
const FILE_SHARE_READ: u32 = 1;
const FILE_SHARE_WRITE: u32 = 2;
const FILE_SHARE_DELETE: u32 = 4;
const CREATE_NEW: u32 = 1;
const OPEN_EXISTING: u32 = 3;
const OPEN_ALWAYS: u32 = 4;
const FILE_ATTRIBUTE_NORMAL: u32 = 0x80;
const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
const LOCKFILE_EXCLUSIVE_LOCK: u32 = 2;
const FILE_BEGIN: u32 = 0;
const INVALID_HANDLE_VALUE: Handle = -1;

pub fn last_error() -> u32 {
    unsafe { GetLastError() }
}

pub fn pid() -> u32 {
    unsafe { GetCurrentProcessId() }
}

/// TerminateProcess(self): no destructors, no atexit, no stdio flush.
pub fn terminate_self(code: u32) -> ! {
    unsafe {
        TerminateProcess(GetCurrentProcess(), code);
    }
    std::process::abort()
}

fn wide(p: &Path) -> Vec<u16> {
    let mut v: Vec<u16> = p.as_os_str().encode_wide().collect();
    v.push(0);
    v
}

pub fn io_err(op: &'static str, path: &Path, code: u32) -> WireError {
    WireError::Io {
        op,
        path: path.display().to_string(),
        code,
    }
}

/// A Win32 file handle (closed on drop).
pub struct WinFile {
    h: Handle,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Open {
    /// Existing file, read only, shared with everybody (readers never lock).
    ReadShared,
    /// Existing-or-new file, read/write, shared read+write+delete.
    ReadWriteShared,
    /// New file, write only, no sharing (CAS temp files); fails if it exists.
    CreateNewExclusive,
    /// Existing-or-new file, read/write, no sharing (lock file).
    LockFile,
    /// Directory handle for FlushFileBuffers (BACKUP_SEMANTICS).
    Directory,
}

impl WinFile {
    pub fn open(path: &Path, mode: Open) -> Result<WinFile, WireError> {
        let (access, share, disp, flags) = match mode {
            Open::ReadShared => (
                GENERIC_READ,
                FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                OPEN_EXISTING,
                FILE_ATTRIBUTE_NORMAL,
            ),
            Open::ReadWriteShared => (
                GENERIC_READ | GENERIC_WRITE,
                FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                OPEN_ALWAYS,
                FILE_ATTRIBUTE_NORMAL,
            ),
            Open::CreateNewExclusive => (GENERIC_WRITE, 0, CREATE_NEW, FILE_ATTRIBUTE_NORMAL),
            Open::LockFile => (
                GENERIC_READ | GENERIC_WRITE,
                FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                OPEN_ALWAYS,
                FILE_ATTRIBUTE_NORMAL,
            ),
            Open::Directory => (
                GENERIC_WRITE,
                FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                OPEN_EXISTING,
                FILE_FLAG_BACKUP_SEMANTICS,
            ),
        };
        let w = wide(path);
        let h = unsafe {
            CreateFileW(
                w.as_ptr(),
                access,
                share,
                std::ptr::null_mut(),
                disp,
                flags,
                0,
            )
        };
        if h == INVALID_HANDLE_VALUE {
            return Err(io_err("CreateFileW", path, last_error()));
        }
        Ok(WinFile { h })
    }

    pub fn len(&self, path: &Path) -> Result<u64, WireError> {
        let mut n: i64 = 0;
        if unsafe { GetFileSizeEx(self.h, &mut n) } == 0 {
            return Err(io_err("GetFileSizeEx", path, last_error()));
        }
        Ok(n as u64)
    }

    pub fn seek(&self, off: u64, path: &Path) -> Result<(), WireError> {
        let mut np: i64 = 0;
        if unsafe { SetFilePointerEx(self.h, off as i64, &mut np, FILE_BEGIN) } == 0 {
            return Err(io_err("SetFilePointerEx", path, last_error()));
        }
        Ok(())
    }

    pub fn write_all(&self, mut buf: &[u8], path: &Path) -> Result<(), WireError> {
        while !buf.is_empty() {
            let n = buf.len().min(1 << 30) as u32;
            let mut done: u32 = 0;
            let ok = unsafe { WriteFile(self.h, buf.as_ptr(), n, &mut done, std::ptr::null_mut()) };
            if ok == 0 || done == 0 {
                return Err(io_err("WriteFile", path, last_error()));
            }
            buf = &buf[done as usize..];
        }
        Ok(())
    }

    pub fn write_at(&self, off: u64, buf: &[u8], path: &Path) -> Result<(), WireError> {
        self.seek(off, path)?;
        self.write_all(buf, path)
    }

    /// Reads up to `buf.len()` bytes at the current position; returns bytes read.
    fn read_some(&self, buf: &mut [u8], path: &Path) -> Result<usize, WireError> {
        let n = buf.len().min(1 << 30) as u32;
        let mut done: u32 = 0;
        let ok = unsafe { ReadFile(self.h, buf.as_mut_ptr(), n, &mut done, std::ptr::null_mut()) };
        if ok == 0 {
            return Err(io_err("ReadFile", path, last_error()));
        }
        Ok(done as usize)
    }

    /// Reads the whole file from offset 0.
    pub fn read_to_end(&self, path: &Path) -> Result<Vec<u8>, WireError> {
        let len = self.len(path)? as usize;
        self.seek(0, path)?;
        let mut v = vec![0u8; len];
        let mut got = 0usize;
        while got < len {
            let n = self.read_some(&mut v[got..], path)?;
            if n == 0 {
                break;
            }
            got += n;
        }
        v.truncate(got);
        Ok(v)
    }

    pub fn set_len(&self, len: u64, path: &Path) -> Result<(), WireError> {
        self.seek(len, path)?;
        if unsafe { SetEndOfFile(self.h) } == 0 {
            return Err(io_err("SetEndOfFile", path, last_error()));
        }
        Ok(())
    }

    pub fn flush(&self, path: &Path) -> Result<(), WireError> {
        if unsafe { FlushFileBuffers(self.h) } == 0 {
            return Err(io_err("FlushFileBuffers", path, last_error()));
        }
        Ok(())
    }

    /// Blocking exclusive lock of byte 0 of this (dedicated lock) file.
    pub fn lock_exclusive(&self, path: &Path) -> Result<(), WireError> {
        let mut ov = Overlapped {
            internal: 0,
            internal_high: 0,
            offset: 0,
            offset_high: 0,
            h_event: 0,
        };
        if unsafe { LockFileEx(self.h, LOCKFILE_EXCLUSIVE_LOCK, 0, 1, 0, &mut ov) } == 0 {
            return Err(io_err("LockFileEx", path, last_error()));
        }
        Ok(())
    }

    pub fn unlock(&self) {
        let mut ov = Overlapped {
            internal: 0,
            internal_high: 0,
            offset: 0,
            offset_high: 0,
            h_event: 0,
        };
        unsafe {
            UnlockFileEx(self.h, 0, 1, 0, &mut ov);
        }
    }
}

impl Drop for WinFile {
    fn drop(&mut self) {
        unsafe {
            CloseHandle(self.h);
        }
    }
}

/// `MoveFileExW(from, to, 0)` â€” never MOVEFILE_REPLACE_EXISTING. Returns the Win32 error.
pub fn move_no_replace(from: &Path, to: &Path) -> Result<(), u32> {
    let a = wide(from);
    let b = wide(to);
    if unsafe { MoveFileExW(a.as_ptr(), b.as_ptr(), 0) } == 0 {
        Err(last_error())
    } else {
        Ok(())
    }
}

/// `DeleteFileW`; a missing file is not an error.
pub fn delete_file(p: &Path) -> Result<(), WireError> {
    let w = wide(p);
    if unsafe { DeleteFileW(w.as_ptr()) } == 0 {
        let e = last_error();
        if e != ERROR_FILE_NOT_FOUND && e != ERROR_PATH_NOT_FOUND {
            return Err(io_err("DeleteFileW", p, e));
        }
    }
    Ok(())
}

/// Flushes a directory entry table (`FILE_FLAG_BACKUP_SEMANTICS`).
pub fn flush_dir(dir: &Path) -> Result<(), WireError> {
    let f = WinFile::open(dir, Open::Directory)?;
    f.flush(dir)
}

}

#[cfg(unix)]
mod imp {
    use crate::WireError;
    use std::fs::{File, OpenOptions};
    use std::io::{Read, Seek, SeekFrom, Write};
    use std::os::unix::io::AsRawFd;
    use std::path::Path;

    unsafe extern "C" {
        fn flock(fd: i32, operation: i32) -> i32;
        fn _exit(status: i32) -> !;
    }

    const LOCK_EX: i32 = 2;
    const LOCK_UN: i32 = 8;

    pub const ERROR_FILE_NOT_FOUND: u32 = 2; // ENOENT
    pub const ERROR_PATH_NOT_FOUND: u32 = 2; // ENOENT
    pub const ERROR_ACCESS_DENIED: u32 = 13; // EACCES
    pub const ERROR_SHARING_VIOLATION: u32 = 11; // EAGAIN
    pub const ERROR_FILE_EXISTS: u32 = 17; // EEXIST
    pub const ERROR_ALREADY_EXISTS: u32 = 17; // EEXIST

    pub fn last_error() -> u32 {
        std::io::Error::last_os_error().raw_os_error().unwrap_or(1) as u32
    }

    pub fn pid() -> u32 {
        std::process::id()
    }

    pub fn terminate_self(code: u32) -> ! {
        unsafe { _exit((code & 0xff) as i32) }
    }

    pub fn io_err(op: &'static str, path: &Path, code: u32) -> WireError {
        WireError::Io {
            op,
            path: path.display().to_string(),
            code,
        }
    }

    fn map_io(op: &'static str, path: &Path, e: std::io::Error) -> WireError {
        io_err(op, path, e.raw_os_error().unwrap_or(1) as u32)
    }

    pub struct WinFile {
        f: File,
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    pub enum Open {
        ReadShared,
        ReadWriteShared,
        CreateNewExclusive,
        LockFile,
        Directory,
    }

    impl WinFile {
        pub fn open(path: &Path, mode: Open) -> Result<WinFile, WireError> {
            let f = match mode {
                Open::ReadShared => OpenOptions::new().read(true).open(path),
                Open::ReadWriteShared => OpenOptions::new().read(true).write(true).create(true).open(path),
                Open::CreateNewExclusive => OpenOptions::new().write(true).create_new(true).open(path),
                Open::LockFile => OpenOptions::new().read(true).write(true).create(true).open(path),
                Open::Directory => File::open(path),
            }
            .map_err(|e| map_io("open", path, e))?;
            Ok(WinFile { f })
        }

        pub fn len(&self, path: &Path) -> Result<u64, WireError> {
            self.f.metadata().map(|m| m.len()).map_err(|e| map_io("metadata", path, e))
        }

        pub fn seek(&self, off: u64, path: &Path) -> Result<(), WireError> {
            (&self.f).seek(SeekFrom::Start(off)).map(|_| ()).map_err(|e| map_io("seek", path, e))
        }

        pub fn write_all(&self, buf: &[u8], path: &Path) -> Result<(), WireError> {
            (&self.f).write_all(buf).map_err(|e| map_io("write_all", path, e))
        }

        pub fn write_at(&self, off: u64, buf: &[u8], path: &Path) -> Result<(), WireError> {
            self.seek(off, path)?;
            self.write_all(buf, path)
        }

        pub fn read_to_end(&self, path: &Path) -> Result<Vec<u8>, WireError> {
            self.seek(0, path)?;
            let mut v = Vec::new();
            (&self.f).read_to_end(&mut v).map_err(|e| map_io("read_to_end", path, e))?;
            Ok(v)
        }

        pub fn set_len(&self, len: u64, path: &Path) -> Result<(), WireError> {
            self.f.set_len(len).map_err(|e| map_io("set_len", path, e))
        }

        pub fn flush(&self, path: &Path) -> Result<(), WireError> {
            self.f.sync_all().map_err(|e| map_io("sync_all", path, e))
        }

        pub fn lock_exclusive(&self, path: &Path) -> Result<(), WireError> {
            if unsafe { flock(self.f.as_raw_fd(), LOCK_EX) } != 0 {
                return Err(io_err("flock(LOCK_EX)", path, last_error()));
            }
            Ok(())
        }

        pub fn unlock(&self) {
            unsafe {
                let _ = flock(self.f.as_raw_fd(), LOCK_UN);
            }
        }
    }

    /// Atomic no-replace move using POSIX hard_link + remove_file (never overwrites `to`).
    pub fn move_no_replace(from: &Path, to: &Path) -> Result<(), u32> {
        match std::fs::hard_link(from, to) {
            Ok(()) => {
                let _ = std::fs::remove_file(from);
                Ok(())
            }
            Err(e) => Err(e.raw_os_error().unwrap_or(1) as u32),
        }
    }

    pub fn delete_file(p: &Path) -> Result<(), WireError> {
        match std::fs::remove_file(p) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(map_io("remove_file", p, e)),
        }
    }

    pub fn flush_dir(dir: &Path) -> Result<(), WireError> {
        let f = WinFile::open(dir, Open::Directory)?;
        f.flush(dir)
    }
}

pub use imp::*;
