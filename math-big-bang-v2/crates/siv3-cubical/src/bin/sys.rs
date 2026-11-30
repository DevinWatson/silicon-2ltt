#![allow(non_snake_case)]
#[cfg(windows)]
mod imp {
//! Minimal Win32 FFI: unbuffered single-pass reader and dynamic L3 CCX discovery.

use std::ffi::c_void;

type Handle = *mut c_void;

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct GroupAffinity(pub usize, pub u16, pub [u16; 3]);

#[link(name = "kernel32")]
unsafe extern "system" {
    fn CreateFileW(
        n: *const u16,
        a: u32,
        s: u32,
        sa: *mut c_void,
        d: u32,
        f: u32,
        t: Handle,
    ) -> Handle;
    fn GetFileSizeEx(h: Handle, sz: *mut i64) -> i32;
    fn ReadFile(h: Handle, b: *mut u8, n: u32, r: *mut u32, o: *mut usize) -> i32;
    fn CloseHandle(h: Handle) -> i32;
    fn VirtualAlloc(a: *mut c_void, sz: usize, t: u32, p: u32) -> *mut c_void;
    fn VirtualFree(a: *mut c_void, sz: usize, t: u32) -> i32;
    fn GetLogicalProcessorInformationEx(rel: u32, b: *mut u8, len: *mut u32) -> i32;
    fn GetCurrentProcessorNumberEx(p: *mut u32);
    fn GetCurrentThread() -> Handle;
    fn SetThreadGroupAffinity(t: Handle, a: *const GroupAffinity, prev: *mut GroupAffinity) -> i32;
}

const SECTOR: u64 = 4096;

/// Slab file opened with `FILE_FLAG_NO_BUFFERING`; every read is sector aligned.
pub struct Unbuffered(Handle, u64);

impl Unbuffered {
    pub fn open(path: &str) -> Result<Unbuffered, u16> {
        let w: Vec<u16> = path.encode_utf16().chain(Some(0)).collect();
        let z = std::ptr::null_mut();
        let h = unsafe { CreateFileW(w.as_ptr(), 0x8000_0000, 3, z, 3, 0x2800_0000, z) };
        if h as isize == -1 {
            return Err(102);
        }
        let mut len = 0i64;
        if unsafe { GetFileSizeEx(h, &mut len) } == 0 {
            unsafe { CloseHandle(h) };
            return Err(103);
        }
        Ok(Unbuffered(h, len as u64))
    }
}

// SAFETY: a file HANDLE may be used from any thread.
unsafe impl Send for Unbuffered {}

impl Drop for Unbuffered {
    fn drop(&mut self) {
        unsafe { CloseHandle(self.0) };
    }
}

impl siv3_cubical::SlabRead for Unbuffered {
    fn len(&self) -> u64 {
        self.1
    }
    fn read_exact_at(&self, off: u64, out: &mut [u8]) -> Result<(), ()> {
        if out.is_empty() {
            return Ok(());
        }
        let start = off & !(SECTOR - 1);
        let n = ((off + out.len() as u64).div_ceil(SECTOR) * SECTOR - start) as usize;
        // 4 KB-aligned private staging buffer (VirtualAlloc returns page-aligned memory).
        let buf = unsafe { VirtualAlloc(std::ptr::null_mut(), n, 0x3000, 4) } as *mut u8;
        if buf.is_null() {
            return Err(());
        }
        let mut ov = [0usize, 0, start as usize, 0];
        let mut got = 0u32;
        let ok = unsafe { ReadFile(self.0, buf, n as u32, &mut got, ov.as_mut_ptr()) };
        let good = ok != 0 && got as usize >= out.len() + (off - start) as usize;
        if good {
            out.copy_from_slice(unsafe {
                std::slice::from_raw_parts(buf.add((off - start) as usize), out.len())
            });
        }
        unsafe { VirtualFree(buf as *mut c_void, 0, 0x8000) };
        if good { Ok(()) } else { Err(()) }
    }
}

/// All L3 cache group masks reported by `GetLogicalProcessorInformationEx(RelationCache)`.
pub fn l3_masks() -> Vec<GroupAffinity> {
    let mut len = 0u32;
    unsafe { GetLogicalProcessorInformationEx(2, std::ptr::null_mut(), &mut len) };
    let mut buf = vec![0u8; len as usize];
    if len == 0 || unsafe { GetLogicalProcessorInformationEx(2, buf.as_mut_ptr(), &mut len) } == 0 {
        return Vec::new();
    }
    let rd32 = |o: usize| u32::from_le_bytes([buf[o], buf[o + 1], buf[o + 2], buf[o + 3]]) as usize;
    let (mut out, mut o) = (Vec::new(), 0usize);
    while o + 8 <= len as usize {
        let (rel, size) = (rd32(o), rd32(o + 4));
        if size == 0 {
            break;
        }
        if rel == 2 && buf[o + 8] == 3 && o + 56 <= len as usize {
            let gc = (buf[o + 38] as usize | (buf[o + 39] as usize) << 8).max(1);
            for b in (0..gc)
                .map(|g| o + 40 + 16 * g)
                .take_while(|&b| b + 16 <= len as usize)
            {
                let m = usize::from_le_bytes(buf[b..b + 8].try_into().unwrap_or([0; 8]));
                let grp = u16::from_le_bytes([buf[b + 8], buf[b + 9]]);
                out.push(GroupAffinity(m, grp, [0; 3]));
            }
        }
        o += size;
    }
    out
}

pub fn current_processor() -> (u16, u8) {
    let mut p = 0u32;
    unsafe { GetCurrentProcessorNumberEx(&mut p) };
    (p as u16, (p >> 16) as u8)
}

/// Pin the calling thread to `a`; true on success.
pub fn pin_thread(a: &GroupAffinity) -> bool {
    let mut prev = GroupAffinity::default();
    unsafe { SetThreadGroupAffinity(GetCurrentThread(), a, &mut prev) != 0 }
}

}

#[cfg(unix)]
mod imp {
    use std::fs::File;
    use std::os::unix::fs::FileExt;

    #[repr(C)]
    #[derive(Clone, Copy, Default)]
    pub struct GroupAffinity(pub usize, pub u16, pub [u16; 3]);

    pub struct Unbuffered(File, u64);

    impl Unbuffered {
        pub fn open(path: &str) -> Result<Unbuffered, u16> {
            let f = File::open(path).map_err(|_| 102u16)?;
            let len = f.metadata().map_err(|_| 103u16)?.len();
            Ok(Unbuffered(f, len))
        }
    }

    impl siv3_cubical::SlabRead for Unbuffered {
        fn len(&self) -> u64 {
            self.1
        }
        fn read_exact_at(&self, off: u64, out: &mut [u8]) -> Result<(), ()> {
            if out.is_empty() {
                return Ok(());
            }
            self.0.read_exact_at(out, off).map_err(|_| ())
        }
    }

    pub fn l3_masks() -> Vec<GroupAffinity> {
        let n = std::thread::available_parallelism().map(|v| v.get()).unwrap_or(1);
        let half = (n / 2).max(1);
        let m0 = (1usize << half.min(63)).wrapping_sub(1).max(1);
        let m1 = if n > half {
            ((1usize << (n - half).min(63)).wrapping_sub(1)) << half.min(63)
        } else {
            m0
        };
        if m1 != 0 && m1 != m0 {
            vec![GroupAffinity(m0, 0, [0; 3]), GroupAffinity(m1, 0, [0; 3])]
        } else {
            vec![GroupAffinity(m0, 0, [0; 3])]
        }
    }

    pub fn current_processor() -> (u16, u8) {
        (0, 0)
    }

    pub fn pin_thread(_a: &GroupAffinity) -> bool {
        true
    }
}

pub use imp::*;
