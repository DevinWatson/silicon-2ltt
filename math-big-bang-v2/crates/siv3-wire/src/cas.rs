//! Windows-safe sharded content-addressed store (SLIR-v3 §9.1).

use crate::sys::{self, Open, WinFile};
use crate::{WireError, fault, hex32};
use siv3_kernel::blake3;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

pub const MIN_ZONE_A_LEN: u32 = 4096;
pub const MAX_ZONE_A_LEN: u32 = 33_554_432;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Parses `zone_a_len` (header offset 24) and checks the §1/§2 size constraints only.
pub fn zone_a_len(bytes: &[u8]) -> Result<usize, WireError> {
    if bytes.len() < 64 {
        return Err(WireError::BadSlab("shorter than the 64-byte Zone-A header"));
    }
    let z = u32::from_le_bytes([bytes[24], bytes[25], bytes[26], bytes[27]]);
    if !(MIN_ZONE_A_LEN..=MAX_ZONE_A_LEN).contains(&z) || (z & 4095) != 0 {
        return Err(WireError::BadSlab(
            "zone_a_len out of range or not a multiple of 4096",
        ));
    }
    if (bytes.len() as u64) < z as u64 {
        return Err(WireError::BadSlab("file_len < zone_a_len"));
    }
    Ok(z as usize)
}

/// `content_merkle_root = BLAKE3_derive("SLIR3:SLAB", zone_a[0..zone_a_len])`.
pub fn merkle_of_slab(bytes: &[u8]) -> Result<[u8; 32], WireError> {
    let z = zone_a_len(bytes)?;
    Ok(blake3::derive("SLIR3:SLAB", &bytes[..z]))
}

/// `<root>/<h[0..2]>/<h[2..4]>/` for a merkle root.
pub fn shard_dir(root: &Path, cid: &[u8; 32]) -> PathBuf {
    let h = hex32(cid);
    root.join(&h[0..2]).join(&h[2..4])
}

/// `<root>/<h[0..2]>/<h[2..4]>/<merkle_64hex>.slab`.
pub fn shard_path(root: &Path, cid: &[u8; 32]) -> PathBuf {
    shard_dir(root, cid).join(format!("{}.slab", hex32(cid)))
}

pub fn exists(root: &Path, cid: &[u8; 32]) -> bool {
    shard_path(root, cid).is_file()
}

fn read_all_shared(p: &Path) -> Result<Vec<u8>, WireError> {
    let f = WinFile::open(p, Open::ReadShared)?;
    f.read_to_end(p)
}

/// Reads a slab and re-verifies its Zone-A merkle root (hard-fails on bit-rot / missing shard).
pub fn get(root: &Path, cid: &[u8; 32]) -> Result<Vec<u8>, WireError> {
    let p = shard_path(root, cid);
    let bytes = match read_all_shared(&p) {
        Ok(b) => b,
        Err(WireError::Io { code, .. })
            if code == sys::ERROR_FILE_NOT_FOUND || code == sys::ERROR_PATH_NOT_FOUND =>
        {
            return Err(WireError::MissingShard(hex32(cid)));
        }
        Err(e) => return Err(e),
    };
    match merkle_of_slab(&bytes) {
        Ok(m) if &m == cid => Ok(bytes),
        _ => Err(WireError::BitRot(hex32(cid))),
    }
}

/// Atomic, active-reader-safe write. Returns the slab's merkle root.
///
/// Callers that also own the WAL should go through [`crate::wal::Wal::commit_slab`], which holds
/// `.wal.lock` for the whole sequence (so recovery's stale-`*.tmp.*` purge never races a writer).
pub fn put(root: &Path, bytes: &[u8]) -> Result<[u8; 32], WireError> {
    let cid = merkle_of_slab(bytes)?;
    let dir = shard_dir(root, &cid);
    let dst = shard_path(root, &cid);
    let hexid = hex32(&cid);
    let created = !dir.is_dir();
    std::fs::create_dir_all(&dir).map_err(|e| WireError::Io {
        op: "create_dir_all",
        path: dir.display().to_string(),
        code: e.raw_os_error().unwrap_or(0) as u32,
    })?;
    let seq = TMP_SEQ.fetch_add(1, Ordering::SeqCst);
    let tmp = dir.join(format!("{hexid}.tmp.{}.{seq}", sys::pid()));
    {
        let f = WinFile::open(&tmp, Open::CreateNewExclusive)?;
        if fault::fires("cas.pre_flush_tmp") {
            let _ = f.write_all(&bytes[..bytes.len() / 2], &tmp);
            fault::die();
        }
        f.write_all(bytes, &tmp)?;
        f.flush(&tmp)?;
        fault::point("cas.post_flush_tmp");
    } // handle closed here: zero active handles before the rename
    match sys::move_no_replace(&tmp, &dst) {
        Ok(()) => {}
        Err(code)
            if code == sys::ERROR_ALREADY_EXISTS
                || code == sys::ERROR_FILE_EXISTS
                || code == sys::ERROR_ACCESS_DENIED =>
        {
            let existing = read_all_shared(&dst);
            let ok = matches!(&existing, Ok(b) if matches!(merkle_of_slab(b), Ok(m) if m == cid));
            let _ = sys::delete_file(&tmp);
            if !ok {
                return Err(WireError::BitRot(hexid));
            }
        }
        Err(code) => {
            let _ = sys::delete_file(&tmp);
            return Err(sys::io_err("MoveFileExW", &dst, code));
        }
    }
    fault::point("cas.post_rename");
    sys::flush_dir(&dir)?;
    if created {
        if let Some(p) = dir.parent() {
            sys::flush_dir(p)?;
            if let Some(pp) = p.parent() {
                sys::flush_dir(pp)?;
            }
        }
    }
    Ok(cid)
}

/// Lists every `*.slab` file under the shard tree as `(cid, path)`; unparseable names are skipped.
pub fn list_slabs(root: &Path) -> Vec<([u8; 32], PathBuf)> {
    let mut out = Vec::new();
    for_each_shard_file(root, &mut |p, name| {
        if let Some(stem) = name.strip_suffix(".slab") {
            if let Some(cid) = crate::unhex32(stem) {
                out.push((cid, p.to_path_buf()));
            }
        }
    });
    out.sort();
    out
}

/// Lists stray `*.tmp.*` files in the shard directories.
pub fn list_tmp(root: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for_each_shard_file(root, &mut |p, name| {
        if name.contains(".tmp.") {
            out.push(p.to_path_buf());
        }
    });
    out.sort();
    out
}

/// Deletes stray `*.tmp.*` files (caller MUST hold `.wal.lock`). Returns the count removed.
pub fn purge_tmp(root: &Path) -> Result<usize, WireError> {
    let mut n = 0;
    for p in list_tmp(root) {
        sys::delete_file(&p)?;
        n += 1;
    }
    Ok(n)
}

fn is_hex2(s: &str) -> bool {
    s.len() == 2
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn for_each_shard_file(root: &Path, f: &mut dyn FnMut(&Path, &str)) {
    let Ok(l1) = std::fs::read_dir(root) else {
        return;
    };
    for a in l1.flatten() {
        let an = a.file_name().to_string_lossy().to_string();
        if !is_hex2(&an) || !a.path().is_dir() {
            continue;
        }
        let Ok(l2) = std::fs::read_dir(a.path()) else {
            continue;
        };
        for b in l2.flatten() {
            let bn = b.file_name().to_string_lossy().to_string();
            if !is_hex2(&bn) || !b.path().is_dir() {
                continue;
            }
            let Ok(l3) = std::fs::read_dir(b.path()) else {
                continue;
            };
            for c in l3.flatten() {
                let cn = c.file_name().to_string_lossy().to_string();
                if c.path().is_file() {
                    f(&c.path(), &cn);
                }
            }
        }
    }
}
