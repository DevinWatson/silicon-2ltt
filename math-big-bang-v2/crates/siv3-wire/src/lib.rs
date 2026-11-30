//! `siv3-wire`: sharded CAS, tamper-evident WAL + dual-slot superblock, crash recovery,
//! rollback, bounded AST cache, and the Ring-2 CRDT with `CONFLICT_TRIPWIRE`
//! (SLIR-v3 §8–§9, ATLAS-v3 §7).
//!
//! # Public API (stable)
//!
//! All APIs take the CAS root (`Path`); the WAL lives in `<root>/wal/`. Default root:
//! [`DEFAULT_CAS_ROOT`] (`E:\math-big-bang-v2\cas`). Windows only, std + kernel32 FFI, no floats.
//!
//! **CAS** ([`cas`])
//! * `cas::put(root, slab_bytes) -> Result<Cid>`: atomic write `<root>/<h0..2>/<h2..4>/<merkle>.slab`
//!   (tmp + `FlushFileBuffers` + `MoveFileExW(.., 0)` + parent-dir flush). Duplicate writes verify the
//!   existing file and drop the temp. Prefer `Wal::commit_slab` (holds `.wal.lock`).
//! * `cas::get(root, &cid) -> Result<Vec<u8>>` (re-hashes; `BitRot` / `MissingShard` errors),
//!   `cas::merkle_of_slab(bytes)`, `cas::shard_path`, `cas::exists`, `cas::list_slabs`.
//!
//! **WAL** ([`wal`])
//! * `Wal::open(root) -> Result<(Wal, RecoveryReport)>`: blocks on exclusive `.wal.lock`, runs the
//!   full §9.2 recovery (hard-fails on interior/committed-tail corruption, short log, CAS bit-rot,
//!   missing shard; truncates only an uncommitted torn tail; completes interrupted rollbacks; purges
//!   stale `*.tmp.*`). The lock is held until the `Wal` is dropped.
//! * `Wal::commit_slab(bytes) -> (Cid, seq)`, `Wal::append(op, payload) -> seq`,
//!   `Wal::append_epoch_revoke(u16)`, `Wal::append_atlas_epoch(u32, &digest)`,
//!   `Wal::effective() -> (Vec<EffRecord>, cur_epoch, max_revoked_epoch)`.
//! * `wal::rollback(root, epoch) -> Result<RollbackReport>`: `ROLLBACK_BEGIN` → `ROLLBACK_COMMIT`
//!   → orphan-slab cleanup; crash-recoverable (see module docs of [`wal`]).
//! * `wal::inspect_wal(root) -> Result<InspectReport>`: read-only, never locks; a torn/in-flight tail
//!   is reported as `tail_bytes`, not corruption.
//!
//! **Audit** ([`check`]): `check::cas_check(root) -> Result<CheckReport>`; `report.is_clean()`,
//! `report.issues` (`ZoneARot`, `WalBadMac`, `NonMonotonicSeq`, `DanglingRef`, `StrayTmp`, …),
//! `report.warnings`.
//!
//! **Cache** ([`lru`]): `AstCache` (64 MiB bound) and generic `LruCache<V>`.
//!
//! **CRDT** ([`crdt`]): `Replica` (`apply(&Op)`, `admit_local`, `merge`, `conflicts()`,
//! `is_halted()`, `state.project(&claim)`, `state.digest()`), `ClaimState`, `ProofWitness`,
//! `claim_cid`, `proof_cid`, `RefutationShape`/`refutation_target`/`refutation_lock_ok`,
//! `export_tripwire(cas_root, evidence_root, ts, &conflicts, &transcripts)`, `PromoteRecord`
//! (payload of `CRDT_PROMOTE`). Pending-dep quarantine is bounded at 4096 slabs.
//!
//! **Fault injection**: env `SIV3_WIRE_FAULT=<point>[@n]` terminates the process (TerminateProcess)
//! at named points, see [`fault`]; unset ⇒ no effect.

// Portable: Win32 (windows) + POSIX (unix) backends in sys.rs

pub mod cas;
pub mod check;
pub mod crdt;
pub mod fault;
pub mod lru;
pub mod sys;
pub mod wal;

pub use check::{CheckReport, Issue, cas_check};
pub use wal::{InspectReport, RecoveryReport, RollbackReport, Wal, inspect_wal, rollback};

pub type Cid = [u8; 32];

pub const DEFAULT_CAS_ROOT: &str = r"E:\math-big-bang-v2\cas";

#[derive(Debug)]
pub enum WireError {
    Io {
        op: &'static str,
        path: String,
        code: u32,
    },
    /// Hard integrity failure (WAL/superblock/semantics).
    Corrupt(String),
    /// A CAS file does not hash to its name.
    BitRot(String),
    MissingShard(String),
    BadSlab(&'static str),
    Rollback(String),
    /// Ring-2 promotion halted by an active `CONFLICT_TRIPWIRE`.
    Halted,
}

impl std::fmt::Display for WireError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            WireError::Io { op, path, code } => {
                write!(f, "{op} failed on {path}: win32 error {code}")
            }
            WireError::Corrupt(m) => write!(f, "corrupt: {m}"),
            WireError::BitRot(c) => write!(f, "CAS bit-rot: {c}"),
            WireError::MissingShard(c) => write!(f, "CAS shard missing: {c}"),
            WireError::BadSlab(m) => write!(f, "bad slab: {m}"),
            WireError::Rollback(m) => write!(f, "rollback: {m}"),
            WireError::Halted => write!(f, "CRDT promotion halted by CONFLICT_TRIPWIRE"),
        }
    }
}

impl std::error::Error for WireError {}

const HEX: &[u8; 16] = b"0123456789abcdef";

pub fn hex32(b: &Cid) -> String {
    let mut s = String::with_capacity(64);
    for x in b {
        s.push(HEX[(x >> 4) as usize] as char);
        s.push(HEX[(x & 15) as usize] as char);
    }
    s
}

pub fn unhex32(s: &str) -> Option<Cid> {
    let b = s.as_bytes();
    if b.len() != 64 {
        return None;
    }
    let v = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let mut o = [0u8; 32];
    for i in 0..32 {
        o[i] = (v(b[2 * i])? << 4) | v(b[2 * i + 1])?;
    }
    Some(o)
}
