//! Tamper-evident WAL, dual-slot superblock, crash recovery and rollback (SLIR-v3 §9.2,
//! ATLAS-v3 §7).
//!
//! Layout under `<cas_root>/wal/`: `wal.log` (hash-chained records), `wal.sb` (8192 B, two
//! 4096 B slots) and `.wal.lock` (exclusive `LockFileEx` for writers/recovery; readers never lock).
//!
//! Payload conventions (all LE):
//! * `COMMIT_SLAB(1)`: `merkle[32]`
//! * `CRDT_PROMOTE(2)`: `slab_cid[32] || opaque…` (see [`crate::crdt::PromoteRecord`])
//! * `EPOCH_REVOKE(3)`: `tcb_epoch:u16`
//! * `ATLAS_EPOCH(4)`: `epoch:u32 || state_digest[32]`
//! * `ROLLBACK_BEGIN(5)`: `target_epoch:u32 || target_seq:u64`
//! * `ROLLBACK_COMMIT(6)`: `target_epoch:u32 || state_digest[32]`
//!
//! Rollback is a logical rewind that keeps the hash chain append-only: a `ROLLBACK_BEGIN` masks
//! every `COMMIT_SLAB`/`CRDT_PROMOTE`/`ATLAS_EPOCH` record with `target_seq < seq < begin_seq`
//! (`EPOCH_REVOKE` is never masked: revocations are monotone). `ROLLBACK_COMMIT` confirms it;
//! CAS slabs referenced only by masked records are then deleted. Recovery completes any
//! `BEGIN` that lacks a `COMMIT` and always re-runs the (idempotent) orphan cleanup.

use crate::sys::{self, Open, WinFile};
use crate::{Cid, WireError, cas, fault, hex32};
use siv3_kernel::blake3;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub const REC_MAGIC: u32 = 0x5741_4C33;
pub const SB_MAGIC: u32 = 0x5753_4233;
pub const OP_COMMIT_SLAB: u16 = 1;
pub const OP_CRDT_PROMOTE: u16 = 2;
pub const OP_EPOCH_REVOKE: u16 = 3;
pub const OP_ATLAS_EPOCH: u16 = 4;
pub const OP_ROLLBACK_BEGIN: u16 = 5;
pub const OP_ROLLBACK_COMMIT: u16 = 6;
pub const HDR_LEN: usize = 36;
pub const MAC_LEN: usize = 16;
pub const MAX_PAYLOAD: u32 = 1 << 24;
pub const SB_LEN: usize = 8192;
pub const SLOT_LEN: usize = 4096;

pub fn wal_dir(root: &Path) -> PathBuf {
    root.join("wal")
}

pub fn mac16(parts: &[&[u8]]) -> [u8; 16] {
    let mut h = blake3::Hasher::new_derive("SLIR3:MAC");
    for p in parts {
        h.update(p);
    }
    let d = h.finalize();
    let mut o = [0u8; 16];
    o.copy_from_slice(&d[..16]);
    o
}

fn rd16(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}
fn rd32(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}
fn rd64(b: &[u8], o: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[o..o + 8]);
    u64::from_le_bytes(a)
}

fn header(seq: u64, op: u16, len: u32, prev: &[u8; 16]) -> [u8; HDR_LEN] {
    let mut h = [0u8; HDR_LEN];
    h[0..4].copy_from_slice(&REC_MAGIC.to_le_bytes());
    h[4..12].copy_from_slice(&seq.to_le_bytes());
    h[12..14].copy_from_slice(&op.to_le_bytes());
    h[14..16].copy_from_slice(&0u16.to_le_bytes());
    h[16..20].copy_from_slice(&len.to_le_bytes());
    h[20..36].copy_from_slice(prev);
    h
}

/// Full record frame bytes (exposed for tests/tools).
pub fn encode_record(seq: u64, op: u16, prev: &[u8; 16], payload: &[u8]) -> Vec<u8> {
    let h = header(seq, op, payload.len() as u32, prev);
    let mac = mac16(&[&h, payload]);
    let mut v = Vec::with_capacity(HDR_LEN + payload.len() + MAC_LEN);
    v.extend_from_slice(&h);
    v.extend_from_slice(payload);
    v.extend_from_slice(&mac);
    v
}

/// Superblock slot (4096 bytes).
pub fn encode_slot(gen_: u64, seq: u64, off: u64, last_mac: &[u8; 16]) -> Vec<u8> {
    let mut s = vec![0u8; SLOT_LEN];
    s[0..4].copy_from_slice(&SB_MAGIC.to_le_bytes());
    s[4..12].copy_from_slice(&gen_.to_le_bytes());
    s[12..20].copy_from_slice(&seq.to_le_bytes());
    s[20..28].copy_from_slice(&off.to_le_bytes());
    s[28..44].copy_from_slice(last_mac);
    let m = mac16(&[&s[0..44]]);
    s[44..60].copy_from_slice(&m);
    s
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sb {
    pub slot: usize,
    pub slot_gen: u64,
    pub committed_seq: u64,
    pub committed_off: u64,
    pub last_record_mac: [u8; 16],
}

fn parse_slot(b: &[u8], slot: usize) -> Option<Sb> {
    if b.len() < SLOT_LEN || rd32(b, 0) != SB_MAGIC {
        return None;
    }
    if mac16(&[&b[0..44]]) != b[44..60] || b[60..SLOT_LEN].iter().any(|x| *x != 0) {
        return None;
    }
    let mut m = [0u8; 16];
    m.copy_from_slice(&b[28..44]);
    Some(Sb {
        slot,
        slot_gen: rd64(b, 4),
        committed_seq: rd64(b, 12),
        committed_off: rd64(b, 20),
        last_record_mac: m,
    })
}

/// Parses both slots of a `wal.sb` image.
pub fn parse_sb(b: &[u8]) -> [Option<Sb>; 2] {
    let s0 = if b.len() >= SLOT_LEN {
        parse_slot(&b[..SLOT_LEN], 0)
    } else {
        None
    };
    let s1 = if b.len() >= SB_LEN {
        parse_slot(&b[SLOT_LEN..SB_LEN], 1)
    } else {
        None
    };
    [s0, s1]
}

fn pick_active(slots: &[Option<Sb>; 2]) -> Option<Sb> {
    match (slots[0], slots[1]) {
        (Some(a), Some(b)) => Some(if b.slot_gen > a.slot_gen { b } else { a }),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    }
}

// ------------------------------------------------------------------------------------------
// Scanning
// ------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BadKind {
    Partial,
    Magic,
    Header,
    BadMac,
    /// Self-consistent (MAC-valid) frame with the wrong `seq`: never a torn tail.
    NonMonotonicSeq {
        got: u64,
        expected: u64,
    },
    /// Self-consistent frame whose `prev_mac` does not chain.
    BrokenChain,
}

impl BadKind {
    fn is_hard(&self) -> bool {
        matches!(self, BadKind::NonMonotonicSeq { .. } | BadKind::BrokenChain)
    }
}

#[derive(Clone, Debug)]
pub struct RecMeta {
    pub seq: u64,
    pub op: u16,
    pub off: u64,
    pub total: u64,
    pub pstart: usize,
    pub plen: usize,
    pub mac: [u8; 16],
}

impl RecMeta {
    pub fn payload<'a>(&self, buf: &'a [u8]) -> &'a [u8] {
        &buf[self.pstart..self.pstart + self.plen]
    }
}

#[derive(Debug)]
pub struct Scan {
    pub records: Vec<RecMeta>,
    pub valid_end: u64,
    pub last_seq: u64,
    pub last_mac: [u8; 16],
    pub bad: Option<(u64, BadKind)>,
}

fn op_ok(op: u16) -> bool {
    (1..=6).contains(&op)
}

/// Replays the hash chain from offset 0, stopping at the first frame that does not verify.
pub fn scan(buf: &[u8]) -> Scan {
    let mut s = Scan {
        records: vec![],
        valid_end: 0,
        last_seq: 0,
        last_mac: [0; 16],
        bad: None,
    };
    loop {
        let off = s.valid_end as usize;
        if off == buf.len() {
            return s;
        }
        let rem = buf.len() - off;
        let bad = |s: &mut Scan, k: BadKind| s.bad = Some((off as u64, k));
        if rem >= 4 && rd32(buf, off) != REC_MAGIC {
            bad(&mut s, BadKind::Magic);
            return s;
        }
        if rem < HDR_LEN {
            bad(&mut s, BadKind::Partial);
            return s;
        }
        let seq = rd64(buf, off + 4);
        let op = rd16(buf, off + 12);
        let pad = rd16(buf, off + 14);
        let len = rd32(buf, off + 16);
        if pad != 0 || !op_ok(op) || len > MAX_PAYLOAD {
            bad(&mut s, BadKind::Header);
            return s;
        }
        let total = HDR_LEN + len as usize + MAC_LEN;
        if rem < total {
            bad(&mut s, BadKind::Partial);
            return s;
        }
        let mac = mac16(&[&buf[off..off + HDR_LEN + len as usize]]);
        if mac != buf[off + total - MAC_LEN..off + total] {
            bad(&mut s, BadKind::BadMac);
            return s;
        }
        if seq != s.last_seq + 1 {
            let expected = s.last_seq + 1;
            bad(&mut s, BadKind::NonMonotonicSeq { got: seq, expected });
            return s;
        }
        if buf[off + 20..off + 36] != s.last_mac {
            bad(&mut s, BadKind::BrokenChain);
            return s;
        }
        s.records.push(RecMeta {
            seq,
            op,
            off: off as u64,
            total: total as u64,
            pstart: off + HDR_LEN,
            plen: len as usize,
            mac,
        });
        s.last_seq = seq;
        s.last_mac = mac;
        s.valid_end += total as u64;
    }
}

/// Looks past a bad frame for any self-valid record frame (⇒ the "tail" is not a torn tail).
fn later_valid_frame(buf: &[u8], from: u64) -> Option<u64> {
    let m = REC_MAGIC.to_le_bytes();
    let mut p = from as usize + 1;
    while p + HDR_LEN + MAC_LEN <= buf.len() {
        if buf[p..p + 4] == m {
            let op = rd16(buf, p + 12);
            let pad = rd16(buf, p + 14);
            let len = rd32(buf, p + 16);
            if pad == 0 && op_ok(op) && len <= MAX_PAYLOAD {
                let total = HDR_LEN + len as usize + MAC_LEN;
                if p + total <= buf.len()
                    && mac16(&[&buf[p..p + total - MAC_LEN]]) == buf[p + total - MAC_LEN..p + total]
                {
                    return Some(p as u64);
                }
            }
        }
        p += 1;
    }
    None
}

// ------------------------------------------------------------------------------------------
// Semantics (effective view / rollback masking)
// ------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct PendingRollback {
    pub epoch: u32,
    pub begin_seq: u64,
    pub target_seq: u64,
}

#[derive(Debug)]
pub struct Eff {
    /// `masked[i]` ⇔ record `i` (seq `i+1`) is rolled back.
    pub masked: Vec<bool>,
    pub pending: Vec<PendingRollback>,
    /// Epoch of the last effective `ATLAS_EPOCH` record (0 if none).
    pub cur_epoch: u32,
    /// Max `EPOCH_REVOKE` epoch ever logged (never masked).
    pub max_revoked_epoch: u16,
}

fn corrupt<T>(m: impl Into<String>) -> Result<T, WireError> {
    Err(WireError::Corrupt(m.into()))
}

pub fn analyze(buf: &[u8], recs: &[RecMeta]) -> Result<Eff, WireError> {
    let mut masked = vec![false; recs.len()];
    let mut open: Vec<PendingRollback> = Vec::new();
    let mut max_rev = 0u16;
    for (i, r) in recs.iter().enumerate() {
        let p = r.payload(buf);
        let bad_len =
            |what: &str| WireError::Corrupt(format!("seq {}: bad {what} payload length", r.seq));
        match r.op {
            OP_COMMIT_SLAB => {
                if p.len() != 32 {
                    return Err(bad_len("COMMIT_SLAB"));
                }
            }
            OP_CRDT_PROMOTE => {
                if p.len() < 32 {
                    return Err(bad_len("CRDT_PROMOTE"));
                }
            }
            OP_EPOCH_REVOKE => {
                if p.len() != 2 {
                    return Err(bad_len("EPOCH_REVOKE"));
                }
                max_rev = max_rev.max(rd16(p, 0));
            }
            OP_ATLAS_EPOCH => {
                if p.len() < 4 {
                    return Err(bad_len("ATLAS_EPOCH"));
                }
            }
            OP_ROLLBACK_BEGIN => {
                if p.len() != 12 {
                    return Err(bad_len("ROLLBACK_BEGIN"));
                }
                let epoch = rd32(p, 0);
                let target = rd64(p, 4);
                if target >= r.seq {
                    return corrupt(format!(
                        "seq {}: rollback target {target} not in the past",
                        r.seq
                    ));
                }
                if target > 0 {
                    let t = &recs[(target - 1) as usize];
                    if t.op != OP_ATLAS_EPOCH
                        || masked[(target - 1) as usize]
                        || rd32(t.payload(buf), 0) != epoch
                    {
                        return corrupt(format!(
                            "seq {}: rollback target {target} is not an effective ATLAS_EPOCH({epoch})",
                            r.seq
                        ));
                    }
                }
                for j in target as usize..i {
                    if matches!(
                        recs[j].op,
                        OP_COMMIT_SLAB | OP_CRDT_PROMOTE | OP_ATLAS_EPOCH
                    ) {
                        masked[j] = true;
                    }
                }
                open.push(PendingRollback {
                    epoch,
                    begin_seq: r.seq,
                    target_seq: target,
                });
            }
            OP_ROLLBACK_COMMIT => {
                if p.len() != 36 {
                    return Err(bad_len("ROLLBACK_COMMIT"));
                }
                let epoch = rd32(p, 0);
                match open.iter().rposition(|o| o.epoch == epoch) {
                    Some(k) => {
                        open.remove(k);
                    }
                    None => {
                        return corrupt(format!("seq {}: ROLLBACK_COMMIT without BEGIN", r.seq));
                    }
                }
            }
            _ => return corrupt("unknown op"),
        }
    }
    let mut cur = 0u32;
    for (i, r) in recs.iter().enumerate() {
        if r.op == OP_ATLAS_EPOCH && !masked[i] {
            cur = rd32(r.payload(buf), 0);
        }
    }
    Ok(Eff {
        masked,
        pending: open,
        cur_epoch: cur,
        max_revoked_epoch: max_rev,
    })
}

fn cid_of(p: &[u8]) -> Cid {
    let mut c = [0u8; 32];
    c.copy_from_slice(&p[..32]);
    c
}

/// `(effective refs: cid → first seq, masked-only refs)`.
pub fn slab_refs(buf: &[u8], recs: &[RecMeta], eff: &Eff) -> (BTreeMap<Cid, u64>, BTreeSet<Cid>) {
    let mut live = BTreeMap::new();
    let mut dead = BTreeSet::new();
    for (i, r) in recs.iter().enumerate() {
        if r.op == OP_COMMIT_SLAB || r.op == OP_CRDT_PROMOTE {
            let c = cid_of(r.payload(buf));
            if eff.masked[i] {
                dead.insert(c);
            } else {
                live.entry(c).or_insert(r.seq);
            }
        }
    }
    let dead = dead.into_iter().filter(|c| !live.contains_key(c)).collect();
    (live, dead)
}

// ------------------------------------------------------------------------------------------
// Writer
// ------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Default)]
pub struct RecoveryReport {
    pub initialized: bool,
    pub records: u64,
    pub last_seq: u64,
    pub rolled_forward_records: u64,
    pub truncated_bytes: u64,
    pub tmp_purged: usize,
    pub rollbacks_completed: u32,
    pub slabs_verified: u64,
    pub orphans_removed: usize,
}

struct State {
    next_seq: u64,
    off: u64,
    last_mac: [u8; 16],
    sb_gen: u64,
    active_slot: usize,
}

pub struct Wal {
    root: PathBuf,
    log_path: PathBuf,
    sb_path: PathBuf,
    lock_path: PathBuf,
    lock: WinFile,
    log: WinFile,
    sbf: WinFile,
    st: State,
}

impl Drop for Wal {
    fn drop(&mut self) {
        self.lock.unlock();
    }
}

#[derive(Clone, Debug)]
pub struct RollbackReport {
    pub target_epoch: u32,
    pub target_seq: u64,
    pub noop: bool,
    pub masked_records: u64,
    pub removed_slabs: usize,
}

/// One effective (non-rolled-back) record.
#[derive(Clone, Debug)]
pub struct EffRecord {
    pub seq: u64,
    pub op: u16,
    pub payload: Vec<u8>,
}

fn mk_dirs(p: &Path) -> Result<(), WireError> {
    std::fs::create_dir_all(p).map_err(|e| WireError::Io {
        op: "create_dir_all",
        path: p.display().to_string(),
        code: e.raw_os_error().unwrap_or(0) as u32,
    })
}

impl Wal {
    /// Takes the exclusive `.wal.lock` (blocking), runs full crash recovery, and returns the
    /// writer. The lock is held until the `Wal` is dropped.
    pub fn open(root: &Path) -> Result<(Wal, RecoveryReport), WireError> {
        Wal::open_with(root, true)
    }

    /// As [`Wal::open`]; `verify_cas = false` skips re-hashing referenced shards.
    pub fn open_with(root: &Path, verify_cas: bool) -> Result<(Wal, RecoveryReport), WireError> {
        let dir = wal_dir(root);
        mk_dirs(&dir)?;
        let lock_path = dir.join(".wal.lock");
        let lock = WinFile::open(&lock_path, Open::LockFile)?;
        lock.lock_exclusive(&lock_path)?;
        let log_path = dir.join("wal.log");
        let sb_path = dir.join("wal.sb");
        let log = WinFile::open(&log_path, Open::ReadWriteShared)?;
        let sbf = WinFile::open(&sb_path, Open::ReadWriteShared)?;
        let mut w = Wal {
            root: root.to_path_buf(),
            log_path,
            sb_path,
            lock_path,
            lock,
            log,
            sbf,
            st: State {
                next_seq: 1,
                off: 0,
                last_mac: [0; 16],
                sb_gen: 0,
                active_slot: 0,
            },
        };
        let mut rep = RecoveryReport::default();
        w.recover(&mut rep, verify_cas)?;
        Ok((w, rep))
    }

    fn write_slot(
        &mut self,
        slot: usize,
        gen_: u64,
        seq: u64,
        off: u64,
        mac: &[u8; 16],
        torn_fault: bool,
    ) -> Result<(), WireError> {
        let s = encode_slot(gen_, seq, off, mac);
        let pos = (slot * SLOT_LEN) as u64;
        if torn_fault && fault::fires("sb.mid") {
            let _ = self.sbf.write_at(pos, &s[..20], &self.sb_path);
            fault::die();
        }
        self.sbf.write_at(pos, &s, &self.sb_path)?;
        self.sbf.flush(&self.sb_path)
    }

    fn publish_sb(&mut self) -> Result<(), WireError> {
        let slot = 1 - self.st.active_slot;
        let gen_ = self.st.sb_gen + 1;
        let (seq, off, mac) = (self.st.next_seq - 1, self.st.off, self.st.last_mac);
        self.write_slot(slot, gen_, seq, off, &mac, true)?;
        self.st.active_slot = slot;
        self.st.sb_gen = gen_;
        Ok(())
    }

    fn recover(&mut self, rep: &mut RecoveryReport, verify_cas: bool) -> Result<(), WireError> {
        let buf = self.log.read_to_end(&self.log_path)?;
        let sbb = self.sbf.read_to_end(&self.sb_path)?;
        let slots = parse_sb(&sbb);
        let sb = match pick_active(&slots) {
            Some(s) => s,
            None => {
                if !buf.is_empty() {
                    return corrupt("both superblock slots invalid and WAL is non-empty");
                }
                // Fresh (or crashed-during-init) WAL: initialise both slots.
                self.write_slot(1, 0, 0, 0, &[0; 16], false)?;
                self.write_slot(0, 1, 0, 0, &[0; 16], false)?;
                rep.initialized = true;
                Sb {
                    slot: 0,
                    slot_gen: 1,
                    committed_seq: 0,
                    committed_off: 0,
                    last_record_mac: [0; 16],
                }
            }
        };
        let sc = scan(&buf);
        if let Some((boff, kind)) = &sc.bad {
            if kind.is_hard() {
                return corrupt(format!("WAL chain violation at offset {boff}: {kind:?}"));
            }
            if *boff < sb.committed_off {
                return corrupt(format!(
                    "WAL corruption at offset {boff} < committed_off {}: {kind:?}",
                    sb.committed_off
                ));
            }
            if let Some(l) = later_valid_frame(&buf, *boff) {
                return corrupt(format!(
                    "interior WAL corruption: bad frame at {boff} ({kind:?}) but valid record at {l}"
                ));
            }
        }
        if sc.valid_end < sb.committed_off {
            return corrupt(format!(
                "valid WAL ends at {} before committed_off {}",
                sc.valid_end, sb.committed_off
            ));
        }
        let (bseq, bmac) = if sb.committed_off == 0 {
            (0, [0u8; 16])
        } else {
            match sc
                .records
                .iter()
                .find(|r| r.off + r.total == sb.committed_off)
            {
                Some(r) => (r.seq, r.mac),
                None => return corrupt("committed_off is not a record boundary"),
            }
        };
        if bseq != sb.committed_seq || bmac != sb.last_record_mac {
            return corrupt("superblock committed_seq / last_record_mac disagree with the WAL");
        }
        // Torn tail: truncate only bytes at offset >= committed_off (guaranteed by the above).
        if (buf.len() as u64) > sc.valid_end {
            rep.truncated_bytes = buf.len() as u64 - sc.valid_end;
            self.log.set_len(sc.valid_end, &self.log_path)?;
            self.log.flush(&self.log_path)?;
        }
        self.st = State {
            next_seq: sc.last_seq + 1,
            off: sc.valid_end,
            last_mac: sc.last_mac,
            sb_gen: sb.slot_gen,
            active_slot: sb.slot,
        };
        if sc.valid_end > sb.committed_off {
            rep.rolled_forward_records = sc.last_seq - sb.committed_seq;
            self.publish_sb()?;
        }
        // Complete interrupted rollbacks, then clean orphans (idempotent).
        loop {
            let ld = self.load()?;
            let Some(p) = ld.eff.pending.first().cloned() else {
                break;
            };
            self.finish_rollback(&ld, &p)?;
            rep.rollbacks_completed += 1;
        }
        let ld = self.load()?;
        rep.records = ld.scan.records.len() as u64;
        rep.last_seq = ld.scan.last_seq;
        rep.orphans_removed = self.cleanup_orphans(&ld)?;
        if verify_cas {
            let (live, _) = slab_refs(&ld.buf, &ld.scan.records, &ld.eff);
            for (cid, seq) in &live {
                match cas::get(&self.root, cid) {
                    Ok(_) => rep.slabs_verified += 1,
                    Err(e) => {
                        return corrupt(format!(
                            "CAS shard {} (referenced by seq {seq}): {e}",
                            hex32(cid)
                        ));
                    }
                }
            }
        }
        rep.tmp_purged = cas::purge_tmp(&self.root)?;
        Ok(())
    }

    pub(crate) fn load(&self) -> Result<Loaded, WireError> {
        let buf = self.log.read_to_end(&self.log_path)?;
        let sc = scan(&buf);
        if let Some((o, k)) = &sc.bad {
            return corrupt(format!("WAL became invalid at offset {o}: {k:?}"));
        }
        let eff = analyze(&buf, &sc.records)?;
        Ok(Loaded { buf, scan: sc, eff })
    }

    fn cleanup_orphans(&self, ld: &Loaded) -> Result<usize, WireError> {
        let (_, dead) = slab_refs(&ld.buf, &ld.scan.records, &ld.eff);
        let mut n = 0;
        for c in dead {
            let p = cas::shard_path(&self.root, &c);
            if p.is_file() {
                sys::delete_file(&p)?;
                n += 1;
                fault::point("rollback.mid_cleanup");
            }
        }
        Ok(n)
    }

    fn finish_rollback(&mut self, ld: &Loaded, p: &PendingRollback) -> Result<(), WireError> {
        fault::point("rollback.pre_commit");
        let tmac = if p.target_seq == 0 {
            [0u8; 16]
        } else {
            ld.scan.records[(p.target_seq - 1) as usize].mac
        };
        let d = blake3::derive(
            "SLIR3:MAC",
            &[
                &p.epoch.to_le_bytes()[..],
                &p.target_seq.to_le_bytes(),
                &tmac,
            ]
            .concat(),
        );
        let mut payload = Vec::with_capacity(36);
        payload.extend_from_slice(&p.epoch.to_le_bytes());
        payload.extend_from_slice(&d);
        self.append(OP_ROLLBACK_COMMIT, &payload)?;
        fault::point("rollback.post_commit");
        let ld2 = self.load()?;
        self.cleanup_orphans(&ld2)?;
        Ok(())
    }

    /// Appends one record: write frame, `FlushFileBuffers`, then publish the superblock.
    pub fn append(&mut self, op: u16, payload: &[u8]) -> Result<u64, WireError> {
        if !op_ok(op) || payload.len() as u64 > MAX_PAYLOAD as u64 {
            return Err(WireError::Corrupt(
                "append: bad op or payload too large".into(),
            ));
        }
        let seq = self.st.next_seq;
        let hdr = header(seq, op, payload.len() as u32, &self.st.last_mac);
        let mac = mac16(&[&hdr, payload]);
        self.log.seek(self.st.off, &self.log_path)?;
        let lp = &self.log_path;
        if fault::fires("wal.mid_header") {
            let _ = self.log.write_all(&hdr[..18], lp);
            fault::die();
        }
        self.log.write_all(&hdr, lp)?;
        if fault::fires("wal.mid_payload") {
            let _ = self.log.write_all(&payload[..payload.len() / 2], lp);
            fault::die();
        }
        self.log.write_all(payload, lp)?;
        if fault::fires("wal.mid_mac") {
            let _ = self.log.write_all(&mac[..8], lp);
            fault::die();
        }
        self.log.write_all(&mac, lp)?;
        self.log.flush(lp)?;
        self.st.off += (HDR_LEN + payload.len() + MAC_LEN) as u64;
        self.st.next_seq = seq + 1;
        self.st.last_mac = mac;
        fault::point("wal.post_flush_pre_sb");
        self.publish_sb()?;
        fault::point("wal.post_sb");
        Ok(seq)
    }

    /// CAS write + `COMMIT_SLAB` record, all under the exclusive WAL lock.
    pub fn commit_slab(&mut self, bytes: &[u8]) -> Result<(Cid, u64), WireError> {
        let cid = cas::put(&self.root, bytes)?;
        fault::point("wal.post_cas_pre_wal");
        let seq = self.append(OP_COMMIT_SLAB, &cid)?;
        Ok((cid, seq))
    }

    pub fn append_epoch_revoke(&mut self, tcb_epoch: u16) -> Result<u64, WireError> {
        self.append(OP_EPOCH_REVOKE, &tcb_epoch.to_le_bytes())
    }

    pub fn append_atlas_epoch(
        &mut self,
        epoch: u32,
        state_digest: &[u8; 32],
    ) -> Result<u64, WireError> {
        let mut p = epoch.to_le_bytes().to_vec();
        p.extend_from_slice(state_digest);
        self.append(OP_ATLAS_EPOCH, &p)
    }

    /// Effective (non-rolled-back) records plus bookkeeping.
    pub fn effective(&self) -> Result<(Vec<EffRecord>, u32, u16), WireError> {
        let ld = self.load()?;
        Ok(view(&ld.buf, &ld.scan.records, &ld.eff))
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn lock_path(&self) -> &Path {
        &self.lock_path
    }

    pub fn last_seq(&self) -> u64 {
        self.st.next_seq - 1
    }
}

pub(crate) struct Loaded {
    pub buf: Vec<u8>,
    pub scan: Scan,
    pub eff: Eff,
}

fn view(buf: &[u8], recs: &[RecMeta], eff: &Eff) -> (Vec<EffRecord>, u32, u16) {
    let v = recs
        .iter()
        .enumerate()
        .filter(|(i, r)| !eff.masked[*i] && r.op != OP_ROLLBACK_BEGIN && r.op != OP_ROLLBACK_COMMIT)
        .map(|(_, r)| EffRecord {
            seq: r.seq,
            op: r.op,
            payload: r.payload(buf).to_vec(),
        })
        .collect();
    (v, eff.cur_epoch, eff.max_revoked_epoch)
}

/// `rollback(cas, epoch)`: rewinds the effective WAL/CAS state to the end of `epoch` (the
/// `ATLAS_EPOCH(epoch)` record; epoch 0 = genesis). Crash-recoverable at every step: recovery
/// completes an unmatched `ROLLBACK_BEGIN` and re-runs orphan cleanup.
pub fn rollback(root: &Path, epoch: u32) -> Result<RollbackReport, WireError> {
    let (mut w, _) = Wal::open(root)?;
    let ld = w.load()?;
    let recs = &ld.scan.records;
    let target = if epoch == 0 {
        0
    } else {
        match recs.iter().enumerate().rev().find(|(i, r)| {
            r.op == OP_ATLAS_EPOCH && !ld.eff.masked[*i] && rd32(r.payload(&ld.buf), 0) == epoch
        }) {
            Some((_, r)) => r.seq,
            None => {
                return Err(WireError::Rollback(format!(
                    "no effective ATLAS_EPOCH record for epoch {epoch}"
                )));
            }
        }
    };
    let to_mask = recs
        .iter()
        .enumerate()
        .filter(|(i, r)| {
            r.seq > target
                && !ld.eff.masked[*i]
                && matches!(r.op, OP_COMMIT_SLAB | OP_CRDT_PROMOTE | OP_ATLAS_EPOCH)
        })
        .count() as u64;
    let (live0, _) = slab_refs(&ld.buf, recs, &ld.eff);
    if to_mask == 0 {
        return Ok(RollbackReport {
            target_epoch: epoch,
            target_seq: target,
            noop: true,
            masked_records: 0,
            removed_slabs: 0,
        });
    }
    let mut p = epoch.to_le_bytes().to_vec();
    p.extend_from_slice(&target.to_le_bytes());
    w.append(OP_ROLLBACK_BEGIN, &p)?;
    fault::point("rollback.post_begin");
    let ld2 = w.load()?;
    let pend = ld2
        .eff
        .pending
        .last()
        .cloned()
        .ok_or_else(|| WireError::Corrupt("BEGIN vanished".into()))?;
    let (live1, _) = slab_refs(&ld2.buf, &ld2.scan.records, &ld2.eff);
    w.finish_rollback(&ld2, &pend)?;
    let removed = live0.keys().filter(|c| !live1.contains_key(*c)).count();
    Ok(RollbackReport {
        target_epoch: epoch,
        target_seq: target,
        noop: false,
        masked_records: to_mask,
        removed_slabs: removed,
    })
}

// ------------------------------------------------------------------------------------------
// Read-only view
// ------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct RecordInfo {
    pub seq: u64,
    pub op: u16,
    pub off: u64,
    pub len: u32,
    pub mac: [u8; 16],
    pub masked: bool,
}

#[derive(Clone, Debug)]
pub struct InspectReport {
    pub sb_slots: [Option<Sb>; 2],
    pub sb_active: Option<Sb>,
    pub records: Vec<RecordInfo>,
    pub valid_end: u64,
    pub file_len: u64,
    /// Bytes after the last valid record that lie at/after `committed_off` (torn or in-flight).
    pub tail_bytes: u64,
    /// Set when the log is corrupt (not merely torn / mid-append).
    pub corrupt: Option<String>,
    pub semantic_error: Option<String>,
    pub cur_epoch: u32,
    pub max_revoked_epoch: u16,
    pub pending_rollbacks: Vec<PendingRollback>,
}

pub(crate) struct RawState {
    pub slots: [Option<Sb>; 2],
    pub sb_present: bool,
    pub buf: Vec<u8>,
    pub scan: Scan,
    pub corrupt: Option<String>,
}

fn read_opt(p: &Path) -> Result<Vec<u8>, WireError> {
    match WinFile::open(p, Open::ReadShared) {
        Ok(f) => f.read_to_end(p),
        Err(WireError::Io { code, .. })
            if code == sys::ERROR_FILE_NOT_FOUND || code == sys::ERROR_PATH_NOT_FOUND =>
        {
            Ok(Vec::new())
        }
        Err(e) => Err(e),
    }
}

/// Lock-free snapshot: superblock first, then the log (so the log is never older than the sb).
pub(crate) fn read_raw(root: &Path) -> Result<RawState, WireError> {
    let dir = wal_dir(root);
    let sbb = read_opt(&dir.join("wal.sb"))?;
    let buf = read_opt(&dir.join("wal.log"))?;
    let slots = parse_sb(&sbb);
    let sc = scan(&buf);
    let active = pick_active(&slots);
    let mut corrupt = None;
    match (&active, &sc.bad) {
        (None, _) if !buf.is_empty() => {
            corrupt = Some("both superblock slots invalid and WAL non-empty".to_string());
        }
        (_, Some((o, k))) if k.is_hard() => {
            corrupt = Some(format!("WAL chain violation at offset {o}: {k:?}"));
        }
        (Some(sb), Some((o, k))) if *o < sb.committed_off => {
            corrupt = Some(format!(
                "WAL corruption at offset {o} < committed_off {}: {k:?}",
                sb.committed_off
            ));
        }
        (Some(sb), None) | (Some(sb), Some(_)) if sc.valid_end < sb.committed_off => {
            corrupt = Some(format!(
                "valid WAL ends at {} before committed_off {}",
                sc.valid_end, sb.committed_off
            ));
        }
        (_, Some((o, k))) => {
            if let Some(l) = later_valid_frame(&buf, *o) {
                corrupt = Some(format!(
                    "interior corruption: bad frame at {o} ({k:?}), valid record at {l}"
                ));
            }
        }
        _ => {}
    }
    Ok(RawState {
        slots,
        sb_present: !sbb.is_empty(),
        buf,
        scan: sc,
        corrupt,
    })
}

/// Read-only WAL inspection. Never locks, never mutates; a torn tail (e.g. an append in flight)
/// is reported as `tail_bytes`, not as corruption.
pub fn inspect_wal(root: &Path) -> Result<InspectReport, WireError> {
    let raw = read_raw(root)?;
    let eff = analyze(&raw.buf, &raw.scan.records);
    let (masked, cur, rev, pend, sem) = match &eff {
        Ok(e) => (
            e.masked.clone(),
            e.cur_epoch,
            e.max_revoked_epoch,
            e.pending.clone(),
            None,
        ),
        Err(e) => (
            vec![false; raw.scan.records.len()],
            0,
            0,
            vec![],
            Some(e.to_string()),
        ),
    };
    let records = raw
        .scan
        .records
        .iter()
        .enumerate()
        .map(|(i, r)| RecordInfo {
            seq: r.seq,
            op: r.op,
            off: r.off,
            len: r.plen as u32,
            mac: r.mac,
            masked: masked[i],
        })
        .collect();
    Ok(InspectReport {
        sb_slots: raw.slots,
        sb_active: pick_active(&raw.slots),
        records,
        valid_end: raw.scan.valid_end,
        file_len: raw.buf.len() as u64,
        tail_bytes: raw.buf.len() as u64 - raw.scan.valid_end,
        corrupt: raw.corrupt,
        semantic_error: sem,
        cur_epoch: cur,
        max_revoked_epoch: rev,
        pending_rollbacks: pend,
    })
}
