//! `cas_check(root)`: read-only integrity audit (never locks, never mutates).

use crate::wal::{self, BadKind};
use crate::{Cid, WireError, cas};
use std::path::PathBuf;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Issue {
    SbBothInvalid,
    WalBadMac {
        off: u64,
    },
    NonMonotonicSeq {
        off: u64,
        got: u64,
        expected: u64,
    },
    WalCorrupt {
        detail: String,
    },
    SemanticError(String),
    /// Zone-A bytes of an on-disk slab do not hash to its file name.
    ZoneARot {
        cid: Cid,
    },
    BadSlabFormat {
        cid: Cid,
    },
    DanglingRef {
        cid: Cid,
        seq: u64,
    },
    StrayTmp {
        path: PathBuf,
    },
}

#[derive(Clone, Debug, Default)]
pub struct CheckReport {
    pub wal_records: u64,
    pub last_seq: u64,
    pub committed_seq: u64,
    pub committed_off: u64,
    pub referenced_slabs: u64,
    pub slabs_on_disk: u64,
    pub slabs_verified: u64,
    pub issues: Vec<Issue>,
    /// Benign observations (torn tail, one invalid superblock slot, pending rollback).
    pub warnings: Vec<String>,
}

impl CheckReport {
    pub fn is_clean(&self) -> bool {
        self.issues.is_empty()
    }
}

pub fn cas_check(root: &std::path::Path) -> Result<CheckReport, WireError> {
    let raw = wal::read_raw(root)?;
    let mut r = CheckReport::default();
    let active = raw
        .slots
        .iter()
        .flatten()
        .max_by_key(|s| s.slot_gen)
        .copied();
    r.wal_records = raw.scan.records.len() as u64;
    r.last_seq = raw.scan.last_seq;
    if let Some(sb) = &active {
        r.committed_seq = sb.committed_seq;
        r.committed_off = sb.committed_off;
    }
    if raw.sb_present && active.is_none() && raw.buf.is_empty() {
        r.warnings
            .push("both superblock slots invalid, WAL empty".into());
    }
    if let Some(c) = &raw.corrupt {
        if c.starts_with("both superblock") {
            r.issues.push(Issue::SbBothInvalid);
        } else {
            r.issues.push(match &raw.scan.bad {
                Some((off, BadKind::BadMac)) => Issue::WalBadMac { off: *off },
                Some((off, BadKind::NonMonotonicSeq { got, expected })) => Issue::NonMonotonicSeq {
                    off: *off,
                    got: *got,
                    expected: *expected,
                },
                _ => Issue::WalCorrupt { detail: c.clone() },
            });
        }
    } else if let Some((off, k)) = &raw.scan.bad {
        r.warnings.push(format!(
            "torn/in-flight tail at offset {off} ({k:?}), {} bytes",
            raw.buf.len() as u64 - off
        ));
    }
    if raw.slots.iter().filter(|s| s.is_none()).count() == 1 {
        r.warnings
            .push("one superblock slot invalid (crash mid-publish or bit-rot)".into());
    }
    let eff = wal::analyze(&raw.buf, &raw.scan.records);
    match eff {
        Err(e) => r.issues.push(Issue::SemanticError(e.to_string())),
        Ok(eff) => {
            for p in &eff.pending {
                r.warnings.push(format!(
                    "pending rollback to epoch {} (BEGIN seq {})",
                    p.epoch, p.begin_seq
                ));
            }
            let (live, _) = wal::slab_refs(&raw.buf, &raw.scan.records, &eff);
            r.referenced_slabs = live.len() as u64;
            for (cid, seq) in &live {
                if !cas::exists(root, cid) {
                    r.issues.push(Issue::DanglingRef {
                        cid: *cid,
                        seq: *seq,
                    });
                }
            }
        }
    }
    for (cid, path) in cas::list_slabs(root) {
        r.slabs_on_disk += 1;
        let bytes = match std::fs::read(&path) {
            Ok(b) => b,
            Err(_) => {
                r.issues.push(Issue::BadSlabFormat { cid });
                continue;
            }
        };
        match cas::merkle_of_slab(&bytes) {
            Ok(m) if m == cid => r.slabs_verified += 1,
            Ok(_) => r.issues.push(Issue::ZoneARot { cid }),
            Err(_) => r.issues.push(Issue::BadSlabFormat { cid }),
        }
    }
    for p in cas::list_tmp(root) {
        r.issues.push(Issue::StrayTmp { path: p });
    }
    Ok(r)
}
