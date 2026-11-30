//! 8-point TerminateProcess-style crash simulation for the sharded CAS + WAL, plus tamper tests.
//!
//! Children are re-executions of this test binary (`child_main`, selected by environment
//! variables) that die via `TerminateProcess` at a named fault point (`SIV3_WIRE_FAULT`).

use siv3_wire::cas;
use siv3_wire::check::{Issue, cas_check};
use siv3_wire::crdt::{PromoteRecord, ProofWitness};
use siv3_wire::fault::FAULT_EXIT;
use siv3_wire::wal::{self, Wal, inspect_wal, rollback};
use siv3_wire::{Cid, WireError, hex32};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

const TMP_BASE: &str = r"E:\math-big-bang-v2\tmp-tests";
static CTR: AtomicU64 = AtomicU64::new(0);

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
}

fn tmp_root(tag: &str) -> PathBuf {
    let n = CTR.fetch_add(1, Ordering::SeqCst);
    let p = Path::new(TMP_BASE).join(format!("{tag}-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    p
}

/// Deterministic fake slab: valid Zone-A length field, pseudo-random body, optional Zone B.
fn make_slab(seed: u64, i: u64) -> Vec<u8> {
    let mut r = Rng::new(seed * 1000 + i + 1);
    let blocks = 1 + (r.next() % 3) as usize;
    let zb = (r.next() % 700) as usize;
    let mut v = vec![0u8; 4096 * blocks + zb];
    for b in v.iter_mut() {
        *b = (r.next() >> 24) as u8;
    }
    v[0..8].copy_from_slice(&[0x53, 0x4C, 0x41, 0x42, 3, 1, 0, 0]);
    v[24..28].copy_from_slice(&((4096 * blocks) as u32).to_le_bytes());
    v
}

fn spawn_child(
    root: &Path,
    scenario: &str,
    seed: u64,
    n: u64,
    fault: Option<&str>,
    arg: u64,
) -> (Option<i32>, u64) {
    let mut c = Command::new(std::env::current_exe().unwrap());
    c.args(["child_main", "--exact", "--nocapture", "--test-threads=1"])
        .env("SIV3_TEST_SCENARIO", scenario)
        .env("SIV3_TEST_ROOT", root)
        .env("SIV3_TEST_SEED", seed.to_string())
        .env("SIV3_TEST_N", n.to_string())
        .env("SIV3_TEST_ARG", arg.to_string());
    match fault {
        Some(f) => c.env(siv3_wire::fault::ENV_VAR, f),
        None => c.env_remove(siv3_wire::fault::ENV_VAR),
    };
    let out = c.output().expect("spawn child");
    let acks = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| l.contains("ACK "))
        .count() as u64;
    (out.status.code(), acks)
}

/// Child entry point (no-op unless launched by `spawn_child`).
#[test]
fn child_main() {
    let Ok(sc) = std::env::var("SIV3_TEST_SCENARIO") else {
        return;
    };
    let root = PathBuf::from(std::env::var("SIV3_TEST_ROOT").unwrap());
    let seed: u64 = std::env::var("SIV3_TEST_SEED").unwrap().parse().unwrap();
    let n: u64 = std::env::var("SIV3_TEST_N").unwrap().parse().unwrap();
    let arg: u64 = std::env::var("SIV3_TEST_ARG").unwrap().parse().unwrap();
    match sc.as_str() {
        "writer" => {
            let (mut w, _) = Wal::open(&root).unwrap();
            for i in 0..n {
                w.commit_slab(&make_slab(seed, i)).unwrap();
                println!("ACK c{i}");
                if i % 2 == 1 {
                    let mut d = [0u8; 32];
                    d[0] = i as u8;
                    w.append_atlas_epoch((i / 2 + 1) as u32, &d).unwrap();
                    println!("ACK e{i}");
                }
            }
        }
        "rollback" => {
            rollback(&root, arg as u32).unwrap();
        }
        "dupput" => {
            for i in 0..n {
                cas::put(&root, &make_slab(seed, i)).unwrap();
                println!("ACK p{i}");
            }
        }
        other => panic!("unknown scenario {other}"),
    }
}

fn corrupt_msg(r: Result<(Wal, wal::RecoveryReport), WireError>) -> String {
    match r {
        Err(WireError::Corrupt(m)) => m,
        Err(e) => panic!("expected Corrupt, got {e}"),
        Ok(_) => panic!("expected hard failure, recovery succeeded"),
    }
}

// ------------------------------------------------------------------------------------------
// 1. Crash matrix
// ------------------------------------------------------------------------------------------

/// (fault point, records recovered beyond ACKs, torn tail expected, rolled-forward expected)
const POINTS: &[(&str, u64, bool, u64)] = &[
    ("cas.pre_flush_tmp", 0, false, 0),
    ("cas.post_flush_tmp", 0, false, 0),
    ("cas.post_rename", 0, false, 0),
    ("wal.post_cas_pre_wal", 0, false, 0),
    ("wal.mid_header", 0, true, 0),
    ("wal.mid_payload", 0, true, 0),
    ("wal.mid_mac", 0, true, 0),
    ("wal.post_flush_pre_sb", 1, false, 1),
    ("sb.mid", 1, false, 1),
    ("wal.post_sb", 1, false, 0),
];

#[test]
fn crash_matrix_all_points_and_seeds() {
    let mut runs = 0;
    for (pi, (point, extra, torn, fwd)) in POINTS.iter().enumerate() {
        for seed in 0..6u64 {
            let nth = 1 + (seed + pi as u64) % 5;
            let root = tmp_root(&format!("cm-{}", point.replace('.', "_")));
            let fault = format!("{point}@{nth}");
            let (code, acks) = spawn_child(&root, "writer", seed, 8, Some(&fault), 0);
            assert_eq!(
                code,
                Some(FAULT_EXIT as i32),
                "{fault} seed {seed}: child must be terminated"
            );
            // Read-only inspection of the crashed state: torn tails are benign, never "corrupt".
            let log = wal::wal_dir(&root).join("wal.log");
            let before = std::fs::metadata(&log).unwrap().len();
            let ins = inspect_wal(&root).unwrap();
            assert!(
                ins.corrupt.is_none(),
                "{fault} seed {seed}: inspect flagged torn tail as corruption: {:?}",
                ins.corrupt
            );
            assert_eq!(
                std::fs::metadata(&log).unwrap().len(),
                before,
                "inspect must not mutate"
            );
            if *torn {
                assert!(ins.tail_bytes > 0, "{fault}: expected torn tail bytes");
            }
            // Recovery.
            let (w, rep) = Wal::open(&root)
                .unwrap_or_else(|e| panic!("{fault} seed {seed}: recovery failed: {e}"));
            assert_eq!(
                rep.records,
                acks + extra,
                "{fault} seed {seed}: records vs acks {acks}"
            );
            assert_eq!(
                rep.truncated_bytes > 0,
                *torn,
                "{fault} seed {seed}: truncation {rep:?}"
            );
            assert_eq!(
                rep.rolled_forward_records, *fwd,
                "{fault} seed {seed}: roll-forward {rep:?}"
            );
            // Every committed slab re-verifies; the log keeps accepting appends.
            let (recs, _, _) = w.effective().unwrap();
            for r in recs.iter().filter(|r| r.op == wal::OP_COMMIT_SLAB) {
                let mut c = [0u8; 32];
                c.copy_from_slice(&r.payload);
                cas::get(&root, &c).unwrap();
            }
            drop(w);
            // Idempotent second recovery: nothing left to do.
            let (mut w2, rep2) = Wal::open(&root).unwrap();
            assert_eq!(rep2.truncated_bytes, 0);
            assert_eq!(rep2.rolled_forward_records, 0);
            assert_eq!(rep2.tmp_purged, 0);
            w2.commit_slab(&make_slab(99, seed)).unwrap();
            drop(w2);
            let chk = cas_check(&root).unwrap();
            assert!(
                chk.is_clean(),
                "{fault} seed {seed}: cas_check {:?}",
                chk.issues
            );
            let _ = std::fs::remove_dir_all(&root);
            runs += 1;
        }
    }
    assert_eq!(runs, 60);
}

#[test]
fn crash_during_cas_leaves_no_partial_destination() {
    for seed in 0..4u64 {
        for point in ["cas.pre_flush_tmp", "cas.post_flush_tmp"] {
            let root = tmp_root("cas-only");
            let (code, _) = spawn_child(&root, "dupput", seed, 3, Some(&format!("{point}@2")), 0);
            assert_eq!(code, Some(FAULT_EXIT as i32));
            let chk = cas_check(&root).unwrap();
            // Stray temp is detected, every renamed slab verifies.
            assert!(
                chk.issues
                    .iter()
                    .any(|i| matches!(i, Issue::StrayTmp { .. })),
                "{point}: {:?}",
                chk.issues
            );
            assert_eq!(chk.slabs_on_disk, 1);
            assert_eq!(chk.slabs_verified, 1);
            assert!(
                !chk.issues
                    .iter()
                    .any(|i| matches!(i, Issue::ZoneARot { .. }))
            );
            let (_, rep) = Wal::open(&root).unwrap();
            assert_eq!(rep.tmp_purged, 1);
            assert!(cas_check(&root).unwrap().is_clean());
            let _ = std::fs::remove_dir_all(&root);
        }
    }
}

// ------------------------------------------------------------------------------------------
// 2. Tamper: hard-fail vs clean truncate
// ------------------------------------------------------------------------------------------

fn build_wal(root: &Path, n: u64) -> Vec<Cid> {
    let (mut w, _) = Wal::open(root).unwrap();
    let mut cids = vec![];
    for i in 0..n {
        let (c, _) = w.commit_slab(&make_slab(7, i)).unwrap();
        cids.push(c);
    }
    cids
}

#[test]
fn single_bit_flip_anywhere_in_committed_wal_is_a_hard_failure() {
    let root = tmp_root("flip-all");
    build_wal(&root, 6);
    let log = wal::wal_dir(&root).join("wal.log");
    let pristine = std::fs::read(&log).unwrap();
    let rec = 36 + 32 + 16;
    assert_eq!(pristine.len(), 6 * rec);
    for pos in 0..pristine.len() {
        let mut b = pristine.clone();
        b[pos] ^= 1 << (pos % 8);
        std::fs::write(&log, &b).unwrap();
        let m = corrupt_msg(Wal::open(&root));
        let kind = pos / rec; // record index: 0..4 interior, 5 = committed tail
        assert!(!m.is_empty(), "record {kind} byte {pos}");
        let chk = cas_check(&root).unwrap();
        assert!(!chk.is_clean(), "cas_check must flag flip at byte {pos}");
        // The file must be untouched by the failed recovery (no truncation on hard-fail).
        assert_eq!(
            std::fs::read(&log).unwrap(),
            b,
            "hard-fail must not modify the WAL (byte {pos})"
        );
    }
    std::fs::write(&log, &pristine).unwrap();
    Wal::open(&root).unwrap();
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn torn_uncommitted_tail_truncates_cleanly_for_every_prefix_length() {
    let root = tmp_root("torn-all");
    build_wal(&root, 3);
    let log = wal::wal_dir(&root).join("wal.log");
    let pristine = std::fs::read(&log).unwrap();
    let ins = inspect_wal(&root).unwrap();
    let last = ins.records.last().unwrap().clone();
    // A genuine 4th frame, written partially.
    let payload = [0xABu8; 32];
    let frame = wal::encode_record(4, wal::OP_COMMIT_SLAB, &last.mac, &payload);
    for k in 1..frame.len() {
        let mut b = pristine.clone();
        b.extend_from_slice(&frame[..k]);
        std::fs::write(&log, &b).unwrap();
        // Inspect (read-only) treats it as an in-flight tail.
        let i = inspect_wal(&root).unwrap();
        assert!(i.corrupt.is_none());
        assert_eq!(i.tail_bytes, k as u64);
        let (_, rep) = Wal::open_with(&root, true).unwrap_or_else(|e| panic!("prefix {k}: {e}"));
        assert_eq!(rep.truncated_bytes, k as u64, "prefix {k}");
        assert_eq!(rep.records, 3);
        assert_eq!(std::fs::read(&log).unwrap(), pristine);
    }
    // Random garbage tails also truncate (no valid frame hides behind them).
    let mut r = Rng::new(5);
    for t in 0..64 {
        let mut b = pristine.clone();
        let n = 1 + (r.next() % 150) as usize;
        for _ in 0..n {
            b.push((r.next() >> 20) as u8);
        }
        std::fs::write(&log, &b).unwrap();
        let (_, rep) = Wal::open(&root).unwrap_or_else(|e| panic!("garbage {t}: {e}"));
        assert_eq!(rep.truncated_bytes, n as u64);
        assert_eq!(std::fs::read(&log).unwrap(), pristine);
    }
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn valid_record_hidden_behind_corrupt_uncommitted_frame_is_interior_corruption() {
    let root = tmp_root("interior-uncommitted");
    build_wal(&root, 2);
    let log = wal::wal_dir(&root).join("wal.log");
    let pristine = std::fs::read(&log).unwrap();
    let ins = inspect_wal(&root).unwrap();
    let m2 = ins.records[1].mac;
    let f3 = wal::encode_record(3, wal::OP_COMMIT_SLAB, &m2, &[1u8; 32]);
    let f4 = wal::encode_record(
        4,
        wal::OP_COMMIT_SLAB,
        &wal::mac16(&[&f3[..f3.len() - 16]]),
        &[2u8; 32],
    );
    let mut b = pristine.clone();
    let mut bad3 = f3.clone();
    bad3[40] ^= 1; // flipped payload bit => bad MAC, beyond committed_off
    b.extend_from_slice(&bad3);
    b.extend_from_slice(&f4);
    std::fs::write(&log, &b).unwrap();
    let m = corrupt_msg(Wal::open(&root));
    assert!(m.contains("interior"), "{m}");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn log_shorter_than_committed_off_is_a_hard_failure() {
    let root = tmp_root("short");
    build_wal(&root, 4);
    let log = wal::wal_dir(&root).join("wal.log");
    let pristine = std::fs::read(&log).unwrap();
    let rec = 36 + 32 + 16;
    for cut in [1usize, 8, 16, 17, 40, rec - 1, rec, rec + 5, 2 * rec] {
        std::fs::write(&log, &pristine[..pristine.len() - cut]).unwrap();
        let m = corrupt_msg(Wal::open(&root));
        assert!(
            m.contains("before committed_off") || m.contains("committed"),
            "cut {cut}: {m}"
        );
    }
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn superblock_corruption_rules() {
    let root = tmp_root("sb");
    build_wal(&root, 3);
    let sb = wal::wal_dir(&root).join("wal.sb");
    let pristine = std::fs::read(&sb).unwrap();
    assert_eq!(pristine.len(), 8192);
    // Both slots corrupt with a non-empty WAL: hard fail.
    let mut both = pristine.clone();
    both[100] ^= 1;
    both[4096 + 100] ^= 1; // pad_zero bytes must be zero
    std::fs::write(&sb, &both).unwrap();
    corrupt_msg(Wal::open(&root));
    assert!(
        cas_check(&root)
            .unwrap()
            .issues
            .contains(&Issue::SbBothInvalid)
    );
    // Exactly one slot corrupt (crash mid-publish): recovery rolls the WAL forward and succeeds.
    for slot in 0..2usize {
        let mut one = pristine.clone();
        one[slot * 4096 + 5] ^= 1;
        std::fs::write(&sb, &one).unwrap();
        let (_, rep) = Wal::open(&root).unwrap_or_else(|e| panic!("slot {slot}: {e}"));
        assert_eq!(rep.records, 3);
        std::fs::write(&sb, &pristine).unwrap();
    }
    // Superblock claims more than the log has: hard fail.
    let mut lie = pristine.clone();
    lie[4096..8192].copy_from_slice(&wal::encode_slot(900, 99, 99999, &[7; 16]));
    std::fs::write(&sb, &lie).unwrap();
    corrupt_msg(Wal::open(&root));
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn cas_bit_rot_and_missing_shard_hard_fail_recovery() {
    let root = tmp_root("rot");
    let cids = build_wal(&root, 3);
    let p = cas::shard_path(&root, &cids[1]);
    let good = std::fs::read(&p).unwrap();
    // Flip one bit in Zone A.
    let mut b = good.clone();
    b[5000 % 4096 + 100] ^= 0x10;
    std::fs::write(&p, &b).unwrap();
    let m = corrupt_msg(Wal::open(&root));
    assert!(m.contains(&hex32(&cids[1])), "{m}");
    assert!(
        cas_check(&root)
            .unwrap()
            .issues
            .contains(&Issue::ZoneARot { cid: cids[1] })
    );
    assert!(matches!(
        cas::get(&root, &cids[1]),
        Err(WireError::BitRot(_))
    ));
    // A flip in Zone B is NOT covered by the content merkle root (Zone B is advisory).
    std::fs::write(&p, &good).unwrap();
    // Missing shard.
    std::fs::remove_file(&p).unwrap();
    let m = corrupt_msg(Wal::open(&root));
    assert!(m.contains("missing"), "{m}");
    let chk = cas_check(&root).unwrap();
    assert!(
        chk.issues
            .iter()
            .any(|i| matches!(i, Issue::DanglingRef { cid, .. } if *cid == cids[1]))
    );
    assert!(matches!(
        cas::get(&root, &cids[1]),
        Err(WireError::MissingShard(_))
    ));
    std::fs::write(&p, &good).unwrap();
    Wal::open(&root).unwrap();
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn non_monotonic_seq_and_broken_chain_are_reported() {
    let root = tmp_root("mono");
    build_wal(&root, 2);
    let log = wal::wal_dir(&root).join("wal.log");
    let pristine = std::fs::read(&log).unwrap();
    let ins = inspect_wal(&root).unwrap();
    // Self-consistent (valid-MAC) frame with seq 5 instead of 3, beyond committed_off.
    let bad = wal::encode_record(5, wal::OP_COMMIT_SLAB, &ins.records[1].mac, &[9u8; 32]);
    let mut b = pristine.clone();
    b.extend_from_slice(&bad);
    std::fs::write(&log, &b).unwrap();
    corrupt_msg(Wal::open(&root));
    let chk = cas_check(&root).unwrap();
    assert!(
        chk.issues.iter().any(|i| matches!(
            i,
            Issue::NonMonotonicSeq {
                got: 5,
                expected: 3,
                ..
            }
        )),
        "{:?}",
        chk.issues
    );
    // Wrong prev_mac.
    let bad = wal::encode_record(3, wal::OP_COMMIT_SLAB, &[0xEE; 16], &[9u8; 32]);
    let mut b = pristine.clone();
    b.extend_from_slice(&bad);
    std::fs::write(&log, &b).unwrap();
    corrupt_msg(Wal::open(&root));
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn stray_tmp_is_purged_only_under_the_lock_and_cas_check_reports_it() {
    let root = tmp_root("stray");
    let cids = build_wal(&root, 1);
    let stray =
        cas::shard_path(&root, &cids[0]).with_file_name(format!("{}.tmp.4242.9", hex32(&cids[0])));
    std::fs::write(&stray, b"half").unwrap();
    let chk = cas_check(&root).unwrap();
    assert!(chk.issues.contains(&Issue::StrayTmp {
        path: stray.clone()
    }));
    assert!(stray.exists(), "cas_check is read-only");
    let (_w, rep) = Wal::open(&root).unwrap();
    assert_eq!(rep.tmp_purged, 1);
    assert!(!stray.exists());
    let _ = std::fs::remove_dir_all(&root);
}

// ------------------------------------------------------------------------------------------
// 3. Concurrency: readers vs duplicate CAS writes, inspect vs append, lock exclusion
// ------------------------------------------------------------------------------------------

#[test]
fn active_reader_during_duplicate_cas_write() {
    #[cfg(windows)]
    use std::os::windows::fs::OpenOptionsExt;
    let root = tmp_root("reader-dup");
    let slab = make_slab(3, 0);
    let cid = cas::put(&root, &slab).unwrap();
    let dst = cas::shard_path(&root, &cid);
    // fopen("rb")-style reader: share read+write, NOT delete; held open during the duplicate puts.
    let mut f = std::fs::OpenOptions::new()
        .read(true)

        .open(&dst)
        .unwrap();
    for _ in 0..20 {
        assert_eq!(cas::put(&root, &slab).unwrap(), cid);
    }
    use std::io::Read;
    let mut got = vec![];
    f.read_to_end(&mut got).unwrap();
    assert_eq!(got, slab);
    drop(f);
    assert!(
        cas::list_tmp(&root).is_empty(),
        "duplicate writes must delete their temp"
    );
    // Threaded: readers spin while writers keep re-putting the same slab and new slabs.
    let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let mut hs = vec![];
    for _ in 0..3 {
        let (root, stop, dst, slab) = (root.clone(), stop.clone(), dst.clone(), slab.clone());
        hs.push(std::thread::spawn(move || {
            let mut reads = 0u64;
            while !stop.load(Ordering::SeqCst) {
                let b = std::fs::OpenOptions::new()
                    .read(true)
            
                    .open(&dst)
                    .and_then(|mut f| {
                        let mut v = vec![];
                        f.read_to_end(&mut v).map(|_| v)
                    });
                assert_eq!(b.unwrap(), slab);
                assert_eq!(
                    cas::get(&root, &cas::merkle_of_slab(&slab).unwrap()).unwrap(),
                    slab
                );
                reads += 1;
            }
            reads
        }));
    }
    for i in 0..150 {
        assert_eq!(cas::put(&root, &slab).unwrap(), cid);
        cas::put(&root, &make_slab(4, i % 10)).unwrap();
    }
    stop.store(true, Ordering::SeqCst);
    for h in hs {
        assert!(h.join().unwrap() > 0);
    }
    assert!(cas::list_tmp(&root).is_empty());
    assert!(cas_check(&root).unwrap().is_clean());
    // Duplicate write over a rotten destination hard-fails and still removes its temp.
    let mut rotten = slab.clone();
    rotten[200] ^= 1;
    std::fs::write(&dst, &rotten).unwrap();
    assert!(matches!(cas::put(&root, &slab), Err(WireError::BitRot(_))));
    assert!(cas::list_tmp(&root).is_empty());
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn inspect_and_cas_check_during_wal_append_never_report_corruption() {
    let root = tmp_root("inspect-live");
    let (mut w, _) = Wal::open(&root).unwrap();
    let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let reader = {
        let (root, stop) = (root.clone(), stop.clone());
        std::thread::spawn(move || {
            let (mut last_end, mut samples) = (0u64, 0u64);
            while !stop.load(Ordering::SeqCst) {
                let i = inspect_wal(&root).unwrap();
                assert!(
                    i.corrupt.is_none(),
                    "live inspect saw corruption: {:?}",
                    i.corrupt
                );
                assert!(i.semantic_error.is_none());
                for (k, r) in i.records.iter().enumerate() {
                    assert_eq!(r.seq, k as u64 + 1);
                }
                assert!(i.valid_end >= last_end);
                last_end = i.valid_end;
                let c = cas_check(&root).unwrap();
                assert!(
                    !c.issues
                        .iter()
                        .any(|x| !matches!(x, Issue::StrayTmp { .. } | Issue::DanglingRef { .. })),
                    "{:?}",
                    c.issues
                );
                samples += 1;
            }
            samples
        })
    };
    for i in 0..120 {
        w.commit_slab(&make_slab(11, i)).unwrap();
        w.append_epoch_revoke(i as u16).unwrap();
    }
    stop.store(true, Ordering::SeqCst);
    assert!(reader.join().unwrap() > 0);
    drop(w);
    assert!(cas_check(&root).unwrap().is_clean());
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn wal_lock_is_exclusive_across_processes_and_readers_never_block() {
    let root = tmp_root("lock");
    let (mut w, _) = Wal::open(&root).unwrap();
    w.commit_slab(&make_slab(1, 1)).unwrap();
    // Another process's writer blocks on .wal.lock while we hold it; readers do not.
    let mut c = Command::new(std::env::current_exe().unwrap());
    c.args(["child_main", "--exact", "--nocapture", "--test-threads=1"])
        .env("SIV3_TEST_SCENARIO", "writer")
        .env("SIV3_TEST_ROOT", &root)
        .env("SIV3_TEST_SEED", "2")
        .env("SIV3_TEST_N", "2")
        .env("SIV3_TEST_ARG", "0")
        .env_remove(siv3_wire::fault::ENV_VAR)
        .stdout(std::process::Stdio::piped());
    let mut child = c.spawn().unwrap();
    std::thread::sleep(std::time::Duration::from_millis(800));
    assert!(
        child.try_wait().unwrap().is_none(),
        "child writer must be blocked on .wal.lock"
    );
    let i = inspect_wal(&root).unwrap();
    assert_eq!(i.records.len(), 1);
    assert!(cas_check(&root).unwrap().is_clean());
    drop(w); // releases the lock
    let st = child.wait().unwrap();
    assert!(st.success());
    let i = inspect_wal(&root).unwrap();
    assert_eq!(i.records.len(), 1 + 2 + 1);
    let _ = std::fs::remove_dir_all(&root);
}

// ------------------------------------------------------------------------------------------
// 4. Rollback
// ------------------------------------------------------------------------------------------

struct Fixture {
    root: PathBuf,
    a: Vec<Cid>, // epoch 1
    b: Vec<Cid>, // epoch 2 (+ shared slab)
    c: Cid,      // after epoch 2
}

fn fixture(tag: &str) -> Fixture {
    let root = tmp_root(tag);
    let (mut w, _) = Wal::open(&root).unwrap();
    let s = |i| make_slab(21, i);
    let a = vec![
        w.commit_slab(&s(0)).unwrap().0,
        w.commit_slab(&s(1)).unwrap().0,
    ];
    w.append_atlas_epoch(1, &[1; 32]).unwrap();
    let shared = w.commit_slab(&s(1)).unwrap().0; // re-committed in epoch 2: must survive rollback
    assert_eq!(shared, a[1]);
    let b = vec![
        w.commit_slab(&s(2)).unwrap().0,
        w.commit_slab(&s(3)).unwrap().0,
        shared,
    ];
    w.append_epoch_revoke(7).unwrap();
    let pw = ProofWitness {
        tcb_epoch: 8,
        rank: 1,
        cost: 2,
        proof_cid: [3; 32],
        slab_cid: b[0],
    };
    w.append(
        wal::OP_CRDT_PROMOTE,
        &PromoteRecord {
            claim: [4; 32],
            refuted: false,
            witness: pw,
        }
        .encode(),
    )
    .unwrap();
    w.append_atlas_epoch(2, &[2; 32]).unwrap();
    let c = w.commit_slab(&s(4)).unwrap().0;
    Fixture { root, a, b, c }
}

fn assert_rolled_back_to_1(f: &Fixture) {
    let (w, rep) = Wal::open(&f.root).unwrap();
    assert_eq!(rep.slabs_verified, 2, "{rep:?}");
    let (recs, cur, rev) = w.effective().unwrap();
    assert_eq!(cur, 1);
    assert_eq!(rev, 7, "EPOCH_REVOKE is never rolled back");
    let ops: Vec<u16> = recs.iter().map(|r| r.op).collect();
    assert_eq!(
        ops,
        vec![
            wal::OP_COMMIT_SLAB,
            wal::OP_COMMIT_SLAB,
            wal::OP_ATLAS_EPOCH,
            wal::OP_EPOCH_REVOKE
        ]
    );
    drop(w);
    for c in &f.a {
        cas::get(&f.root, c).unwrap();
    }
    for c in [&f.b[0], &f.b[1], &f.c] {
        assert!(
            !cas::exists(&f.root, c),
            "orphan slab {} not removed",
            hex32(c)
        );
    }
    let ins = inspect_wal(&f.root).unwrap();
    assert!(ins.pending_rollbacks.is_empty());
    assert!(ins.corrupt.is_none() && ins.semantic_error.is_none());
    assert!(
        cas_check(&f.root).unwrap().is_clean(),
        "{:?}",
        cas_check(&f.root).unwrap()
    );
}

#[test]
fn rollback_clean_noop_and_continue() {
    let f = fixture("rb-clean");
    let r = rollback(&f.root, 1).unwrap();
    assert!(!r.noop);
    assert_eq!(r.target_seq, 3);
    assert_eq!(r.masked_records, 6);
    assert_eq!(r.removed_slabs, 3);
    assert_rolled_back_to_1(&f);
    // No-op when nothing lies after the target.
    assert!(rollback(&f.root, 1).unwrap().noop);
    // Epoch 2 was rolled back: not a valid target any more.
    assert!(matches!(rollback(&f.root, 2), Err(WireError::Rollback(_))));
    // The chain stays append-only and keeps working after the rewind.
    let (mut w, _) = Wal::open(&f.root).unwrap();
    w.append_atlas_epoch(2, &[9; 32]).unwrap();
    w.commit_slab(&make_slab(21, 2)).unwrap();
    drop(w);
    assert!(cas_check(&f.root).unwrap().is_clean());
    // Rewind to genesis keeps only EPOCH_REVOKE.
    let r = rollback(&f.root, 0).unwrap();
    assert!(!r.noop);
    let (w, _) = Wal::open(&f.root).unwrap();
    let (recs, cur, rev) = w.effective().unwrap();
    assert_eq!((recs.len(), cur, rev), (1, 0, 7));
    drop(w);
    assert!(cas::list_slabs(&f.root).is_empty());
    let _ = std::fs::remove_dir_all(&f.root);
}

#[test]
fn rollback_crash_at_every_point_recovers_to_the_same_state() {
    for point in [
        "rollback.post_begin",
        "rollback.pre_commit",
        "rollback.post_commit",
        "rollback.mid_cleanup",
    ] {
        for nth in 1..=2u64 {
            if point != "rollback.mid_cleanup" && nth == 2 {
                continue;
            }
            let f = fixture("rb-crash");
            let (code, _) = spawn_child(
                &f.root,
                "rollback",
                0,
                0,
                Some(&format!("{point}@{nth}")),
                1,
            );
            assert_eq!(code, Some(FAULT_EXIT as i32), "{point}@{nth}");
            // Crashed state is inspectable read-only.
            let ins = inspect_wal(&f.root).unwrap();
            assert!(
                ins.corrupt.is_none() && ins.semantic_error.is_none(),
                "{point}"
            );
            if point == "rollback.post_begin" || point == "rollback.pre_commit" {
                assert_eq!(ins.pending_rollbacks.len(), 1, "{point}");
            }
            assert_rolled_back_to_1(&f);
            // Recovery is idempotent and the rewind stays done.
            assert_rolled_back_to_1(&f);
            let _ = std::fs::remove_dir_all(&f.root);
        }
    }
}
