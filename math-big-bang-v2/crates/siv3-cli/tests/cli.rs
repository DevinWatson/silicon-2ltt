//! Independent spec-derived CLI tests for `siv3` (`crates/siv3-cli`).
//! Tests `verify`, `inspect`, `cas-check`, `rollback`, exit codes 0/1/2/3, and output grammar
//! strictly from `spec/SLIR-v3.md` §10 and `crates/siv3-cli/src/main.rs`.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_siv3");
const NONCE_HEX: &str = "00112233445566778899aabbccddeeff";
const NONCE_HEX2: &str = "00112233445566778899aabbccddeefe";

fn run_cli(args: &[&str]) -> Output {
    Command::new(BIN)
        .args(args)
        .output()
        .expect("failed to execute siv3 binary")
}

fn stdout_trimmed(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).trim().to_string()
}

fn golden_path(id: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../units/golden")
        .join(format!("{id}.slab"))
}

struct TmpDir(PathBuf);
impl TmpDir {
    fn new(tag: &str) -> Self {
        let p = PathBuf::from(r"E:\math-big-bang-v2\tmp-tests")
            .join(format!("cli-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&p);
        std::fs::create_dir_all(&p).expect("create tmp test dir");
        Self(p)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn assert_is_lower_hex64(s: &str) {
    assert_eq!(s.len(), 64, "expected 64-char hex, got {s:?}");
    assert!(
        s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
        "expected lowercase hex, got {s:?}"
    );
}

// =====================================================================================
// `verify` — positive goldens, OK grammar, exit 0, nonce sensitivity
// =====================================================================================

#[test]
fn cli_verify_goldens_ok_format_and_exit_0() {
    for (id, exp_items) in [
        ("G001", 3u32),
        ("G007", 1),
        ("G048", 15),
        ("G061", 1),
        ("G064", 2),
    ] {
        let p = golden_path(id);
        let o = run_cli(&["verify", p.to_str().unwrap(), "--nonce", NONCE_HEX]);
        assert_eq!(
            o.status.code(),
            Some(0),
            "{id}: stderr={}",
            String::from_utf8_lossy(&o.stderr)
        );
        let line = stdout_trimmed(&o);
        let parts: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(parts.len(), 4, "{id}: bad OK line {line:?}");
        assert_eq!(parts[0], "OK");
        assert_is_lower_hex64(parts[1]);
        assert_eq!(
            parts[2].parse::<u32>().unwrap(),
            exp_items,
            "{id}: item_count mismatch"
        );
        let vm_steps: u64 = parts[3].parse().expect("vm_steps u64");
        if id == "G048" {
            assert!(vm_steps > 0, "G048 should execute SilVM steps");
        }
        if id == "G001" {
            assert_eq!(vm_steps, 0);
        }
    }
}

#[test]
fn cli_verify_uppercase_nonce_accepted_and_different_nonce_changes_rn() {
    let p = golden_path("G001");
    let o1 = run_cli(&["verify", p.to_str().unwrap(), "--nonce", NONCE_HEX]);
    let o1_up = run_cli(&[
        "verify",
        p.to_str().unwrap(),
        "--nonce",
        &NONCE_HEX.to_uppercase(),
    ]);
    let o2 = run_cli(&["verify", p.to_str().unwrap(), "--nonce", NONCE_HEX2]);
    assert_eq!(o1.status.code(), Some(0));
    assert_eq!(o1_up.status.code(), Some(0));
    assert_eq!(o2.status.code(), Some(0));
    assert_eq!(stdout_trimmed(&o1), stdout_trimmed(&o1_up));
    assert_ne!(stdout_trimmed(&o1), stdout_trimmed(&o2));
}

#[test]
fn cli_verify_zone_b_appended_preserves_exact_ok_line() {
    let tmp = TmpDir::new("zoneb");
    let mut bytes = std::fs::read(golden_path("G001")).unwrap();
    let orig_out = run_cli(&[
        "verify",
        golden_path("G001").to_str().unwrap(),
        "--nonce",
        NONCE_HEX,
    ]);
    bytes.extend_from_slice(b"SZB3_ADVISORY_GARBAGE_BYTES_IGNORED_BY_TCB");
    let p = tmp.path().join("with_zone_b.slab");
    std::fs::write(&p, &bytes).unwrap();
    let out = run_cli(&["verify", p.to_str().unwrap(), "--nonce", NONCE_HEX]);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(stdout_trimmed(&out), stdout_trimmed(&orig_out));
}

// =====================================================================================
// `verify` — IO errors (Exit 3: 101, 102, 103, 106)
// =====================================================================================

#[test]
fn cli_io_101_bad_args_and_nonces() {
    let g1 = golden_path("G001");
    let g1s = g1.to_str().unwrap();
    let cases: &[&[&str]] = &[
        &[],
        &["unknown-subcmd"],
        &["verify"],
        &["verify", "--nonce", NONCE_HEX],
        &["verify", g1s],
        &["verify", g1s, "--nonce", "short"],
        &[
            "verify",
            g1s,
            "--nonce",
            "00112233445566778899aabbccddeeff00",
        ],
        &["verify", g1s, "--nonce", "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"],
        &["verify", g1s, "--nonce", NONCE_HEX, "--ccx", "nothex"],
        &["cas-check"],
        &["rollback"],
        &["rollback", "--cas", r"E:\math-big-bang-v2\tmp-tests"],
        &[
            "rollback",
            "--cas",
            r"E:\math-big-bang-v2\tmp-tests",
            "--epoch",
            "notnum",
        ],
    ];
    for args in cases {
        let o = run_cli(args);
        assert_eq!(
            o.status.code(),
            Some(3),
            "args={args:?}: out={:?}",
            stdout_trimmed(&o)
        );
        assert_eq!(stdout_trimmed(&o), "ERR IO 101 0 0", "args={args:?}");
    }
}

#[test]
fn cli_io_102_missing_file() {
    let missing = r"E:\math-big-bang-v2\tmp-tests\definitely_does_not_exist_12345.slab";
    let o = run_cli(&["verify", missing, "--nonce", NONCE_HEX]);
    assert_eq!(o.status.code(), Some(3));
    assert_eq!(stdout_trimmed(&o), "ERR IO 102 0 0");
}

#[test]
fn cli_io_103_file_smaller_than_64_bytes() {
    let tmp = TmpDir::new("short");
    let p = tmp.path().join("tiny.slab");
    std::fs::write(&p, [0u8; 32]).unwrap();
    let o = run_cli(&["verify", p.to_str().unwrap(), "--nonce", NONCE_HEX]);
    assert_eq!(o.status.code(), Some(3));
    assert_eq!(stdout_trimmed(&o), "ERR IO 103 0 0");
}

#[test]
fn cli_io_106_bad_ccx_mask() {
    let g1 = golden_path("G001");
    let g1s = g1.to_str().unwrap();
    // 0x0 is rejected by ccx_assert; 0x8000_0000_0000_0000 does not match any single L3 CCX mask
    for mask in ["0", "0x0", "0xffffffffffffffff"] {
        let o = run_cli(&["verify", g1s, "--nonce", NONCE_HEX, "--ccx", mask]);
        assert_eq!(
            o.status.code(),
            Some(3),
            "mask={mask}: out={:?}",
            stdout_trimmed(&o)
        );
        assert_eq!(stdout_trimmed(&o), "ERR IO 106 0 0", "mask={mask}");
    }
}

// =====================================================================================
// `verify` — Exit 1 (REJECT: HDR / TLV / DAG) and Exit 2 (BUDGET)
// =====================================================================================

#[test]
fn cli_reject_exit_1_hdr_and_tlv_mutations() {
    let tmp = TmpDir::new("reject");
    let orig = std::fs::read(golden_path("G001")).unwrap();

    // Bad magic -> ERR HDR 201 0 0 (exit 1)
    let mut b1 = orig.clone();
    b1[0] ^= 0xFF;
    let p1 = tmp.path().join("bad_magic.slab");
    std::fs::write(&p1, &b1).unwrap();
    let o1 = run_cli(&["verify", p1.to_str().unwrap(), "--nonce", NONCE_HEX]);
    assert_eq!(o1.status.code(), Some(1));
    assert_eq!(stdout_trimmed(&o1), "ERR HDR 201 0 0");

    // Nonzero header pad -> ERR HDR 208 0 0 (exit 1)
    let mut b2 = orig.clone();
    b2[40] = 1;
    let p2 = tmp.path().join("bad_pad.slab");
    std::fs::write(&p2, &b2).unwrap();
    let o2 = run_cli(&["verify", p2.to_str().unwrap(), "--nonce", NONCE_HEX]);
    assert_eq!(o2.status.code(), Some(1));
    assert_eq!(stdout_trimmed(&o2), "ERR HDR 208 0 0");

    // Nonzero Zone-A tail gap -> ERR TLV 306 0 0 (exit 1)
    let mut b3 = orig.clone();
    let zlen = u32::from_le_bytes(b3[24..28].try_into().unwrap()) as usize;
    b3[zlen - 1] = 1;
    let p3 = tmp.path().join("bad_gap.slab");
    std::fs::write(&p3, &b3).unwrap();
    let o3 = run_cli(&["verify", p3.to_str().unwrap(), "--nonce", NONCE_HEX]);
    assert_eq!(o3.status.code(), Some(1));
    assert_eq!(stdout_trimmed(&o3), "ERR TLV 306 0 0");

    // File truncated below zone_a_len -> ERR HDR 205 0 0 (exit 1)
    let p4 = tmp.path().join("short_zone_a.slab");
    std::fs::write(&p4, &orig[..2048]).unwrap();
    let o4 = run_cli(&["verify", p4.to_str().unwrap(), "--nonce", NONCE_HEX]);
    assert_eq!(o4.status.code(), Some(1));
    assert_eq!(stdout_trimmed(&o4), "ERR HDR 205 0 0");
}

/// Build a minimal valid-framed slab whose single item has a 4200-deep Pi chain (hits BUDGET 803).
fn deep_stack_budget_slab() -> Vec<u8> {
    // Node 0: OP_NAT (0x19)
    // Nodes 1..=4200: OP_PI(NAT=31, loc(i-1))
    // Node 4201: OP_ZERO (0x1A)
    let mut frame = vec![0x19u8];
    let uleb = |mut v: u32, out: &mut Vec<u8>| loop {
        let b = (v & 0x7F) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    };
    for i in 1..=4200u32 {
        frame.push(0x04); // OP_PI
        uleb(31, &mut frame); // inline NAT
        uleb((i - 1) << 2, &mut frame);
    }
    frame.push(0x1A); // OP_ZERO
    let node_count = 4202u32;
    let type_root = 4200u32;
    let body_root = 4201u32;

    // TLV 6 (ITEM_TABLE, 64 B) at offset 128; TLV 7 (ITEM_DAG_ARENA) at offset 192
    let off6 = 128u32;
    let off7 = 192u32;
    let end = off7 as usize + frame.len();
    let zlen = ((end + 4095) & !4095).max(4096);
    let mut b = vec![0u8; zlen];
    b[0..8].copy_from_slice(&[0x53, 0x4C, 0x41, 0x42, 3, 1, 0, 0]);
    b[8..12].copy_from_slice(&0x301u32.to_le_bytes());
    b[24..28].copy_from_slice(&(zlen as u32).to_le_bytes());
    b[28..32].copy_from_slice(&1u32.to_le_bytes());
    b[32..34].copy_from_slice(&2u16.to_le_bytes());
    // dir 0: tag 6
    b[64..66].copy_from_slice(&6u16.to_le_bytes());
    b[66..68].copy_from_slice(&1u16.to_le_bytes());
    b[68..72].copy_from_slice(&off6.to_le_bytes());
    b[72..76].copy_from_slice(&64u32.to_le_bytes());
    // dir 1: tag 7
    b[80..82].copy_from_slice(&7u16.to_le_bytes());
    b[82..84].copy_from_slice(&1u16.to_le_bytes());
    b[84..88].copy_from_slice(&off7.to_le_bytes());
    b[88..92].copy_from_slice(&(frame.len() as u32).to_le_bytes());
    // ItemEntry at off6
    let m = off6 as usize;
    b[m + 28..m + 32].copy_from_slice(&(frame.len() as u32).to_le_bytes());
    b[m + 32..m + 36].copy_from_slice(&node_count.to_le_bytes());
    b[m + 36..m + 40].copy_from_slice(&type_root.to_le_bytes());
    b[m + 40..m + 44].copy_from_slice(&body_root.to_le_bytes());
    // DAG arena at off7
    b[off7 as usize..off7 as usize + frame.len()].copy_from_slice(&frame);
    b
}

#[test]
fn cli_budget_exit_2_err_budget_803() {
    let tmp = TmpDir::new("budget");
    let p = tmp.path().join("deep_stack.slab");
    std::fs::write(&p, deep_stack_budget_slab()).unwrap();
    let o = run_cli(&["verify", p.to_str().unwrap(), "--nonce", NONCE_HEX]);
    assert_eq!(o.status.code(), Some(2), "out={:?}", stdout_trimmed(&o));
    let line = stdout_trimmed(&o);
    let parts: Vec<&str> = line.split_whitespace().collect();
    assert_eq!(parts.len(), 5, "bad ERR line {line:?}");
    assert_eq!(
        (parts[0], parts[1], parts[2], parts[3]),
        ("ERR", "BUDGET", "803", "0")
    );
}

// =====================================================================================
// `inspect`, `cas-check`, `rollback` smoke tests
// =====================================================================================

#[test]
fn cli_inspect_smoke() {
    let g1 = golden_path("G001");
    let o = run_cli(&["inspect", g1.to_str().unwrap()]);
    assert_eq!(
        o.status.code(),
        Some(0),
        "inspect failed: {}",
        String::from_utf8_lossy(&o.stderr)
    );
    let out = stdout_trimmed(&o);
    assert!(!out.is_empty(), "inspect produced empty output");

    // inspect on a SilVM golden with --trace-vm
    let g48 = golden_path("G048");
    let o2 = run_cli(&["inspect", g48.to_str().unwrap(), "--trace-vm"]);
    assert_eq!(
        o2.status.code(),
        Some(0),
        "inspect --trace-vm failed: {}",
        String::from_utf8_lossy(&o2.stderr)
    );
}

#[test]
fn cli_cas_check_and_rollback_on_temp_dir() {
    let tmp = TmpDir::new("cas");
    let cas_str = tmp.path().to_str().unwrap();

    // Commit a golden slab and an ATLAS_EPOCH record (op=4, SLIR-v3 §9.2) via siv3_wire::Wal
    let bytes = std::fs::read(golden_path("G001")).unwrap();
    {
        let (mut wal, _) = siv3_wire::Wal::open(tmp.path()).expect("open fresh wal");
        wal.commit_slab(&bytes).expect("commit G001 slab");
        wal.append(4, &1u32.to_le_bytes())
            .expect("append ATLAS_EPOCH=1");
    }

    // `cas-check` on healthy CAS -> CLEAN, exit 0
    let o_clean = run_cli(&["cas-check", "--cas", cas_str]);
    assert_eq!(
        o_clean.status.code(),
        Some(0),
        "cas-check failed: out={:?} err={:?}",
        stdout_trimmed(&o_clean),
        String::from_utf8_lossy(&o_clean.stderr)
    );
    assert!(stdout_trimmed(&o_clean).ends_with("CLEAN"));

    // `rollback --epoch 999` (missing epoch) -> ERR ROLLBACK, exit 1
    let o_rb_miss = run_cli(&["rollback", "--cas", cas_str, "--epoch", "999"]);
    assert_eq!(o_rb_miss.status.code(), Some(1));
    assert!(stdout_trimmed(&o_rb_miss).starts_with("ERR ROLLBACK"));

    // `rollback --epoch 1` on healthy CAS with epoch 1 -> ROLLED_BACK, exit 0
    let o_rb = run_cli(&["rollback", "--cas", cas_str, "--epoch", "1"]);
    assert_eq!(
        o_rb.status.code(),
        Some(0),
        "rollback failed: out={:?} err={:?}",
        stdout_trimmed(&o_rb),
        String::from_utf8_lossy(&o_rb.stderr)
    );
    assert!(stdout_trimmed(&o_rb).starts_with("ROLLED_BACK"));

    // `cas-check` after rollback is still CLEAN
    let o_clean2 = run_cli(&["cas-check", "--cas", cas_str]);
    assert_eq!(o_clean2.status.code(), Some(0));
    assert!(stdout_trimmed(&o_clean2).ends_with("CLEAN"));

    // Corrupt a byte in the committed CAS shard -> `cas-check` reports DIRTY, exit 1
    let mut shard: Option<PathBuf> = None;
    for e1 in std::fs::read_dir(tmp.path()).unwrap().flatten() {
        if e1.path().is_dir() {
            for e2 in std::fs::read_dir(e1.path()).unwrap().flatten() {
                if e2.path().is_dir() {
                    for e3 in std::fs::read_dir(e2.path()).unwrap().flatten() {
                        if e3.path().extension().and_then(|s| s.to_str()) == Some("slab") {
                            shard = Some(e3.path());
                        }
                    }
                }
            }
        }
    }
    let shard = shard.expect("expected sharded .slab in CAS dir");
    let mut sb = std::fs::read(&shard).unwrap();
    sb[100] ^= 0xFF;
    std::fs::write(&shard, &sb).unwrap();

    let o_dirty = run_cli(&["cas-check", "--cas", cas_str]);
    assert_eq!(
        o_dirty.status.code(),
        Some(1),
        "expected DIRTY exit 1, got {:?}",
        stdout_trimmed(&o_dirty)
    );
    assert!(stdout_trimmed(&o_dirty).ends_with("DIRTY"));
}
