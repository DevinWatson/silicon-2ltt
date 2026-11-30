//! Independent spec-derived negative / edge-case tests for Checker B (`siv3-kernel`).
//! Written from `spec/SLIR-v3.md` and `spec/2LTT-SILICON-A.md` only.
mod support;
use support::*;

fn built() -> (Vec<u8>, Layout) {
    base().build()
}
fn patch(f: impl FnOnce(&mut Vec<u8>, &Layout)) -> Vec<u8> {
    let (mut b, l) = built();
    f(&mut b, &l);
    b
}
fn patch_slab(s: &Slab, f: impl FnOnce(&mut Vec<u8>, &Layout)) -> Vec<u8> {
    let (mut b, l) = s.build();
    f(&mut b, &l);
    b
}
/// One-node-bad slab: node 0 = Nat (type root), node 1 = hand-crafted bytes (body root).
fn bad_node(bytes: &[u8]) -> Vec<u8> {
    slab1(|d| {
        let t = d.leaf(OP_NAT);
        let b = d.raw(bytes);
        (t, b)
    })
    .bytes()
}
fn bad_node_ua(ua: u16, bytes: &[u8]) -> Vec<u8> {
    let mut d = Dag::new(&[]);
    let t = d.leaf(OP_NAT);
    let b = d.raw(bytes);
    Slab::new(vec![d.thm(ua, t, b)]).bytes()
}

// =====================================================================================
// HDR 201..208
// =====================================================================================

#[test]
fn hdr_base_slab_ok_and_receipt_matches_spec() {
    let s = base();
    let (b, l) = s.build();
    let r = ok(&b);
    let m = merkle_of(&b[..l.zone_a_len as usize]);
    assert_eq!(r.merkle, m);
    assert_eq!(r.items, 1);
    assert_eq!(r.vm_steps, 0);
    assert_eq!(r.info[0].cid, s.items[0].cid);
    assert_eq!(r.info[0].rank, 0);
    assert_eq!(r.info[0].node_count, 2);
    assert_eq!(r.info[0].kind, 0);
    assert_eq!(r.info[0].vm_summary, 0);
    assert_eq!(r.rn, ref_rn(&NONCE, 0, &m, &s.infos(&[])));
}

#[test]
fn hdr_201_bad_magic_every_byte() {
    for i in 0..8 {
        let b = patch(|b, _| b[i] ^= 1);
        err(&b, 201, 0, 0);
    }
}

#[test]
fn hdr_202_bad_proto() {
    for p in [0u32, 0x300, 0x302, 0x1_0301, 0xFFFF_FFFF] {
        let b = patch(|b, _| set32(b, 8, p));
        err(&b, 202, 0, 0);
    }
}

#[test]
fn hdr_203_nonzero_flags() {
    for f in [1u32, 0x8000_0000, 0x100] {
        let b = patch(|b, _| set32(b, 12, f));
        err(&b, 203, 0, 0);
    }
}

#[test]
fn hdr_204_unsupported_caps() {
    for c in [1u64, 2, 1 << 63] {
        let b = patch(|b, _| set64(b, 16, c));
        err(&b, 204, 0, 0);
    }
}

#[test]
fn hdr_205_bad_zone_a_len() {
    for z in [
        0u32,
        64,
        2048,
        4095,
        4097,
        6144,
        33_554_432 + 4096,
        0xFFFF_F000,
    ] {
        let b = patch(|b, _| set32(b, 24, z));
        err(&b, 205, 0, 0);
    }
}

#[test]
fn hdr_205_file_shorter_than_zone_a_len() {
    // zone_a_len = 8192 (valid, aligned) but the file only has 4096 bytes.
    let b = patch(|b, _| set32(b, 24, 8192));
    err(&b, 205, 0, 0);
    // truncating a valid slab by one byte
    let (mut b2, _) = built();
    b2.pop();
    err(&b2, 205, 0, 0);
}

#[test]
fn hdr_zone_a_len_larger_with_zero_tail_is_ok() {
    let (mut b, _) = built();
    set32(&mut b, 24, 8192);
    b.resize(8192, 0);
    let r = ok(&b);
    assert_eq!(r.merkle, merkle_of(&b));
}

#[test]
#[cfg_attr(miri, ignore = "32 MiB slab hashing is slow under Miri")]
fn hdr_zone_a_len_max_32mib_ok() {
    let (mut b, _) = built();
    set32(&mut b, 24, 33_554_432);
    b.resize(33_554_432, 0);
    let r = ok(&b);
    assert_eq!(r.merkle, merkle_of(&b));
}

#[test]
fn hdr_206_bad_item_count() {
    for c in [0u32, 1_048_577, u32::MAX] {
        let b = patch(|b, _| set32(b, 28, c));
        err(&b, 206, 0, 0);
    }
}

#[test]
fn hdr_207_bad_tlv_count() {
    for c in [0u16, 65, 0xFFFF] {
        let b = patch(|b, _| set16(b, 32, c));
        err(&b, 207, 0, 0);
    }
}

#[test]
fn hdr_208_nonzero_pad() {
    for i in [34usize, 35, 40, 50, 63] {
        let b = patch(|b, _| b[i] = 1);
        err(&b, 208, 0, 0);
    }
}

#[test]
fn hdr_precedence_chain() {
    // each pair: lower-numbered fault wins over the next one
    let mut b = patch(|b, _| b[0] ^= 1);
    set32(&mut b, 8, 5);
    err(&b, 201, 0, 0);
    let mut b = patch(|b, _| set32(b, 8, 5));
    set32(&mut b, 12, 1);
    err(&b, 202, 0, 0);
    let mut b = patch(|b, _| set32(b, 12, 1));
    set64(&mut b, 16, 1);
    err(&b, 203, 0, 0);
    let mut b = patch(|b, _| set64(b, 16, 1));
    set32(&mut b, 24, 17);
    err(&b, 204, 0, 0);
    let mut b = patch(|b, _| set32(b, 24, 17));
    set32(&mut b, 28, 0);
    err(&b, 205, 0, 0);
    let mut b = patch(|b, _| set32(b, 28, 0));
    set16(&mut b, 32, 0);
    err(&b, 206, 0, 0);
    let mut b = patch(|b, _| set16(b, 32, 0));
    b[40] = 1;
    err(&b, 207, 0, 0);
}

#[test]
fn hdr_fault_precedes_tlv_fault() {
    let mut b = patch(|b, l| set16(b, l.dir(0) + 2, 0)); // TLV 302
    b[0] ^= 1;
    err(&b, 201, 0, 0);
}

#[test]
fn io_103_file_shorter_than_64() {
    err(&[0u8; 10], 103, 0, 0);
    err(&[], 103, 0, 0);
    let (b, _) = built();
    err(&b[..63], 103, 0, 0);
}

#[test]
fn zone_b_bytes_are_ignored() {
    let s = base();
    let (b, l) = s.build();
    let r0 = ok(&b);
    let mut b2 = b.clone();
    b2.extend_from_slice(b"SZB3");
    b2.extend((0..300u32).map(|i| (i * 7 + 3) as u8));
    let r1 = ok(&b2);
    assert_eq!((r0.rn, r0.merkle), (r1.rn, r1.merkle));
    let mut b3 = b2.clone();
    let n = b3.len();
    b3[l.zone_a_len as usize + 10] ^= 0xFF;
    b3[n - 1] ^= 0x55;
    let r2 = ok(&b3);
    assert_eq!(r0.rn, r2.rn);
    // garbage that does not even look like a Zone-B header is still ignored
    let mut b4 = b.clone();
    b4.extend(vec![0xFFu8; 5000]);
    assert_eq!(ok(&b4).rn, r0.rn);
}

#[test]
fn nonce_changes_rn_but_not_merkle() {
    let s = base();
    let (b, l) = s.build();
    let m = merkle_of(&b[..l.zone_a_len as usize]);
    let r0 = run(&b, NONCE).unwrap();
    let mut n2 = NONCE;
    n2[15] ^= 1;
    let r1 = run(&b, n2).unwrap();
    assert_eq!(r0.merkle, r1.merkle);
    assert_ne!(r0.rn, r1.rn);
    assert_eq!(r1.rn, ref_rn(&n2, 0, &m, &s.infos(&[])));
    let zero = [0u8; 16];
    assert_eq!(
        run(&b, zero).unwrap().rn,
        ref_rn(&zero, 0, &m, &s.infos(&[]))
    );
}

// =====================================================================================
// TLV 301..311
// =====================================================================================

#[test]
fn tlv_302_bad_flags_and_pad() {
    let b = patch(|b, l| set16(b, l.dir(1) + 2, 0));
    err(&b, 302, 1, 0);
    let b = patch(|b, l| set16(b, l.dir(0) + 2, 2));
    err(&b, 302, 0, 0);
    let b = patch(|b, l| set16(b, l.dir(1) + 2, 0x8001));
    err(&b, 302, 1, 0);
    let b = patch(|b, l| set32(b, l.dir(0) + 12, 1));
    err(&b, 302, 0, 0);
}

#[test]
fn tlv_303_unknown_tag() {
    let b = patch(|b, l| set16(b, l.dir(1), 8));
    err(&b, 303, 1, 8);
    let b = patch(|b, l| set16(b, l.dir(0), 0));
    err(&b, 303, 0, 0);
    let b = patch(|b, l| set16(b, l.dir(1), 0xB001));
    err(&b, 303, 1, 0xB001);
}

#[test]
fn tlv_304_duplicate_or_descending_tag() {
    let b = patch(|b, l| set16(b, l.dir(1), 6));
    err(&b, 304, 1, 6);
    let b = patch(|b, l| {
        set16(b, l.dir(0), 7);
        set16(b, l.dir(1), 6);
    });
    err(&b, 304, 1, 6);
}

#[test]
fn tlv_305_alignment_overlap_bounds() {
    let b = patch(|b, l| set32(b, l.dir(1) + 4, l.off(7) as u32 + 1));
    err(&b, 305, 1, 0);
    let b = patch(|b, l| set32(b, l.dir(1) + 4, l.off(6) as u32)); // overlap
    err(&b, 305, 1, 0);
    let b = patch(|b, l| set32(b, l.dir(1) + 8, 0x7FFF_FFFF)); // beyond zone A
    err(&b, 305, 1, 0);
    let b = patch(|b, l| {
        set32(b, l.dir(1) + 4, 0xFFFF_FFC0);
        set32(b, l.dir(1) + 8, 0x100); // u32 wrap would look in-bounds
    });
    err(&b, 305, 1, 0);
    let b = patch(|b, l| set32(b, l.dir(0) + 4, 64)); // inside the directory
    err(&b, 305, 0, 0);
    let b = patch(|b, l| set32(b, l.dir(0) + 4, l.off(6) as u32 + 8)); // unaligned
    err(&b, 305, 0, 0);
}

#[test]
fn tlv_306_nonzero_gaps() {
    // gap between the directory and the first payload
    let b = patch(|b, _| b[64 + 32 + 4] = 1);
    err(&b, 306, 0, 0);
    // tail of zone A
    let b = patch(|b, l| b[l.zone_a_len as usize - 1] = 1);
    err(&b, 306, 0, 0);
    // gap between two payloads (word slices of 24 bytes then the item table)
    let mut s = base();
    s.words = vec![1, 2, 3];
    let b = patch_slab(&s, |b, l| b[l.off(5) + 24 + 3] = 1);
    err(&b, 306, 0, 0);
    // a non-multiple-of-64 payload leaves a tail gap before the next tag as well
    let b = patch_slab(&s, |b, l| b[l.off(5) + 63] = 1);
    err(&b, 306, 0, 0);
}

#[test]
fn tlv_307_missing_required() {
    let mut s = base();
    s.drop_tags = vec![6];
    err(&s.bytes(), 307, 0, 0);
    let mut s = base();
    s.drop_tags = vec![7];
    err(&s.bytes(), 307, 0, 0);
    let mut s = imp_slab();
    s.drop_tags = vec![4];
    err(&s.bytes(), 307, 0, 0);
}

#[test]
fn tlv_308_bad_table_len() {
    // import table with nonzero header pad
    let s = imp_slab();
    let b = patch_slab(&s, |b, l| set32(b, l.off(1) + 4, 1));
    let (_, l) = s.build();
    err(&b, 308, l.idx(1) as u32, 0);
    // import table len mismatch (extra 64 bytes still inside zone A)
    let mut b2 = s.bytes();
    set32(&mut b2, l.dir(l.idx(1)) + 8, l.len(1) as u32 + 64);
    // may collide with the next payload -> either 305 (overlap) or 308; table len is the point
    let r = run(&b2, NONCE).unwrap_err();
    assert!(r.code == 305 || r.code == 308, "got {r:?}");
    // word slices len not a multiple of 8
    let mut s2 = base();
    s2.words = vec![1, 2];
    let (mut b3, l3) = s2.build();
    set32(&mut b3, l3.dir(l3.idx(5)) + 8, 12);
    err(&b3, 308, l3.idx(5) as u32, 0);
    // item table length != 64 * item_count
    let (mut b4, l4) = built();
    set32(&mut b4, 28, 2);
    err(&b4, 308, l4.idx(6) as u32, 0);
    // import cuts table with count 0 but wrong len
    let mut s5 = base();
    s5.extra.push((2, 1, vec![0u8; 16]));
    let (b5, l5) = s5.build();
    err(&b5, 308, l5.idx(2) as u32, 0);
    // export cuts table len 8 with count 1
    let mut s6 = base();
    let mut p = 1u32.to_le_bytes().to_vec();
    p.extend([0u8; 4]);
    s6.extra.push((3, 1, p));
    let (b6, l6) = s6.build();
    err(&b6, 308, l6.idx(3) as u32, 0);
}

#[test]
fn tlv_309_cuts_nonempty() {
    let mut s = base();
    let mut p = 1u32.to_le_bytes().to_vec();
    p.extend(vec![0u8; 4 + 128]);
    s.extra.push((2, 1, p));
    err(&s.bytes(), 309, 0, 0);
    let mut s = base();
    let mut p = 1u32.to_le_bytes().to_vec();
    p.extend(vec![0u8; 4 + 64]);
    s.extra.push((3, 1, p));
    err(&s.bytes(), 309, 0, 0);
}

#[test]
fn tlv_empty_cut_tables_are_accepted() {
    let mut s = base();
    s.extra.push((2, 1, vec![0u8; 8]));
    s.extra.push((3, 1, vec![0u8; 8]));
    ok(&s.bytes());
    // present-but-empty import AST arena without imports is allowed
    let mut s = base();
    s.extra.push((4, 1, vec![]));
    ok(&s.bytes());
    // empty word-slice arena
    let mut s = base();
    s.force_words = true;
    ok(&s.bytes());
}

fn item_field(off: usize, f: impl Fn(&mut Vec<u8>, usize)) -> Vec<u8> {
    patch(|b, l| f(b, l.item_entry(0) + off))
}

#[test]
fn tlv_310_bad_item_entry_fields() {
    let cases: Vec<(&str, Vec<u8>)> = vec![
        ("kind_flags bit2", item_field(0, |b, o| set32(b, o, 4))),
        ("kind_flags 2", item_field(0, |b, o| set32(b, o, 2))),
        ("kind_flags 3", item_field(0, |b, o| set32(b, o, 3))),
        ("kind_flags high", item_field(0, |b, o| set32(b, o, 0x100))),
        ("univ_arity 65", item_field(4, |b, o| set16(b, o, 65))),
        ("pad0", item_field(6, |b, o| set16(b, o, 1))),
        ("caps", item_field(8, |b, o| set64(b, o, 1))),
        ("axiom_mask", item_field(16, |b, o| set64(b, o, 1))),
        ("dag_off", item_field(24, |b, o| set32(b, o, 1))),
        ("dag_len 0", item_field(28, |b, o| set32(b, o, 0))),
        (
            "dag_len +1 (final end != arena len)",
            item_field(28, |b, o| {
                let v = get32(b, o);
                set32(b, o, v + 1)
            }),
        ),
        ("node_count 0", item_field(32, |b, o| set32(b, o, 0))),
        (
            "node_count 2^24+1",
            item_field(32, |b, o| set32(b, o, (1 << 24) + 1)),
        ),
        (
            "type_root == node_count",
            item_field(36, |b, o| set32(b, o, 2)),
        ),
        (
            "body_root == node_count",
            item_field(40, |b, o| set32(b, o, 2)),
        ),
        (
            "body_root huge",
            item_field(40, |b, o| set32(b, o, u32::MAX)),
        ),
        ("reserved first", item_field(44, |b, o| b[o] = 1)),
        ("reserved last", item_field(63, |b, o| b[o] = 1)),
    ];
    for (name, b) in cases {
        match run(&b, NONCE) {
            Err(e) => assert_eq!((e.code, e.item, e.node), (310, 0, 0), "{name}: {e:?}"),
            Ok(_) => panic!("{name}: accepted"),
        }
    }
}

#[test]
fn tlv_310_second_item_reports_its_index() {
    let s = Slab::new(vec![nat_zero(), nat_zero()]);
    let b = patch_slab(&s, |b, l| {
        let o = l.item_entry(1) + 24;
        let v = get32(b, o);
        set32(b, o, v + 1); // non-contiguous dag_off
    });
    err(&b, 310, 1, 0);
}

#[test]
fn tlv_311_slab_node_limit() {
    // item 0 has 2^24 nodes, item 1 has 1 node -> sum = 2^24 + 1 > MAX_SLAB_NODES (2^24)
    // Note: keep item 1's type_root and body_root < node_count (0 < 1) so it passes 310!
    let s = Slab::new(vec![nat_zero(), nat_zero()]);
    let b = patch_slab(&s, |b, l| {
        set32(b, l.item_entry(0) + 32, 1 << 24);
        set32(b, l.item_entry(1) + 32, 1);
        set32(b, l.item_entry(1) + 36, 0);
        set32(b, l.item_entry(1) + 40, 0);
    });
    err(&b, 311, 0, 0);
    // exactly 2^24 in total is not a Stage-3 error (fails later, not with 311)
    let b = patch_slab(&s, |b, l| {
        set32(b, l.item_entry(0) + 32, (1 << 24) - 1);
        set32(b, l.item_entry(1) + 32, 1);
        set32(b, l.item_entry(1) + 36, 0);
        set32(b, l.item_entry(1) + 40, 0);
    });
    let e = run(&b, NONCE).unwrap_err();
    assert_ne!(e.code, 311);
}

#[test]
#[cfg_attr(miri, ignore = "4.2 MiB import table allocation is slow under Miri")]
fn tlv_311_import_sig_count_over_65536() {
    let mut s = base();
    let mut p = 65_537u32.to_le_bytes().to_vec();
    p.extend([0u8; 4]);
    p.extend(vec![0u8; 64 * 65_537]);
    s.extra.push((1, 1, p));
    s.extra.push((4, 1, vec![]));
    err(&s.bytes(), 311, 0, 0);
}

#[test]
fn tlv_precedence_orders() {
    // 302 in entry 0 beats 303 in entry 1
    let b = patch(|b, l| {
        set16(b, l.dir(0) + 2, 0);
        set16(b, l.dir(1), 9);
    });
    err(&b, 302, 0, 0);
    // entries are scanned in order: 303 at entry 0 beats 302 at entry 1
    let b = patch(|b, l| {
        set16(b, l.dir(0), 9);
        set16(b, l.dir(1) + 2, 0);
    });
    err(&b, 303, 0, 9);
    // 305 at entry 0 beats 302 at entry 1
    let b = patch(|b, l| {
        set32(b, l.dir(0) + 4, 64);
        set16(b, l.dir(1) + 2, 0);
    });
    err(&b, 305, 0, 0);
    // within one entry: 304 before 305
    let b = patch(|b, l| {
        set16(b, l.dir(1), 6);
        set32(b, l.dir(1) + 4, l.off(7) as u32 + 1);
    });
    err(&b, 304, 1, 6);
    // 306 (gap) beats 307 (missing required): drop tag 7 and dirty the tail
    let mut s = base();
    s.drop_tags = vec![7];
    let b = patch_slab(&s, |b, l| b[l.zone_a_len as usize - 1] = 1);
    err(&b, 306, 0, 0);
    // 308 beats 309 beats 310
    let mut s = base();
    let mut p = 1u32.to_le_bytes().to_vec();
    p.extend(vec![0u8; 4 + 64]); // count 1 but len 72 (should be 136)
    s.extra.push((2, 1, p));
    let (b, l) = s.build();
    err(&b, 308, l.idx(2) as u32, 0);
    // 309 beats 310
    let mut s = base();
    let mut p = 1u32.to_le_bytes().to_vec();
    p.extend(vec![0u8; 4 + 128]);
    s.extra.push((2, 1, p));
    let b = patch_slab(&s, |b, l| set32(b, l.item_entry(0), 7));
    err(&b, 309, 0, 0);
    // 310 beats 311
    let b = patch(|b, l| {
        set32(b, l.item_entry(0) + 32, (1 << 24) + 1);
    });
    err(&b, 310, 0, 0);
}

#[test]
fn tlv_301_is_unreachable_note() {
    // dir_end <= 64 + 16*64 = 1088 < MIN_ZONE_A_LEN: ERR TLV 301 is unreachable once HDR is valid.
    assert!(64 + 16 * 64 < 4096);
}

// =====================================================================================
// IMPORT 401..408
// =====================================================================================

/// Import 0: `THM` import of type `Nat`; item refers to it through `OP_CONST`.
fn thm_imp0() -> Imp {
    let mut d = Dag::new(&[]);
    let t = d.leaf(OP_NAT);
    d.thm_imp(0, t)
}
fn def_imp_nat0() -> Imp {
    let mut d = Dag::new(&[]);
    let t = d.leaf(OP_NAT);
    let b = d.leaf(OP_ZERO);
    d.def_imp(0, t, b)
}
fn item_using_const(imps: &[Imp]) -> Item {
    let mut d = Dag::new(&metas(imps));
    let t = d.leaf(OP_NAT);
    let b = d.konst(0, &[]);
    d.thm(0, t, b)
}
fn imp_slab() -> Slab {
    let imps = vec![thm_imp0()];
    let m = item_using_const(&imps);
    Slab::with_imports(imps, vec![m])
}
fn def_slab() -> Slab {
    let imps = vec![def_imp_nat0()];
    let m = item_using_const(&imps);
    Slab::with_imports(imps, vec![m])
}

#[test]
fn imp_ok_thm_import_rank_plus_one() {
    let s = imp_slab();
    let b = s.bytes();
    let r = ok(&b);
    assert_eq!(r.info[0].rank, 1);
    assert_eq!(r.info[0].cid, s.items[0].cid);
}

#[test]
fn imp_ok_def_import_rank_unchanged_and_prelude_hint() {
    let mut s = def_slab();
    let r = ok(&s.bytes());
    assert_eq!(r.info[0].rank, 0);
    s.imports[0].kind_flags |= 0x4; // KIND_FLAG_PRELUDE_TIER0 accepted and ignored
    ok(&s.bytes());
}

#[test]
fn imp_ok_rank_follows_declared_max_rank() {
    let mut s = imp_slab();
    s.imports[0].max_rank = 7;
    s.items[0].rank = 8;
    let r = ok(&s.bytes());
    assert_eq!(r.info[0].rank, 8);
    let mut s = def_slab();
    s.imports[0].max_rank = 5;
    s.items[0].rank = 5;
    assert_eq!(ok(&s.bytes()).info[0].rank, 5);
}

fn imp_field(off: usize, f: impl Fn(&mut Vec<u8>, usize)) -> Vec<u8> {
    let s = imp_slab();
    patch_slab(&s, |b, l| f(b, l.imp_entry(0) + off))
}

#[test]
fn imp_401_bad_kind_flags_and_arity() {
    for kf in [2u16, 3, 0x8, 0x10, 0x8000, 0xFFF8] {
        err(&imp_field(54, |b, o| set16(b, o, kf)), 401, 0, 0);
    }
    err(&imp_field(52, |b, o| set16(b, o, 65)), 401, 0, 0);
}

#[test]
fn imp_402_unsupported_caps_axiom() {
    err(&imp_field(32, |b, o| set64(b, o, 1)), 402, 0, 0);
    err(&imp_field(40, |b, o| set64(b, o, 1)), 402, 0, 0);
    err(&imp_field(40, |b, o| set64(b, o, 1 << 63)), 402, 0, 0);
}

#[test]
fn imp_403_ast_slice_bounds() {
    err(&imp_field(56, |b, o| set32(b, o, 1)), 403, 0, 0);
    err(
        &imp_field(60, |b, o| {
            let v = get32(b, o);
            set32(b, o, v + 1)
        }),
        403,
        0,
        0,
    );
    err(
        &imp_field(60, |b, o| {
            let v = get32(b, o);
            set32(b, o, v - 1)
        }),
        403,
        0,
        0,
    );
    err(&imp_field(60, |b, o| set32(b, o, 0x7FFF_FFFF)), 403, 0, 0);
    // second import: non-contiguous offset
    let imps = vec![thm_imp0(), thm_imp0()];
    let m = item_using_const(&imps);
    let s = Slab::with_imports(imps, vec![m]);
    let b = patch_slab(&s, |b, l| {
        let o = l.imp_entry(1) + 56;
        let v = get32(b, o);
        set32(b, o, v + 1)
    });
    err(&b, 403, 1, 0);
}

fn imp_with_ast(f: impl FnOnce(&mut Imp)) -> Vec<u8> {
    let mut s = imp_slab();
    f(&mut s.imports[0]);
    s.bytes()
}

#[test]
fn imp_404_decode_errors() {
    // declared node_count larger than the nodes present: truncated
    err(&imp_with_ast(|i| i.ast[0] = 2), 404, 0, 1);
    // trailing byte inside the slice
    errc(&imp_with_ast(|i| i.ast.push(0)), 404, 0);
    // type_root out of range
    errc(&imp_with_ast(|i| i.ast[4] = 1), 404, 0);
    // node_count 0
    errc(&imp_with_ast(|i| i.ast[0] = 0), 404, 0);
    // unknown opcode in the slice
    errc(&imp_with_ast(|i| *i.ast.last_mut().unwrap() = 0x00), 404, 0);
}

#[test]
fn imp_404_dead_unbound_forward_and_self_import() {
    // dead node
    let mut d = Dag::new(&[]);
    let t = d.leaf(OP_NAT);
    d.leaf(OP_ZERO);
    let i = d.thm_imp(0, t);
    let m = item_using_const(std::slice::from_ref(&thm_imp0()));
    errc(&Slab::with_imports(vec![i], vec![m]).bytes(), 404, 0);
    // unbound variable at the root of the type
    let mut d = Dag::new(&[]);
    let v = d.var(0);
    let i = d.thm_imp(0, v);
    let m = item_using_const(std::slice::from_ref(&thm_imp0()));
    errc(&Slab::with_imports(vec![i], vec![m]).bytes(), 404, 0);
    // forward local ref
    let mut d = Dag::new(&[]);
    let t = d.raw(&[OP_FST, 0]);
    let i = d.thm_imp(0, t);
    let m = item_using_const(std::slice::from_ref(&thm_imp0()));
    errc(&Slab::with_imports(vec![i], vec![m]).bytes(), 404, 0);
    // import 0 refers to import slot 0 (imp_ref must be < own index)
    let fake = ImpMeta {
        cid: [7; 32],
        kind: 0,
        max_rank: 0,
        ua: 0,
    };
    let mut d = Dag::new(&[fake]);
    let c = d.konst(0, &[]);
    let i = d.thm_imp(0, c);
    let m = item_using_const(std::slice::from_ref(&thm_imp0()));
    errc(&Slab::with_imports(vec![i], vec![m]).bytes(), 404, 0);
    // second import referring to slot 1 (itself)
    let i0 = thm_imp0();
    let mut d = Dag::new(&[i0.meta(), i0.meta()]);
    let c = d.konst(1, &[]);
    let i1 = d.thm_imp(0, c);
    let m = item_using_const(std::slice::from_ref(&i0));
    errc(&Slab::with_imports(vec![i0, i1], vec![m]).bytes(), 404, 1);
}

#[test]
fn imp_404_combined_node_limit() {
    // item node counts sum to exactly 2^24 (legal in Stage 3); the import's nodes push it over.
    let b = patch_slab(&imp_slab(), |b, l| set32(b, l.item_entry(0) + 32, 1 << 24));
    errc(&b, 404, 0);
}

#[test]
fn imp_406_rank_violation() {
    // import 1 (DEF) refers to THM import 0 whose max_rank is u32::MAX: lower bound overflows
    let mut i0 = thm_imp0();
    i0.max_rank = u32::MAX;
    let mut d = Dag::new(&[i0.meta()]);
    let t = d.leaf(OP_NAT);
    let b = d.konst(0, &[]);
    let mut i1 = d.def_imp(0, t, b);
    i1.max_rank = 0;
    let m = item_using_const(std::slice::from_ref(&i1));
    let s = Slab::with_imports(vec![i0.clone(), i1.clone()], vec![m]);
    err(&s.bytes(), 406, 1, 0);
    // declared max_rank below the dependency lower bound
    let i0 = thm_imp0();
    let mut d = Dag::new(&[i0.meta()]);
    let t = d.leaf(OP_NAT);
    let b = d.konst(0, &[]);
    let mut i1 = d.def_imp(0, t, b);
    assert_eq!(i1.max_rank, 1);
    i1.max_rank = 0;
    let m = item_using_const(std::slice::from_ref(&i0));
    err(
        &Slab::with_imports(vec![i0, i1], vec![m]).bytes(),
        406,
        1,
        0,
    );
}

#[test]
fn imp_407_cid_mismatch() {
    for k in [0usize, 5, 31] {
        err(&imp_field(k, |b, o| b[o] ^= 1), 407, 0, 0);
    }
    // a wrong type hash inside a DEF cid is also a mismatch
    let b = patch_slab(&def_slab(), |b, l| b[l.imp_entry(0) + 17] ^= 0x80);
    err(&b, 407, 0, 0);
}

#[test]
fn imp_408_ill_typed() {
    // type_root is a term of Nat, not a type
    let mut d = Dag::new(&[]);
    let z = d.leaf(OP_ZERO);
    let i = d.thm_imp(0, z);
    let m = item_using_const(std::slice::from_ref(&thm_imp0()));
    errc(&Slab::with_imports(vec![i], vec![m]).bytes(), 408, 0);
    // DEF body of the wrong type
    let mut d = Dag::new(&[]);
    let t = d.leaf(OP_NAT);
    let b = d.leaf(OP_TRUE);
    let i = d.def_imp(0, t, b);
    let m = item_using_const(std::slice::from_ref(&thm_imp0()));
    errc(&Slab::with_imports(vec![i], vec![m]).bytes(), 408, 0);
    // universe overflow inside an import is also reported as 408
    let mut d = Dag::new(&[]);
    let t = d.sort(0, &lc(65534));
    let i = d.thm_imp(0, t);
    let m = item_using_const(std::slice::from_ref(&thm_imp0()));
    errc(&Slab::with_imports(vec![i], vec![m]).bytes(), 408, 0);
}

#[test]
#[cfg_attr(miri, ignore = "5000-deep recursion is slow under Miri")]
fn imp_budget_inside_import_propagates_as_800s() {
    let i0 = thm_imp0();
    let mut d = Dag::new(&[]);
    let mut prev = d.leaf(OP_NAT);
    for _ in 0..5000 {
        prev = d.pi(NAT, prev);
    }
    let i1 = d.thm_imp(0, prev);
    let m = item_using_const(std::slice::from_ref(&i0));
    let s = Slab::with_imports(vec![i0, i1], vec![m]);
    let e = run(&s.bytes(), NONCE).unwrap_err();
    assert_eq!((e.code, e.item, e.exit()), (803, 1, 2), "{e:?}");
}

#[test]
fn imp_stage_precedence() {
    // IMPORT error beats a DAG error in a item
    let mut s = imp_slab();
    s.imports[0].cid[0] ^= 1;
    let mut d = Dag::new(&metas(&s.imports));
    let t = d.leaf(OP_NAT);
    let b = d.raw(&[OP_FST, 0]); // DAG 506
    s.items[0] = d.thm(0, t, b);
    err(&s.bytes(), 407, 0, 0);
    // TLV error beats IMPORT error
    let s = imp_slab();
    let b = patch_slab(&s, |b, l| {
        b[l.imp_entry(0)] ^= 1;
        b[l.zone_a_len as usize - 1] = 1;
    });
    err(&b, 306, 0, 0);
    // 401 beats 402 on the same entry
    let b = imp_field(54, |b, o| {
        set16(b, o, 2);
        set64(b, o - 22, 1);
    });
    err(&b, 401, 0, 0);
}

// =====================================================================================
// DAG 501..515
// =====================================================================================

#[test]
fn dag_501_truncated() {
    // OP_PI needs 2 children, give 0
    err(&bad_node(&[OP_PI]), 501, 0, 1);
    // OP_PI with 1 child only
    err(&bad_node(&[OP_PI, NAT as u8]), 501, 0, 1);
    // truncated ULEB128 (continuation bit set at EOF)
    err(&bad_node(&[OP_VAR, 0x80]), 501, 0, 1);
    // truncated OP_W64_LIT (needs 8 bytes, give 4)
    err(&bad_node(&[OP_W64_LIT, 1, 2, 3, 4]), 501, 0, 1);
    // truncated OP_SORT (missing level)
    err(&bad_node(&[OP_SORT, 0]), 501, 0, 1);
    // frame shorter than node_count
    let b = patch(|b, l| set32(b, l.item_entry(0) + 32, 3));
    err(&b, 501, 0, 2);
}

#[test]
fn dag_502_trailing_bytes() {
    let mut s = base();
    s.items[0].frame.push(OP_NAT); // extra byte after 2 nodes
    errc(&s.bytes(), 502, 0);
}

#[test]
fn dag_503_uleb_overlong() {
    // OP_VAR(0) encoded as 2-byte non-minimal [0x80, 0x00]
    err(&bad_node(&[OP_VAR, 0x80, 0x00]), 503, 0, 1);
    // OP_PI with non-minimal TermRef child [0x87, 0x00]
    err(&bad_node(&[OP_PI, 0x87, 0x00, NAT as u8]), 503, 0, 1);
    // non-minimal level c_eff
    err(&bad_node(&[OP_SORT, 0, 0x80, 0x00, 0]), 503, 0, 1);
}

#[test]
fn dag_504_uleb_overflow() {
    // 5-byte ULEB128 with b4 = 0x10 (overflows u32)
    err(
        &bad_node(&[OP_VAR, 0x80, 0x80, 0x80, 0x80, 0x10]),
        504,
        0,
        1,
    );
    // 6-byte ULEB128 (> 5 bytes)
    err(
        &bad_node(&[OP_VAR, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
        504,
        0,
        1,
    );
    // overflow in TermRef child
    err(
        &bad_node(&[OP_SUCC, 0x81, 0x80, 0x80, 0x80, 0x10]),
        504,
        0,
        1,
    );
}

#[test]
fn dag_505_unknown_opcode_stage_vmreg() {
    for op in [
        0x00u8, 0x0E, 0x0F, 0x10, 0x1D, 0x1E, 0x1F, 0x23, 0x27, 0x2F, 0x71, 0x80, 0xFF,
    ] {
        err(&bad_node(&[op]), 505, 0, 1);
    }
    // OP_SORT with stage >= 2
    err(&bad_node(&[OP_SORT, 2, 0, 0]), 505, 0, 1);
    err(&bad_node(&[OP_SORT, 255, 0, 0]), 505, 0, 1);
    // OP_IW with stage >= 2
    err(
        &bad_node(&[
            OP_IW, 2, NAT as u8, NAT as u8, NAT as u8, NAT as u8, NAT as u8, NAT as u8, NAT as u8,
            NAT as u8,
        ]),
        505,
        0,
        1,
    );
    // OP_VM_REG with reg_idx >= 16
    err(&bad_node(&[OP_VM_REG, 16, NAT as u8]), 505, 0, 1);
    err(&bad_node(&[OP_VM_REG, 255, NAT as u8]), 505, 0, 1);
}

#[test]
fn dag_506_bad_local_ref() {
    // node 1 references node 1 (self-loop, not < cur_node_idx)
    err(&bad_node(&[OP_SUCC, loc(1) as u8]), 506, 0, 1);
    // node 1 references node 2 (forward ref)
    let b = slab1(|d| {
        let t = d.leaf(OP_NAT);
        let b = d.raw(&[OP_SUCC, loc(2) as u8]);
        let _c = d.leaf(OP_ZERO);
        (t, b)
    })
    .bytes();
    err(&b, 506, 0, 1);
    // node 0 references node 0
    let b = slab1(|d| {
        let n0 = d.raw(&[OP_SUCC, loc(0) as u8]);
        (n0, n0)
    })
    .bytes();
    err(&b, 506, 0, 0);
}

#[test]
fn dag_507_bad_import_ref() {
    // 01-inline import ref with 0 imports
    err(&bad_node(&[OP_SUCC, imp(0) as u8]), 507, 0, 1);
    // OP_CONST out-of-range import index
    err(&bad_node(&[OP_CONST, 0, 0]), 507, 0, 1);
    // 01-inline referencing a polymorphic import (univ_arity == 1 != 0)
    let mut d = Dag::new(&[]);
    let s0 = d.sort(0, &lp(0, 0));
    let i0 = d.thm_imp(1, s0);
    let mut m = Dag::new(&[i0.meta()]);
    let t = m.leaf(OP_NAT);
    let b = m.raw(&[OP_SUCC, imp(0) as u8]);
    let s = Slab::with_imports(vec![i0.clone()], vec![m.thm(0, t, b)]);
    err(&s.bytes(), 507, 0, 1);
    // OP_CONST with wrong level arity (0 instead of 1, or 2 instead of 1)
    let mut m = Dag::new(&[i0.meta()]);
    let t = m.leaf(OP_NAT);
    let b = m.raw(&[OP_CONST, 0, 0]);
    err(
        &Slab::with_imports(vec![i0.clone()], vec![m.thm(0, t, b)]).bytes(),
        507,
        0,
        1,
    );
    let mut m = Dag::new(&[i0.meta()]);
    let t = m.leaf(OP_NAT);
    let b = m.raw(&[OP_CONST, 0, 2, 0, 0, 0, 0]);
    err(
        &Slab::with_imports(vec![i0], vec![m.thm(0, t, b)]).bytes(),
        507,
        0,
        1,
    );
}

#[test]
fn dag_508_cut_ref_unsupported() {
    // tag 0b10 (raw = 2)
    err(&bad_node(&[OP_SUCC, 2]), 508, 0, 1);
    // tag 0b10 with non-zero payload (raw = (5 << 2) | 2 = 22)
    err(&bad_node(&[OP_SUCC, 22]), 508, 0, 1);
}

#[test]
fn dag_509_bad_inline_and_op_var_oob() {
    // 11-inline val = 0 (raw = 3)
    err(&bad_node(&[OP_SUCC, 3]), 509, 0, 1);
    // 11-inline val = 12 (raw = (12<<2)|3 = 51)
    err(&bad_node(&[OP_SUCC, 51]), 509, 0, 1);
    // 11-inline val = 255
    let mut bytes = vec![OP_SUCC];
    bytes.extend(uleb((255 << 2) | 3));
    err(&bad_node(&bytes), 509, 0, 1);
    // 11-inline val = 256 + 65536 = 65792 (db_idx == 65536)
    let mut bytes = vec![OP_SUCC];
    bytes.extend(uleb((65792 << 2) | 3));
    err(&bad_node(&bytes), 509, 0, 1);
    // OP_VAR with db_idx == 65536
    let mut bytes = vec![OP_VAR];
    bytes.extend(uleb(65536));
    err(&bad_node(&bytes), 509, 0, 1);
    // OP_VAR with db_idx == u32::MAX
    let mut bytes = vec![OP_VAR];
    bytes.extend(uleb(u32::MAX));
    err(&bad_node(&bytes), 509, 0, 1);
}

#[test]
fn dag_510_level_overflow_and_arity() {
    // c_eff == 65535
    let mut b = vec![OP_SORT, 0];
    b.extend(uleb(65535));
    b.push(0);
    err(&bad_node(&b), 510, 0, 1);
    // c_eff == u32::MAX
    let mut b = vec![OP_SORT, 0];
    b.extend(uleb(u32::MAX));
    b.push(0);
    err(&bad_node(&b), 510, 0, 1);
    // off == 65535 with univ_arity = 1
    let mut b = vec![OP_SORT, 0, 0, 1, 0];
    b.extend(uleb(65535));
    err(&bad_node_ua(1, &b), 510, 0, 1);
    // k > univ_arity (k = 1, ua = 0)
    err(&bad_node_ua(0, &[OP_SORT, 0, 0, 1, 0, 0]), 510, 0, 1);
    // param >= univ_arity (param = 1, ua = 1)
    err(&bad_node_ua(1, &[OP_SORT, 0, 0, 1, 1, 0]), 510, 0, 1);
}

#[test]
fn dag_511_level_non_canonical() {
    // duplicate param: [(0, 0), (0, 1)]
    err(&bad_node_ua(2, &[OP_SORT, 0, 0, 2, 0, 0, 0, 1]), 511, 0, 1);
    // descending param: [(1, 0), (0, 0)]
    err(&bad_node_ua(2, &[OP_SORT, 0, 0, 2, 1, 0, 0, 0]), 511, 0, 1);
    // unabsorbed c_eff: c_eff = 2, [(0, 2)] (c_eff <= max_off)
    err(&bad_node_ua(1, &[OP_SORT, 0, 2, 1, 0, 2]), 511, 0, 1);
    // unabsorbed c_eff: c_eff = 1, [(0, 3)]
    err(&bad_node_ua(1, &[OP_SORT, 0, 1, 1, 0, 3]), 511, 0, 1);
    // canonical c_eff > max_off: c_eff = 3, [(0, 2)] must NOT fail DAG 511
    let mut d = Dag::new(&[]);
    let t = d.sort(
        0,
        &L {
            c: 4,
            t: vec![(0, 3)],
        },
    );
    let b = d.sort(
        0,
        &L {
            c: 3,
            t: vec![(0, 2)],
        },
    );
    ok(&Slab::new(vec![d.thm(1, t, b)]).bytes());
}

#[test]
fn dag_512_slice_oob() {
    // word_len > 2^21 (with empty arena)
    let mut b = vec![OP_SLICE_LIT, 0];
    b.extend(uleb((1 << 21) + 1));
    err(&bad_node(&b), 512, 0, 1);
    // word_off + word_len > arena_word_count (arena has 2 words)
    let mut s = slab1(|d| {
        let t = d.leaf(OP_WSLICE);
        let b = d.raw(&[OP_SLICE_LIT, 1, 2]);
        (t, b)
    });
    s.words = vec![10, 20];
    err(&s.bytes(), 512, 0, 1);
    // u32 overflow trap: word_off = 0xFFFF_FFFF, word_len = 2 wraps to 1 in u32!
    let mut raw = vec![OP_SLICE_LIT];
    raw.extend(uleb(u32::MAX));
    raw.extend(uleb(2));
    let mut s = slab1(|d| {
        let t = d.leaf(OP_WSLICE);
        let b = d.raw(&raw);
        (t, b)
    });
    s.words = vec![10, 20, 30];
    err(&s.bytes(), 512, 0, 1);
}

#[test]
fn dag_513_unbound_var() {
    // root is OP_VAR(0)
    let b = slab1(|d| {
        let t = d.leaf(OP_NAT);
        let b = d.var(0);
        (t, b)
    })
    .bytes();
    errc(&b, 513, 0);
    // inline Var(1) inside 1 binder (escapes by 1)
    let b = slab1(|d| {
        let t = d.pi(NAT, NAT);
        let b = d.lam(NAT, var(1));
        (t, b)
    })
    .bytes();
    errc(&b, 513, 0);
    // unbound var in type_root
    let b = slab1(|d| {
        let t = d.var(0);
        let b = d.leaf(OP_ZERO);
        (t, b)
    })
    .bytes();
    errc(&b, 513, 0);
}

#[test]
fn dag_514_dead_node() {
    let b = slab1(|d| {
        let t = d.leaf(OP_NAT);
        let _dead = d.leaf(OP_BOOL);
        let b = d.leaf(OP_ZERO);
        (t, b)
    })
    .bytes();
    err(&b, 514, 0, 1);
    // dead node at the end
    let b = slab1(|d| {
        let t = d.leaf(OP_NAT);
        let b = d.leaf(OP_ZERO);
        let _dead = d.leaf(OP_TRUE);
        (t, b)
    })
    .bytes();
    err(&b, 514, 0, 2);
}

#[test]
fn dag_515_item_rank_overflow() {
    // THM import with max_rank = u32::MAX referenced by a item -> rank = max_rank + 1 overflows!
    let mut i0 = thm_imp0();
    i0.max_rank = u32::MAX;
    let mut d = Dag::new(&[i0.meta()]);
    let t = d.leaf(OP_NAT);
    let b = d.konst(0, &[]);
    let s = Slab::with_imports(vec![i0], vec![d.thm(0, t, b)]);
    errc(&s.bytes(), 515, 0);
    // Same via 01-inline import ref
    let mut i0 = thm_imp0();
    i0.max_rank = u32::MAX;
    let mut d = Dag::new(&[i0.meta()]);
    let t = d.leaf(OP_NAT);
    let b = d.n(OP_SUCC, &[imp(0)]);
    let s = Slab::with_imports(vec![i0], vec![d.thm(0, t, b)]);
    errc(&s.bytes(), 515, 0);
}

#[test]
fn dag_stage5_runs_for_all_items_before_stage6() {
    // Item 0 has a type error (CONV 701: true : Nat), item 1 has a DAG 514 dead node.
    // SLIR-v3 §10.3: Stage 5 runs across ALL items BEFORE Stage 6 runs on item 0.
    let m0 = item_with(&[], |d| (d.leaf(OP_NAT), d.leaf(OP_TRUE)));
    let m1 = item_with(&[], |d| {
        let t = d.leaf(OP_NAT);
        let _dead = d.leaf(OP_BOOL);
        let b = d.leaf(OP_ZERO);
        (t, b)
    });
    err(&Slab::new(vec![m0, m1]).bytes(), 514, 1, 1);
}

// =====================================================================================
// INFER 601..610 & CONV 701
// =====================================================================================

#[test]
fn infer_601_sort_level_overflow_and_boundary() {
    // Positive boundary: (λ _ : Sort(F, 65534). Sort(F, 65533))? No: for a top-level item,
    // `type_root` itself is inferred via `R-ITEM-THM`, so `type_root = Sort(F, 65534)` would call
    // `level_succ(65534)`! Instead, test `Sort(F, 65533) : Sort(F, 65534)` inside `IdF` or `Pi`:
    // Wait: `IdF (Sort(F, 65534)) (Sort(F, 65533)) (Sort(F, 65533))` ALSO infers `Sort(F, 65534)`.
    // How does G007 express `Sort(F, 65533) : Sort(F, 65534)`?
    // `body = (λ x : Sort(F, 65533). x) : Sort(F, 65533) -> Sort(F, 65533)`!
    // In `R-PI(Sort(F, 65533), Sort(F, 65533))`:
    //   `infer(Sort(F, 65533)) = Sort(F, 65534)` -> OK! And `R-PI` returns `Sort(F, 65534)` without calling `level_succ` on 65534!
    //   Then `R-ITEM-THM` calls `infer(type_root = Pi(Sort(F,65533), Sort(F,65533))) = Sort(F, 65534)` -> OK!
    let b = slab1(|d| {
        let s65533 = d.sort(0, &lc(65533));
        let ty = d.pi(s65533, s65533);
        let body = d.lam(s65533, var(0));
        (ty, body)
    })
    .bytes();
    ok(&b);
    // Negative: Sort(F, 65534) overflows level_succ
    let b = slab1(|d| (d.sort(0, &lc(1)), d.sort(0, &lc(65534)))).bytes();
    errc(&b, 601, 0);
    // Negative: Sort(S, 65534) in type_root (level_succ when checking type_root : Sort)
    let b = slab1(|d| (d.sort(1, &lc(65534)), d.leaf(OP_NAT))).bytes();
    errc(&b, 601, 0);
    // Negative: polymorphic param offset 65534 -> level_succ overflows
    let mut d = Dag::new(&[]);
    let t = d.sort(0, &lp(0, 65534));
    let b = d.leaf(OP_NAT);
    errc(&Slab::new(vec![d.thm(1, t, b)]).bytes(), 601, 0);
    // Negative: level_subst overflow in OP_CONST: import has param 0 + 30000, instantiated at 40000
    let mut di = Dag::new(&[]);
    let ty = di.sort(0, &lp(0, 30000));
    let i0 = di.thm_imp(1, ty);
    let mut dm = Dag::new(&[i0.meta()]);
    let mt = dm.sort(0, &lc(1));
    let mb = dm.konst(0, &[lc(40000)]);
    errc(
        &Slab::with_imports(vec![i0], vec![dm.thm(0, mt, mb)]).bytes(),
        601,
        0,
    );
}

#[test]
fn infer_602_expected_sort() {
    // type_root is zero : Nat (not a Sort)
    let b = slab1(|d| (d.leaf(OP_ZERO), d.leaf(OP_ZERO))).bytes();
    errc(&b, 602, 0);
    // Pi domain is zero
    let b = slab1(|d| (d.pi(ZERO, NAT), d.leaf(OP_ZERO))).bytes();
    errc(&b, 602, 0);
    // Pi codomain is zero
    let b = slab1(|d| (d.pi(NAT, ZERO), d.leaf(OP_ZERO))).bytes();
    errc(&b, 602, 0);
    // Lam domain is true
    let b = slab1(|d| (d.pi(NAT, NAT), d.lam(TRUE, var(0)))).bytes();
    errc(&b, 602, 0);
    // Sigma fst_ty is false
    let b = slab1(|d| (d.n(OP_SIGMA, &[FALSE, NAT]), d.leaf(OP_ZERO))).bytes();
    errc(&b, 602, 0);
    // Lift of non-type
    let b = slab1(|d| (d.lift(&lc(0), &lc(1), ZERO), d.leaf(OP_ZERO))).bytes();
    errc(&b, 602, 0);
    // EqS of non-type
    let b = slab1(|d| (d.n(OP_EQS, &[ZERO, ZERO, ZERO]), d.leaf(OP_ZERO))).bytes();
    errc(&b, 602, 0);
}

#[test]
fn infer_603_expected_pi() {
    // App of non-function (zero zero)
    let b = slab1(|d| (d.leaf(OP_NAT), d.app(ZERO, ZERO))).bytes();
    errc(&b, 603, 0);
    // Bool.rec with non-Pi motive
    let b = slab1(|d| (d.leaf(OP_NAT), d.n(OP_BOOL_REC, &[NAT, ZERO, ZERO, FALSE]))).bytes();
    errc(&b, 603, 0);
    // Empty.rec with non-Pi motive
    let b = slab1(|d| {
        let t = d.pi(EMPTY, NAT);
        let r = d.n(OP_EMPTY_REC, &[NAT, var(0)]);
        let b = d.lam(EMPTY, r);
        (t, b)
    })
    .bytes();
    errc(&b, 603, 0);
}

#[test]
fn infer_604_expected_sigma() {
    // Fst of Nat
    let b = slab1(|d| (d.leaf(OP_NAT), d.n(OP_FST, &[ZERO]))).bytes();
    errc(&b, 604, 0);
    // Snd of Bool
    let b = slab1(|d| (d.leaf(OP_NAT), d.n(OP_SND, &[TRUE]))).bytes();
    errc(&b, 604, 0);
    // Pair with non-Sigma annotation (Nat)
    let b = slab1(|d| (d.leaf(OP_NAT), d.n(OP_PAIR, &[NAT, ZERO, ZERO]))).bytes();
    errc(&b, 604, 0);
}

#[test]
fn infer_605_expected_lift() {
    // Lower of Nat
    let b = slab1(|d| (d.leaf(OP_NAT), d.n(OP_LOWER, &[ZERO]))).bytes();
    errc(&b, 605, 0);
}

#[test]
fn infer_606_expected_iw() {
    // OP_SUP with non-IW type annotation (Nat)
    let b = slab1(|d| (d.leaf(OP_NAT), d.n(OP_SUP, &[NAT, TT, TT, TT]))).bytes();
    errc(&b, 606, 0);
    // OP_IW_REC on non-IW scrutinee (zero)
    let b = slab1(|d| {
        let p = d.lam(NAT, NAT);
        let r = d.n(OP_IW_REC, &[p, ZERO, ZERO]);
        (d.leaf(OP_NAT), r)
    })
    .bytes();
    errc(&b, 606, 0);
}

#[test]
fn infer_607_stage_mismatches() {
    // Sort(S, 0) <= Sort(F, 0) MUST fail with INFER 607
    let b = slab1(|d| {
        let sf0 = d.sort(0, &lc(0));
        let ss0 = d.sort(1, &lc(0));
        let sf1 = d.sort(0, &lc(1));
        let f = d.lam(sf0, var(0));
        let a = d.app(f, ss0); // arg : Sort(S,1) vs Sort(F,0) -> Wait: ss0 : Sort(S,1), need same level!
        (sf1, a)
    })
    .bytes();
    // Let's construct exact level match: f : Sort(F, 1) -> Sort(F, 1), arg = Sort(S, 0) : Sort(S, 1)
    let b2 = slab1(|d| {
        let sf1 = d.sort(0, &lc(1));
        let ss0 = d.sort(1, &lc(0));
        let f = d.lam(sf1, var(0));
        let a = d.app(f, ss0);
        (sf1, a)
    })
    .bytes();
    let _ = b;
    errc(&b2, 607, 0);

    // Top-level check_le: body = Sort(S, 0) : Sort(S, 1), type_root = Sort(F, 1)
    let b3 = slab1(|d| (d.sort(0, &lc(1)), d.sort(1, &lc(0)))).bytes();
    errc(&b3, 607, 0);

    // IdF over a strict type (Sort(S, 0)) -> INFER 607
    let b4 = slab1(|d| {
        let eq = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let r = d.n(OP_REFL_S, &[NAT, ZERO]);
        let id = d.n(OP_IDF, &[eq, r, r]);
        (d.sort(0, &lc(1)), id)
    })
    .bytes();
    errc(&b4, 607, 0);

    // reflF on a strict type -> INFER 607
    let b5 = slab1(|d| {
        let eq = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let r = d.n(OP_REFL_S, &[NAT, ZERO]);
        let rf = d.n(OP_REFL_F, &[eq, r]);
        (d.leaf(OP_NAT), rf)
    })
    .bytes();
    errc(&b5, 607, 0);

    // J_f with strict motive (Sort(S, 0)) -> INFER 607
    let b6 = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let id_0_v = d.n(OP_IDF, &[NAT, ZERO, var(0)]);
        let p_in = d.lam(id_0_v, eq0);
        let p = d.lam(NAT, p_in); // Π (y : Nat), IdF Nat 0 y -> Sort(S, 0)
        let rf = d.n(OP_REFL_F, &[NAT, ZERO]);
        let rs = d.n(OP_REFL_S, &[NAT, ZERO]);
        let j = d.n(OP_J_F, &[NAT, ZERO, p, rs, ZERO, rf]);
        (eq0, j)
    })
    .bytes();
    errc(&b6, 607, 0);

    // J_s with fibrant motive (Sort(F, 0)) -> INFER 607
    let b7 = slab1(|d| {
        let eq_0_v = d.n(OP_EQS, &[NAT, ZERO, var(0)]);
        let p_in = d.lam(eq_0_v, NAT); // returns Nat : Sort(F, 0)
        let p = d.lam(NAT, p_in);
        let rs = d.n(OP_REFL_S, &[NAT, ZERO]);
        let j = d.n(OP_J_S, &[NAT, ZERO, p, ZERO, ZERO, rs]);
        (d.leaf(OP_NAT), j)
    })
    .bytes();
    errc(&b7, 607, 0);

    // K_s with fibrant motive (Sort(F, 0)) -> INFER 607
    let b8 = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let p = d.lam(eq0, NAT); // EqS Nat 0 0 -> Sort(F, 0)
        let rs = d.n(OP_REFL_S, &[NAT, ZERO]);
        let k = d.n(OP_K_S, &[NAT, ZERO, p, ZERO, rs]);
        (d.leaf(OP_NAT), k)
    })
    .bytes();
    errc(&b8, 607, 0);

    // OP_AX_W64_BIN_REC_STEP_F with strict motive -> INFER 607
    // OP_AX_W64_BIN_REC_STEP_S with fibrant motive -> INFER 607
    let b9 = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let rs = d.n(OP_REFL_S, &[NAT, ZERO]);
        let p = d.lam(WORD64, eq0); // strict motive
        let w0 = d.w64(0);
        let w1 = d.w64(1);
        let weq = d.n(OP_W64_EQ, &[var(0), w0]);
        let nz_ty = d.n(OP_IDF, &[BOOL, weq, FALSE]);
        let step_in = d.lam(eq0, var(0));
        let step_mid = d.lam(nz_ty, step_in);
        let step = d.lam(WORD64, step_mid);
        let nz = d.n(OP_REFL_F, &[BOOL, FALSE]);
        let ax = d.n(OP_AX_BIN_REC_F, &[p, rs, step, w1, nz]);
        (d.leaf(OP_NAT), ax)
    })
    .bytes();
    errc(&b9, 607, 0);

    let b10 = slab1(|d| {
        let p = d.lam(WORD64, NAT); // fibrant motive
        let w0 = d.w64(0);
        let w1 = d.w64(1);
        let weq = d.n(OP_W64_EQ, &[var(0), w0]);
        let nz_ty = d.n(OP_IDF, &[BOOL, weq, FALSE]);
        let step_in = d.lam(NAT, var(0));
        let step_mid = d.lam(nz_ty, step_in);
        let step = d.lam(WORD64, step_mid);
        let nz = d.n(OP_REFL_F, &[BOOL, FALSE]);
        let ax = d.n(OP_AX_BIN_REC_S, &[p, ZERO, step, w1, nz]);
        (d.leaf(OP_NAT), ax)
    })
    .bytes();
    errc(&b10, 607, 0);
}

#[test]
fn infer_608_lift_level_mismatch() {
    // Lift.{1, 2} Nat where Nat : Sort(F, 0) (u' = 0 != 1)
    let b = slab1(|d| (d.sort(0, &lc(3)), d.lift(&lc(1), &lc(2), NAT))).bytes();
    errc(&b, 608, 0);
    // lift.{1, 2} Nat zero
    let b = slab1(|d| {
        (
            d.lift(&lc(0), &lc(2), NAT),
            d.lift_intro(&lc(1), &lc(2), NAT, ZERO),
        )
    })
    .bytes();
    errc(&b, 608, 0);
}

#[test]
fn infer_609_motive_malformed() {
    // Bool.rec where motive P : Bool -> Nat (codomain is Nat, not a Sort)
    let b = slab1(|d| {
        let p = d.lam(BOOL, ZERO);
        let r = d.n(OP_BOOL_REC, &[p, ZERO, ZERO, FALSE]);
        (d.leaf(OP_NAT), r)
    })
    .bytes();
    errc(&b, 609, 0);
    // Empty.rec where motive P : Empty -> Nat (codomain is zero, not a Sort)
    let b = slab1(|d| {
        let p = d.lam(EMPTY, ZERO);
        let r = d.n(OP_EMPTY_REC, &[p, var(0)]);
        (d.pi(EMPTY, NAT), d.lam(EMPTY, r))
    })
    .bytes();
    errc(&b, 609, 0);
    // Nat.rec where motive P : Nat -> Nat (returns zero, not a Sort)
    let b = slab1(|d| {
        let p = d.lam(NAT, ZERO);
        let s = d.lams(&[NAT, NAT], var(0));
        let r = d.n(OP_NAT_REC, &[p, ZERO, s, ZERO]);
        (d.leaf(OP_NAT), r)
    })
    .bytes();
    errc(&b, 609, 0);
    // J_f where motive P : Nat -> Nat (second layer not a Pi)
    let b = slab1(|d| {
        let p = d.lam(NAT, NAT);
        let rf = d.n(OP_REFL_F, &[NAT, ZERO]);
        let j = d.n(OP_J_F, &[NAT, ZERO, p, ZERO, ZERO, rf]);
        (d.leaf(OP_NAT), j)
    })
    .bytes();
    errc(&b, 609, 0);
}

#[test]
fn conv_701_mismatches() {
    // true : Nat
    let b = slab1(|d| (d.leaf(OP_NAT), d.leaf(OP_TRUE))).bytes();
    errc(&b, 701, 0);
    // Sort(F, 0) : Sort(F, 2) (wrong level, no cumulativity)
    let b = slab1(|d| (d.sort(0, &lc(2)), d.sort(0, &lc(0)))).bytes();
    errc(&b, 701, 0);
    // Sort(F, 0) <= Sort(S, 2) (head coercion requires equal level!)
    let b = slab1(|d| (d.sort(1, &lc(2)), d.sort(0, &lc(0)))).bytes();
    errc(&b, 701, 0);
    // reflF Nat 0 : IdF Nat 0 (succ 0)
    let b = slab1(|d| {
        let one = d.n(OP_SUCC, &[ZERO]);
        let ty = d.n(OP_IDF, &[NAT, ZERO, one]);
        let rf = d.n(OP_REFL_F, &[NAT, ZERO]);
        (ty, rf)
    })
    .bytes();
    errc(&b, 701, 0);
    // Head-only coercion: (Nat -> Sort(F, 0)) is NOT <= (Nat -> Sort(S, 0))!
    let b = slab1(|d| {
        let ss0 = d.sort(1, &lc(0));
        let ty_s = d.pi(NAT, ss0);
        let f = d.lam(ty_s, var(0));
        let g = d.lam(NAT, NAT); // : Nat -> Sort(F, 0)
        (ty_s, d.app(f, g))
    })
    .bytes();
    errc(&b, 701, 0);
    // Bool.rec motive domain is Nat instead of Bool -> CONV 701
    let b = slab1(|d| {
        let p = d.lam(NAT, NAT);
        let r = d.n(OP_BOOL_REC, &[p, ZERO, ZERO, FALSE]);
        (d.leaf(OP_NAT), r)
    })
    .bytes();
    errc(&b, 701, 0);
    // Neutral reflF != neutral p (no IdF-eta)
    let b = slab1(|d| {
        let id0 = d.n(OP_IDF, &[NAT, ZERO, ZERO]);
        let rf = d.n(OP_REFL_F, &[NAT, ZERO]);
        let eq_p = d.n(OP_IDF, &[id0, var(0), rf]);
        let ty = d.pi(id0, eq_p);
        let rf2 = d.n(OP_REFL_F, &[id0, rf]);
        let body = d.lam(id0, rf2);
        (ty, body)
    })
    .bytes();
    errc(&b, 701, 0);
    // OP_AX_W64_EQ_REFL does NOT fold to reflF (frozen neutral semantics §8.5)
    let b = slab1(|d| {
        let w0 = d.w64(0);
        let weq = d.n(OP_W64_EQ, &[w0, w0]);
        let id_tt = d.n(OP_IDF, &[BOOL, weq, TRUE]);
        let ax = d.n(OP_AX_W64_EQ_REFL, &[w0]);
        let rf = d.n(OP_REFL_F, &[BOOL, TRUE]);
        let eq = d.n(OP_IDF, &[id_tt, ax, rf]);
        let r = d.n(OP_REFL_F, &[id_tt, rf]);
        (eq, r)
    })
    .bytes();
    errc(&b, 701, 0);
}

#[test]
fn infer_610_is_unreachable_note() {
    // Stage 5 rejects every DAG with max_free_var[root] > 0 (ERR DAG 513),
    // so INFER 610 (db_idx out of context bounds) is unreachable on any DAG that passes Stage 5.
}

// =====================================================================================
// SPEC EDGE CASES: Head-only coercion, K_s, Unit/Pi/Sigma/Lift eta, IW stages,
// OP_AX_* witness errors, SilVM TRAP & vm_steps & vm_summary
// =====================================================================================

#[test]
fn edge_head_only_coercion_accepted_and_rejected_under_pi() {
    // Positive: Sort(F, 0) <= Sort(S, 0) at top-level check_le
    let b = slab1(|d| (d.sort(1, &lc(0)), d.leaf(OP_NAT))).bytes();
    ok(&b);
    // Positive: passing Nat : Sort(F, 0) to (lam X : Sort(S, 0). X)
    let b = slab1(|d| {
        let ss0 = d.sort(1, &lc(0));
        let f = d.lam(ss0, var(0));
        let a = d.app(f, NAT);
        (ss0, a)
    })
    .bytes();
    ok(&b);
    // Negative: under Sigma: Sigma(Nat, Sort(F, 0)) vs Sigma(Nat, Sort(S, 0)) fails conv
    let b = slab1(|d| {
        let sf0 = d.sort(0, &lc(0));
        let ss0 = d.sort(1, &lc(0));
        let ss1 = d.sort(1, &lc(1));
        let sg_s = d.n(OP_SIGMA, &[NAT, ss0]);
        let sg_f = d.n(OP_SIGMA, &[NAT, sf0]);
        let eq = d.n(OP_EQS, &[ss1, sg_f, sg_s]);
        let r = d.n(OP_REFL_S, &[ss1, sg_s]);
        (eq, r)
    })
    .bytes();
    errc(&b, 701, 0);
}

#[test]
fn edge_ks_accepted_on_strict_motive() {
    // K_s : Π (e : EqS Nat 0 0), EqS (EqS Nat 0 0) e (reflS Nat 0)
    let b = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let rs = d.n(OP_REFL_S, &[NAT, ZERO]);
        let p_body = d.n(OP_EQS, &[eq0, var(0), rs]);
        let p = d.lam(eq0, p_body);
        let d_base = d.n(OP_REFL_S, &[eq0, rs]);
        let k = d.n(OP_K_S, &[NAT, ZERO, p, d_base, var(0)]);
        let ty = d.pi(eq0, p_body);
        let body = d.lam(eq0, k);
        (ty, body)
    })
    .bytes();
    ok(&b);
}

#[test]
fn edge_unit_eta_neutral_vs_neutral() {
    // Π (x y : Unit), IdF Unit x y  proved by  λ x y. reflF Unit x
    let b = slab1(|d| {
        let id_xy = d.n(OP_IDF, &[UNIT, var(1), var(0)]);
        let inner_ty = d.pi(UNIT, id_xy);
        let ty = d.pi(UNIT, inner_ty);
        let rf = d.n(OP_REFL_F, &[UNIT, var(1)]);
        let inner_b = d.lam(UNIT, rf);
        let body = d.lam(UNIT, inner_b);
        (ty, body)
    })
    .bytes();
    ok(&b);
}

#[test]
fn edge_pi_eta_and_sigma_eta_and_lift_eta() {
    // Pi-eta: Π (f : Nat -> Bool), IdF (Nat -> Bool) f (λ x : Nat. f x)
    let b = slab1(|d| {
        let fn_ty = d.pi(NAT, BOOL);
        let app_fx = d.app(var(1), var(0));
        let eta_f = d.lam(NAT, app_fx);
        let id = d.n(OP_IDF, &[fn_ty, var(0), eta_f]);
        let ty = d.pi(fn_ty, id);
        let rf = d.n(OP_REFL_F, &[fn_ty, var(0)]);
        let body = d.lam(fn_ty, rf);
        (ty, body)
    })
    .bytes();
    ok(&b);

    // Sigma-eta: Π (p : Σ (_:Nat), Bool), IdF _ p (pair _ (fst p) (snd p))
    let b = slab1(|d| {
        let sg = d.n(OP_SIGMA, &[NAT, BOOL]);
        let f = d.n(OP_FST, &[var(0)]);
        let s = d.n(OP_SND, &[var(0)]);
        let pr = d.n(OP_PAIR, &[sg, f, s]);
        let id = d.n(OP_IDF, &[sg, var(0), pr]);
        let ty = d.pi(sg, id);
        let rf = d.n(OP_REFL_F, &[sg, var(0)]);
        let body = d.lam(sg, rf);
        (ty, body)
    })
    .bytes();
    ok(&b);

    // Lift-eta: Π (e : Lift.{0,2} Nat), IdF (Lift.{0,2} Nat) e (lift.{0,2} Nat (lower e))
    let b = slab1(|d| {
        let lt = d.lift(&lc(0), &lc(2), NAT);
        let lw = d.n(OP_LOWER, &[var(0)]);
        let li = d.lift_intro(&lc(0), &lc(2), NAT, lw);
        let id = d.n(OP_IDF, &[lt, var(0), li]);
        let ty = d.pi(lt, id);
        let rf = d.n(OP_REFL_F, &[lt, var(0)]);
        let body = d.lam(lt, rf);
        (ty, body)
    })
    .bytes();
    ok(&b);
}

/// Build a simple IW type node `(s; I, A, k_fin=0, r_fin=idx, has_inf=false, B, r_inf, idx)`
/// with customizable stages for `I`, `A`, `B` and `iw_stage`.
fn build_iw(d: &mut Dag, iw_stage: u8, i_ty: u32, i_el: u32, a_res: u32, b_res: u32) -> u32 {
    let a = d.lam(i_ty, a_res);
    let k_fin = d.lams(&[i_ty, a_res], ZERO);
    let r_fin = d.lams(&[i_ty, a_res, NAT], i_el);
    let has_inf = d.lams(&[i_ty, a_res], FALSE);
    let b = d.lams(&[i_ty, a_res], b_res);
    let r_inf = d.lams(&[i_ty, a_res, b_res], i_el);
    d.iw(iw_stage, &[i_ty, a, k_fin, r_fin, has_inf, b, r_inf, i_el])
}

#[test]
fn edge_iw_stage_rules() {
    // 1. IW^f with strict I -> INFER 607
    let b = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]); // : Sort(S, 0)
        let rs = d.n(OP_REFL_S, &[NAT, ZERO]);
        let w = build_iw(d, 0, eq0, rs, UNIT, EMPTY);
        (d.sort(0, &lc(0)), w)
    })
    .bytes();
    errc(&b, 607, 0);

    // 2. IW^f with strict A -> INFER 607
    let b = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let w = build_iw(d, 0, UNIT, TT, eq0, EMPTY);
        (d.sort(0, &lc(0)), w)
    })
    .bytes();
    errc(&b, 607, 0);

    // 3. IW^f with strict B -> INFER 607
    let b = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let w = build_iw(d, 0, UNIT, TT, UNIT, eq0);
        (d.sort(0, &lc(0)), w)
    })
    .bytes();
    errc(&b, 607, 0);

    // 4. IW^s with strict I/A/B succeeds and lives in Sort(S, 0)
    let b = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let rs = d.n(OP_REFL_S, &[NAT, ZERO]);
        let w = build_iw(d, 1, eq0, rs, eq0, eq0);
        (d.sort(1, &lc(0)), w)
    })
    .bytes();
    ok(&b);

    // 5. IW^f.rec with strict motive P -> INFER 607
    let b = slab1(|d| {
        let w = build_iw(d, 0, UNIT, TT, UNIT, EMPTY);
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let rs = d.n(OP_REFL_S, &[NAT, ZERO]);
        let tt_f = d.lift_intro(&lc(0), &lc(0), UNIT, TT);
        let s_val = d.n(OP_SUP, &[w, TT, tt_f, tt_f]);
        let p = d.lams(&[UNIT, w], eq0); // strict motive for IW^f!
        let u0 = d.lift(&lc(0), &lc(0), UNIT);
        let step = d.lams(&[UNIT, UNIT, u0, u0, u0, u0], rs);
        let r = d.n(OP_IW_REC, &[p, step, s_val]);
        (eq0, r)
    })
    .bytes();
    errc(&b, 607, 0);

    // 6. IW^s.rec with fibrant motive P -> INFER 607
    let b = slab1(|d| {
        let w = build_iw(d, 1, UNIT, TT, UNIT, EMPTY);
        let eq_u = d.n(OP_EQS, &[UNIT, TT, TT]);
        let rs_u = d.n(OP_REFL_S, &[UNIT, TT]);
        let tt_s = d.lift_intro(&lc(0), &lc(0), eq_u, rs_u);
        let s_val = d.n(OP_SUP, &[w, TT, tt_s, tt_s]);
        let p = d.lams(&[UNIT, w], NAT); // fibrant motive for IW^s!
        let us0 = d.lift(&lc(0), &lc(0), eq_u);
        let step = d.lams(&[UNIT, UNIT, us0, us0, us0, us0], ZERO);
        let r = d.n(OP_IW_REC, &[p, step, s_val]);
        (d.leaf(OP_NAT), r)
    })
    .bytes();
    errc(&b, 607, 0);
}

#[test]
fn edge_op_ax_wrong_witness_types() {
    // 1. OP_AX_SILVM_EXEC_STEP with wrong nz witness (g = 0 so w64_eq 0 0 == true != false)
    let mut s = slab1(|d| {
        let prog = d.slice_lit(0, 1, &[ins(20, 0, 0, 0, 0, 0, 0)]);
        let inp = d.slice_lit(0, 0, &[]);
        let w0 = d.w64(0);
        let st = d.n(
            OP_MK_VM_STATE,
            &[
                w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, inp,
            ],
        );
        let bad_nz = d.n(OP_REFL_F, &[BOOL, TRUE]); // IdF Bool true true, expected IdF Bool true false
        let ax = d.n(OP_AX_SILVM_EXEC_STEP, &[prog, inp, st, w0, bad_nz]);
        (d.leaf(OP_NAT), ax)
    });
    s.words = vec![ins(20, 0, 0, 0, 0, 0, 0)];
    errc(&s.bytes(), 701, 0);

    // 2. OP_AX_W64_EQ_SOUND with wrong h_eq (w64_eq 0 1 == false != true)
    let b = slab1(|d| {
        let w0 = d.w64(0);
        let w1 = d.w64(1);
        let bad_h = d.n(OP_REFL_F, &[BOOL, FALSE]);
        let ax = d.n(OP_AX_W64_EQ_SOUND, &[w0, w1, bad_h]);
        (d.n(OP_IDF, &[WORD64, w0, w1]), ax)
    })
    .bytes();
    errc(&b, 701, 0);

    // 3. OP_AX_SLICE_GET_SET_EQ with OOB index (i=5, len=1 -> w64_lt 5 1 == false != true)
    let mut s = slab1(|d| {
        let sl = d.slice_lit(0, 1, &[42]);
        let w5 = d.w64(5);
        let w9 = d.w64(9);
        let bad_h = d.n(OP_REFL_F, &[BOOL, FALSE]);
        let ax = d.n(OP_AX_SLICE_GET_SET_EQ, &[sl, w5, w9, bad_h]);
        (d.leaf(OP_NAT), ax)
    });
    s.words = vec![42];
    errc(&s.bytes(), 701, 0);

    // 4. OP_AX_SLICE_GET_SET_NE with i == j (w64_eq 2 2 == true != false)
    let mut s = slab1(|d| {
        let sl = d.slice_lit(0, 1, &[42]);
        let w2 = d.w64(2);
        let bad_h = d.n(OP_REFL_F, &[BOOL, TRUE]);
        let ax = d.n(OP_AX_SLICE_GET_SET_NE, &[sl, w2, w2, w2, bad_h]);
        (d.leaf(OP_NAT), ax)
    });
    s.words = vec![42];
    errc(&s.bytes(), 701, 0);

    // 5. OP_AX_SLICE_GET_OOB with in-bounds index (i=0, len=1 -> w64_lt 0 1 == true != false)
    let mut s = slab1(|d| {
        let sl = d.slice_lit(0, 1, &[42]);
        let w0 = d.w64(0);
        let bad_h = d.n(OP_REFL_F, &[BOOL, TRUE]);
        let ax = d.n(OP_AX_SLICE_GET_OOB, &[sl, w0, bad_h]);
        (d.leaf(OP_NAT), ax)
    });
    s.words = vec![42];
    errc(&s.bytes(), 701, 0);

    // 6. OP_AX_SLICE_SET_OOB with in-bounds index
    let mut s = slab1(|d| {
        let sl = d.slice_lit(0, 1, &[42]);
        let w0 = d.w64(0);
        let bad_h = d.n(OP_REFL_F, &[BOOL, TRUE]);
        let ax = d.n(OP_AX_SLICE_SET_OOB, &[sl, w0, w0, bad_h]);
        (d.leaf(OP_NAT), ax)
    });
    s.words = vec![42];
    errc(&s.bytes(), 701, 0);

    // 7. OP_AX_W64_EXT with wrong h (missing the k < 64 hypothesis)
    let b = slab1(|d| {
        let w0 = d.w64(0);
        let rf = d.n(OP_REFL_F, &[BOOL, FALSE]);
        let h = d.lam(WORD64, rf);
        let ax = d.n(OP_AX_W64_EXT, &[w0, w0, h]);
        (d.n(OP_IDF, &[WORD64, w0, w0]), ax)
    })
    .bytes();
    errc(&b, 701, 0);

    // 8. OP_AX_VM_STATE_ETA with wrong operand type (Word64 instead of VMState)
    let b = slab1(|d| {
        let w0 = d.w64(0);
        let ax = d.n(OP_AX_VM_STATE_ETA, &[w0]);
        (d.leaf(OP_NAT), ax)
    })
    .bytes();
    errc(&b, 701, 0);

    // 9. OP_AX_W64_AND_BIT with wrong operand type (Bool instead of Word64)
    let b = slab1(|d| {
        let w0 = d.w64(0);
        let ax = d.n(OP_AX_W64_AND_BIT, &[TRUE, w0, w0]);
        (d.leaf(OP_NAT), ax)
    })
    .bytes();
    errc(&b, 701, 0);
}

/// Build a slab that runs one `OP_SILVM_STEP` on `prog`/`inp`/`mem` with initial `(pc, status, r0)`
/// and asserts the resulting `(status, pc, r0)` equals expected via `reflF`.
fn silvm_step_slab(
    prog_w: &[u64],
    inp_w: &[u64],
    mem_w: &[u64],
    init_pc: u64,
    init_r0: u64,
    exp_status: u64,
    exp_pc: u64,
    exp_r0: u64,
) -> (Slab, u32) {
    let mut words = Vec::new();
    let p_off = 0u32;
    words.extend_from_slice(prog_w);
    let i_off = words.len() as u32;
    words.extend_from_slice(inp_w);
    let m_off = words.len() as u32;
    words.extend_from_slice(mem_w);
    let mut step_idx = 0u32;
    let mut s = slab1(|d| {
        let prog = d.slice_lit(p_off, prog_w.len() as u32, prog_w);
        let inp = d.slice_lit(i_off, inp_w.len() as u32, inp_w);
        let mem = d.slice_lit(m_off, mem_w.len() as u32, mem_w);
        let w0 = d.w64(0);
        let wpc = d.w64(init_pc);
        let wr0 = d.w64(init_r0);
        let st = d.n(
            OP_MK_VM_STATE,
            &[
                wpc, w0, wr0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, mem,
            ],
        );
        let step = d.n(OP_SILVM_STEP, &[prog, inp, st]);
        step_idx = step >> 2;
        let got_st = d.n(OP_VM_STATUS, &[step]);
        let got_pc = d.n(OP_VM_PC, &[step]);
        let got_r0 = d.vm_reg(0, step);
        let epc = d.w64(exp_pc);
        let est = d.w64(exp_status);
        let er0 = d.w64(exp_r0);
        let lhs0 = d.n(OP_ADD_LO, &[got_st, got_pc, w0]);
        let lhs = d.n(OP_ADD_LO, &[lhs0, got_r0, w0]);
        let rhs0 = d.n(OP_ADD_LO, &[est, epc, w0]);
        let rhs = d.n(OP_ADD_LO, &[rhs0, er0, w0]);
        let eq = d.n(OP_IDF, &[WORD64, lhs, rhs]);
        let rf = d.n(OP_REFL_F, &[WORD64, rhs]);
        (eq, rf)
    });
    s.words = words;
    (s, step_idx)
}

#[test]
fn edge_silvm_all_four_traps_and_vm_steps_and_summary() {
    // Trigger 1: PC_OOB (pc = 1 >= len(prog) = 1), r0 = 77 stays 77, pc stays 1, status = 2
    let (s, idx) = silvm_step_slab(&[ins(20, 0, 0, 0, 0, 0, 0)], &[], &[], 1, 77, 2, 1, 77);
    let r = ok(&s.bytes());
    assert_eq!(r.vm_steps, 1);
    let mut regs = [0u64; 16];
    regs[0] = 77;
    assert_eq!(
        r.info[0].vm_summary,
        vm_summary(&[(idx, OP_SILVM_STEP, 1, 2, regs, vec![])])
    );

    // Trigger 2: BAD_OP (op = 21)
    let (s, _) = silvm_step_slab(&[ins(21, 0, 0, 0, 0, 0, 0)], &[], &[], 0, 55, 2, 0, 55);
    let r = ok(&s.bytes());
    assert_eq!(r.vm_steps, 1);

    // Trigger 3: NONZERO_UNUSED (HALT with imm=1)
    let (s, _) = silvm_step_slab(&[ins(20, 0, 0, 0, 0, 0, 1)], &[], &[], 0, 33, 2, 0, 33);
    let r = ok(&s.bytes());
    assert_eq!(r.vm_steps, 1);

    // Trigger 4a: MEM_OOB on LOAD_IN (r0 = 1 >= len(inp) = 1)
    let (s, _) = silvm_step_slab(&[ins(13, 0, 0, 0, 0, 0, 0)], &[99], &[], 0, 1, 2, 0, 1);
    let r = ok(&s.bytes());
    assert_eq!(r.vm_steps, 1);

    // Trigger 4b: MEM_OOB on STORE_MEM (r0 = 0 >= len(mem) = 0)
    let (s, _) = silvm_step_slab(&[ins(15, 0, 0, 0, 0, 0, 0)], &[], &[], 0, 0, 2, 0, 0);
    let r = ok(&s.bytes());
    assert_eq!(r.vm_steps, 1);
}

#[test]
fn edge_silvm_exec_counts_only_running_steps_and_caches_ground() {
    // Program: MOVI r0, 5; HALT. Run with gas = 100 -> executes exactly 2 RUNNING steps, not 100!
    // Reference the same closed OP_SILVM_EXEC node twice -> cached, still 2 steps total!
    let prog_w = [ins(18, 0, 0, 0, 0, 0, 5), ins(20, 0, 0, 0, 0, 0, 0)];
    let mut exec_idx = 0u32;
    let mut s = slab1(|d| {
        let prog = d.slice_lit(0, 2, &prog_w);
        let empty = d.slice_lit(0, 0, &[]);
        let w0 = d.w64(0);
        let gas = d.w64(100);
        let st = d.n(
            OP_MK_VM_STATE,
            &[
                w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, empty,
            ],
        );
        let ex = d.n(OP_SILVM_EXEC, &[prog, empty, st, gas]);
        exec_idx = ex >> 2;
        let r0 = d.vm_reg(0, ex);
        let st_out = d.n(OP_VM_STATUS, &[ex]);
        let sum = d.n(OP_ADD_LO, &[r0, st_out, w0]);
        let w6 = d.w64(6); // r0=5 + status=1
        (
            d.n(OP_IDF, &[WORD64, sum, w6]),
            d.n(OP_REFL_F, &[WORD64, w6]),
        )
    });
    s.words = prog_w.to_vec();
    let (b, l) = s.build();
    let r = ok(&b);
    assert_eq!(r.vm_steps, 2);
    let mut regs = [0u64; 16];
    regs[0] = 5;
    let expected_sum = vm_summary(&[(exec_idx, OP_SILVM_EXEC, 1, 1, regs, vec![])]);
    assert_eq!(r.info[0].vm_summary, expected_sum);
    let m = merkle_of(&b[..l.zone_a_len as usize]);
    assert_eq!(r.rn, ref_rn(&NONCE, 0, &m, &s.infos(&[expected_sum])));
}

#[test]
fn edge_silvm_exec_gas_zero_still_included_in_vm_summary() {
    // 2LTT §8.4 R-VM-SUMMARY item 3: closed ground nodes with gas == 0 are included in vm_summary
    // while charging 0 vm_steps!
    let prog_w = [ins(20, 0, 0, 0, 0, 0, 0)];
    let mut exec_idx = 0u32;
    let mut s = slab1(|d| {
        let prog = d.slice_lit(0, 1, &prog_w);
        let empty = d.slice_lit(0, 0, &[]);
        let w0 = d.w64(0);
        let st = d.n(
            OP_MK_VM_STATE,
            &[
                w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, empty,
            ],
        );
        let ex = d.n(OP_SILVM_EXEC, &[prog, empty, st, w0]);
        exec_idx = ex >> 2;
        let st_out = d.n(OP_VM_STATUS, &[ex]);
        (
            d.n(OP_IDF, &[WORD64, st_out, w0]),
            d.n(OP_REFL_F, &[WORD64, w0]),
        )
    });
    s.words = prog_w.to_vec();
    let r = ok(&s.bytes());
    assert_eq!(r.vm_steps, 0);
    let expected = vm_summary(&[(exec_idx, OP_SILVM_EXEC, 0, 0, [0u64; 16], vec![])]);
    assert_eq!(r.info[0].vm_summary, expected);
}

// =====================================================================================
// BUDGET 801..805
// =====================================================================================

#[test]
#[cfg_attr(miri, ignore = "4200-deep recursion is slow under Miri")]
fn budget_803_stack_depth() {
    // Deep Pi chain > 4096 triggers stack_depth > 4096 (BUDGET 803, exit 2).
    let b = slab1(|d| {
        let mut p = d.leaf(OP_NAT);
        for _ in 0..4200 {
            p = d.pi(NAT, p);
        }
        let body = d.leaf(OP_ZERO);
        (p, body)
    })
    .bytes();
    let e = run(&b, NONCE).unwrap_err();
    assert_eq!((e.code, e.item, e.exit()), (803, 0, 2), "{e:?}");
}

#[test]
#[cfg_attr(miri, ignore = "allocates >8M u64 slice words, slow under Miri")]
fn budget_804_live_slice_words() {
    // Each `slice_zero(2^21)` allocates 2^21 words; 5 distinct evaluations exceed 2^23 (8_388_608).
    let b = slab1(|d| {
        let w0 = d.w64(0);
        let mut sum = w0;
        for k in 0..5u64 {
            let wk = d.w64((1 << 21) + k); // distinct literals so closed memo does not merge them
            let sl = d.n(OP_SLICE_ZERO, &[wk]);
            let ln = d.n(OP_SLICE_LEN, &[sl]);
            sum = d.n(OP_ADD_LO, &[sum, ln, w0]);
        }
        let expected = d.w64(5 * (1 << 21));
        (
            d.n(OP_IDF, &[WORD64, sum, expected]),
            d.n(OP_REFL_F, &[WORD64, expected]),
        )
    })
    .bytes();
    let e = run(&b, NONCE).unwrap_err();
    assert_eq!((e.code, e.item, e.exit()), (804, 0, 2), "{e:?}");
}

#[test]
#[cfg_attr(miri, ignore = "allocates >4M arena slots, slow under Miri")]
fn budget_802_arena_slots() {
    // Repeated `Nat.rec` doubling a `Nat` via `succ` or building boxed `VSucc` values:
    // Using a 24-level binary DAG of `add(x, x)` on unary Nat: wait, `add` on Nat creates VSucc
    // per unit. Even simpler: `Nat.rec` building `2^22 + 100` nested `VSucc` takes > 2^22 arena_slots
    // (each VSucc = 1 arena slot, plus ~4 nbe_steps/unit -> ~16.8M nbe_steps, might hit 801 or 802!).
    // To hit 802 BEFORE 801 (cap 2^22 = 4_194_304 vs 2^24 = 16_777_216, ratio 1:4):
    // Create a chain of `VDefLazy` spine appends or `VPair`s via a small recursive `Nat.rec`!
    // In `Nat.rec`, 1 step of `(λ _ acc. pair (Σ Nat Nat) (pair ...) acc)` builds a binary tree?
    // Even better: in a closed DAG of 2100 nested `lam`s applied to `zero`, wait: stack <= 4096.
    // A `Nat.rec` of depth 3000 where each step creates 1500 `VPair`s (1500 * 3000 = 4.5M pairs):
    // wait each `VPair` takes 1 `eval` + 1 `VPair` = ~1 nbe_step and 1 arena_slot, ratio 1:1!
    // Even better: a single DAG node `(λ _ acc. pair ...)` with 2000 sequential `OP_PAIR` nodes
    // sharing `acc` is only 2000 DAG nodes, and `Nat.rec` over `n = 2500` runs `2500 * 2000 = 5_000_000`
    // boxed `VPair` allocations (`> 4_194_304`) with only ~`5_000_000` `eval` steps (`< 16_777_216`)!
    // Wait: `OP_PAIR` only needs 2 `eval`s for its children if children are `OP_VAR` (1 `eval` each, 0 arena).
    // Better: `OP_SUCC` on `var(0)` in a 2000-step chain `s_1 = succ(var(0)), s_2 = succ(s_1), ...`:
    // Wait, inside `eval` a shared DAG node is re-evaluated if it's open, so 1000 `OP_SUCC` nodes
    // in a chain inside `lam (_, acc)`: `eval(s_k)` takes 1 `eval` (1 nbe_step) + 1 `VSucc` (1 arena_slot)!
    // Wait: `eval` of `s_k` recurses to depth 1000 (< 4096 stack!), allocating 1000 `VSucc`s for ~1000 nbe_steps!
    // Actually each `OP_SUCC` also charges `infer` once during typecheck of the `lam` body (~1000 steps),
    // then `Nat.rec` with `n = 5000`? Wait: `Nat.rec` recurses to depth `n` on `stack_depth` (cap 4096)!
    // So use `n = 2000` (stack depth ~2000 + 500 < 4096) with a chain of 1500 `OP_SUCC`s? No, 2000*1500 = 3M < 4.2M.
    // Use nested `Nat.rec`: outer `n = 500`, inner `n = 100` with 100 `OP_SUCC`s -> `500 * 100 * 100 = 5_000_000` VSuccs!
    // Stack depth is only ~`500 + 100 + 100 = 700 << 4096`!
    // And per `OP_SUCC`, nbe_steps = 1 (`eval`) and arena_slots = 1 (`VSucc`), so arena_slots hits 2^22 (~4.2M)
    // while nbe_steps is only ~5M << 16.8M!
    let b = slab1(|d| {
        let p_nat = d.lam(NAT, NAT);
        // helper: 100 consecutive succs on var(0)
        let mut s100 = var(0);
        for _ in 0..100 {
            s100 = d.n(OP_SUCC, &[s100]);
        }
        // inner step: λ (_:Nat) (acc:Nat). s100(acc)
        let inner_step = d.lams(&[NAT, NAT], s100);
        // num_100 = succ^100(zero)
        let mut n100 = ZERO;
        for _ in 0..100 {
            n100 = d.n(OP_SUCC, &[n100]);
        }
        // outer step: λ (_:Nat) (acc:Nat). Nat.rec (λ_.Nat) acc inner_step n100
        let inner_rec = d.n(OP_NAT_REC, &[p_nat, var(0), inner_step, n100]);
        let outer_step = d.lams(&[NAT, NAT], inner_rec);
        // num_500 = succ^500(zero)
        let mut n500 = ZERO;
        for _ in 0..500 {
            n500 = d.n(OP_SUCC, &[n500]);
        }
        let big = d.n(OP_NAT_REC, &[p_nat, ZERO, outer_step, n500]);
        let eq = d.n(OP_IDF, &[NAT, big, ZERO]);
        let rf = d.n(OP_REFL_F, &[NAT, ZERO]);
        (eq, rf)
    })
    .bytes();
    let e = run(&b, NONCE).unwrap_err();
    assert_eq!((e.code, e.item, e.exit()), (802, 0, 2), "{e:?}");
}

#[test]
#[cfg_attr(miri, ignore = "executes >16M NbE steps, slow under Miri")]
fn budget_801_nbe_steps() {
    // To hit `nbe_steps > 2^24` (16_777_216) BEFORE `arena_slots > 2^22` (4_194_304):
    // Use pure `Word64` literals (`VW64Lit` is inline = 0 arena slots!) inside `Nat.rec`!
    // Each linked `OP_ADD_LO` adds 4 nbe_steps (`eval` + `eval(w1)` + `eval(w0)` + `do_alu` = 4,
    // since `eval(chain)` is the next link's `eval`) and 0 arena_slots.
    // Chain 100 `OP_ADD_LO`s (~407 nbe_steps/step), iterate 450 x 100 = 45_000 times -> ~18.3M nbe_steps, < 250k arena_slots!
    let b = slab1(|d| {
        let p_w = d.lam(NAT, WORD64);
        let w0 = d.w64(0);
        let w1 = d.w64(1);
        let mut chain = var(0);
        for _ in 0..100 {
            chain = d.n(OP_ADD_LO, &[chain, w1, w0]);
        }
        let inner_step = d.lams(&[NAT, WORD64], chain);
        let mut n100 = ZERO;
        for _ in 0..100 {
            n100 = d.n(OP_SUCC, &[n100]);
        }
        let inner_rec = d.n(OP_NAT_REC, &[p_w, var(0), inner_step, n100]);
        let outer_step = d.lams(&[NAT, WORD64], inner_rec);
        let mut n450 = ZERO;
        for _ in 0..450 {
            n450 = d.n(OP_SUCC, &[n450]);
        }
        let big = d.n(OP_NAT_REC, &[p_w, w0, outer_step, n450]);
        let eq = d.n(OP_IDF, &[WORD64, big, w0]);
        let rf = d.n(OP_REFL_F, &[WORD64, w0]);
        (eq, rf)
    })
    .bytes();
    let e = run(&b, NONCE).unwrap_err();
    assert_eq!((e.code, e.item, e.exit()), (801, 0, 2), "{e:?}");
}

#[test]
#[cfg_attr(
    any(debug_assertions, miri),
    ignore = "1B SilVM steps takes ~9s in release, too slow in debug/Miri; run with --release"
)]
fn budget_805_vm_steps() {
    // Tight 2-instruction SilVM-0 self-loop:
    //   0: MOVI r0, 1
    //   1: BR_IF r0, 1   (loops forever on pc=1!)
    // Use 4 items (cumulative across slab: 3 * 2^28 + (2^28 + 10) > 2^30) -> BUDGET 805 on item 3, exit 2.
    let prog_w = [ins(18, 0, 0, 0, 0, 0, 1), ins(19, 0, 0, 0, 0, 0, 1)];
    let mk = |gas_val: u64| {
        item_with(&[], |d| {
            let prog = d.slice_lit(0, 2, &prog_w);
            let empty = d.slice_lit(0, 0, &[]);
            let w0 = d.w64(0);
            let gas = d.w64(gas_val);
            let st = d.n(
                OP_MK_VM_STATE,
                &[
                    w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, empty,
                ],
            );
            let ex = d.n(OP_SILVM_EXEC, &[prog, empty, st, gas]);
            let st_out = d.n(OP_VM_STATUS, &[ex]);
            (
                d.n(OP_IDF, &[WORD64, st_out, w0]),
                d.n(OP_REFL_F, &[WORD64, w0]),
            )
        })
    };
    let mut s = Slab::new(vec![
        mk(1 << 28),
        mk(1 << 28),
        mk(1 << 28),
        mk((1 << 28) + 10),
    ]);
    s.words = prog_w.to_vec();
    let e = run(&s.bytes(), NONCE).unwrap_err();
    assert_eq!((e.code, e.item, e.exit()), (805, 3, 2), "{e:?}");
}

// =====================================================================================
// GOLDEN BIT-FLIP FUZZER (64 goldens x 64 pseudo-random single-bit flips in Zone A)
// =====================================================================================

#[test]
#[cfg_attr(
    miri,
    ignore = "reads 64 golden files from disk (blocked by Miri isolation) and runs 4096 verifications"
)]
fn fuzz_all_64_goldens_single_bit_flips() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../units/golden");
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || {
        // SplitMix64 hand-written PRNG
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    let mut ok_diff = 0usize;
    let mut errs = 0usize;
    for g in 1..=64u32 {
        let path = dir.join(format!("G{g:03}.slab"));
        let orig = std::fs::read(&path).unwrap_or_else(|e| panic!("read {path:?}: {e}"));
        let orig_rec = run(&orig, NONCE).unwrap_or_else(|e| panic!("G{g:03} failed: {e:?}"));
        let zlen = get32(&orig, 24) as usize;
        assert!(zlen >= 4096 && zlen <= orig.len(), "G{g:03} bad zlen");
        for flip in 0..64 {
            let mut mut_b = orig.clone();
            let byte_idx = (next_u64() as usize) % zlen;
            let bit = (next_u64() & 7) as u8;
            mut_b[byte_idx] ^= 1u8 << bit;
            let (tx, rx) = std::sync::mpsc::channel();
            let h = std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn(move || {
                    let _ = tx.send(siv3_kernel::verify(&mut_b[..], &NONCE));
                })
                .unwrap();
            let res = rx
                .recv_timeout(std::time::Duration::from_secs(10))
                .unwrap_or_else(|_| {
                    panic!("G{g:03} flip #{flip} (byte {byte_idx} bit {bit}) hung/panicked")
                });
            let _ = h.join();
            match res {
                Ok(rec) => {
                    assert_ne!(
                        rec.merkle, orig_rec.merkle,
                        "G{g:03} flip #{flip} (byte {byte_idx} bit {bit}) kept same merkle!"
                    );
                    ok_diff += 1;
                }
                Err(_) => {
                    errs += 1;
                }
            }
        }
    }
    assert_eq!(ok_diff + errs, 64 * 64);
}

// =====================================================================================
// ADDITIONAL INDIVIDUAL SPEC-DERIVED TESTS (pushing suite >= 125 focused tests)
// =====================================================================================

#[test]
fn hdr_205_zone_a_len_zero() {
    err(&patch(|b, _| set32(b, 24, 0)), 205, 0, 0);
}

#[test]
fn hdr_205_zone_a_len_unaligned_4097() {
    let mut b = patch(|b, _| set32(b, 24, 4097));
    b.resize(8192, 0);
    err(&b, 205, 0, 0);
}

#[test]
fn hdr_205_zone_a_len_over_max_32mib() {
    err(&patch(|b, _| set32(b, 24, 33_554_432 + 4096)), 205, 0, 0);
}

#[test]
fn tlv_302_nonzero_dir_pad_second_entry() {
    err(
        &patch(|b, l| set32(b, l.dir(1) + 12, 0xDEAD_BEEF)),
        302,
        1,
        0,
    );
}

#[test]
fn tlv_305_offset_below_dir_end() {
    err(&patch(|b, l| set32(b, l.dir(0) + 4, 0)), 305, 0, 0);
}

#[test]
fn tlv_306_nonzero_byte_immediately_after_directory() {
    err(&patch(|b, _| b[64 + 32] = 0xFF), 306, 0, 0);
}

#[test]
fn tlv_307_import_sigs_count_zero_without_ast_arena_is_ok() {
    let mut s = base();
    s.extra.push((1, 1, vec![0u8; 8])); // import_sig_count == 0, no tag 0x0004
    ok(&s.bytes());
    let mut s2 = base();
    s2.extra.push((4, 1, vec![0u8; 0])); // import_sig_count == 0, empty 0x0004 is ok
    ok(&s2.bytes());
}

#[test]
fn tlv_308_import_ast_arena_nonempty_with_zero_imports() {
    let mut s = base();
    s.extra.push((4, 1, vec![0u8; 64]));
    let (b, l) = s.build();
    err(&b, 308, l.idx(4) as u32, 0);
}

#[test]
fn infer_609_jf_second_binder_not_pi_exact_node() {
    let b = slab1(|d| {
        let p = d.lam(BOOL, TT);
        let rf = d.n(OP_REFL_F, &[BOOL, TRUE]);
        let j = d.n(OP_J_F, &[BOOL, TRUE, p, TT, TRUE, rf]);
        (d.leaf(OP_UNIT), j)
    })
    .bytes();
    let e = run(&b, NONCE).unwrap_err();
    assert_eq!((e.code, e.item, e.node), (609, 0, 2));
}

#[test]
fn tlv_308_import_sigs_truncated_header() {
    let mut s = base();
    s.extra.push((1, 1, vec![0u8; 4])); // < 8 bytes header
    let (b, l) = s.build();
    err(&b, 308, l.idx(1) as u32, 0);
}

#[test]
fn tlv_308_export_cuts_nonzero_pad() {
    let mut s = base();
    let mut p = vec![0u8; 8];
    p[4] = 1; // pad != 0
    s.extra.push((3, 1, p));
    let (b, l) = s.build();
    err(&b, 308, l.idx(3) as u32, 0);
}

#[test]
fn tlv_310_item_dag_arena_trailing_uncovered() {
    // Item 0's dag_len is shorter than item_dag_arena.len -> final end != arena.len -> TLV 310
    let b = patch(|b, l| {
        let o = l.item_entry(0) + 28;
        let v = get32(b, o);
        set32(b, o, v - 1);
    });
    err(&b, 310, 0, 0);
}

#[test]
fn tlv_310_item_univ_arity_64_accepted() {
    let mut d = Dag::new(&[]);
    let t = d.leaf(OP_NAT);
    let b = d.leaf(OP_ZERO);
    ok(&Slab::new(vec![d.thm(64, t, b)]).bytes());
}

#[test]
fn imp_401_univ_arity_64_accepted() {
    let mut d = Dag::new(&[]);
    let t = d.leaf(OP_NAT);
    let i0 = d.thm_imp(64, t);
    let mut dm = Dag::new(&[i0.meta()]);
    let mt = dm.leaf(OP_NAT);
    let ls: Vec<L> = (0..64).map(|_| lc(0)).collect();
    let mb = dm.konst(0, &ls);
    ok(&Slab::with_imports(vec![i0], vec![dm.thm(0, mt, mb)]).bytes());
}

#[test]
fn imp_403_empty_ast_slice_for_import() {
    let b = imp_field(60, |b, o| set32(b, o, 0));
    err(&b, 403, 0, 0);
}

#[test]
fn imp_404_def_body_root_out_of_range() {
    let mut s = def_slab();
    // DEF slice header: node_count(0..4), type_root(4..8), body_root(8..12)
    s.imports[0].ast[8] = 99;
    errc(&s.bytes(), 404, 0);
}

#[test]
fn imp_404_uleb_overlong_in_import() {
    let mut d = Dag::new(&[]);
    let t = d.raw(&[OP_SORT, 0, 0x80, 0x00, 0]);
    let i0 = d.thm_imp(0, t);
    let m = item_using_const(std::slice::from_ref(&thm_imp0()));
    errc(&Slab::with_imports(vec![i0], vec![m]).bytes(), 404, 0);
}

#[test]
fn imp_406_def_to_def_chain_keeps_rank_zero() {
    let i0 = def_imp_nat0();
    let mut d1 = Dag::new(&[i0.meta()]);
    let t1 = d1.leaf(OP_NAT);
    let b1 = d1.konst(0, &[]);
    let i1 = d1.def_imp(0, t1, b1);
    assert_eq!(i1.max_rank, 0);
    let mut dm = Dag::new(&[i0.meta(), i1.meta()]);
    let mt = dm.leaf(OP_NAT);
    let mb = dm.konst(1, &[]);
    let r = ok(&Slab::with_imports(vec![i0, i1], vec![dm.thm(0, mt, mb)]).bytes());
    assert_eq!(r.info[0].rank, 0);
}

#[test]
fn dag_503_uleb_5byte_with_zero_high_byte() {
    // 5-byte ULEB where b4 == 0x00 -> non-minimal -> DAG 503
    err(
        &bad_node(&[OP_VAR, 0x80, 0x80, 0x80, 0x80, 0x00]),
        503,
        0,
        1,
    );
}

#[test]
fn dag_504_uleb_5byte_max_u32_accepted_for_raw_check() {
    // Valid 5-byte ULEB for u32::MAX (0xFFFFFFFF) is NOT a 504; for OP_VAR it triggers DAG 509 (db_idx >= 65536).
    err(
        &bad_node(&[OP_VAR, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F]),
        509,
        0,
        1,
    );
}

#[test]
fn dag_509_inline_var_65535_accepted_as_syntax_then_unbound_513() {
    // db_idx = 65535 is the maximum legal inline Var; it passes 509 and fails 513 (unbound).
    let mut raw = vec![OP_SUCC];
    raw.extend(uleb(((256 + 65535) << 2) | 3));
    errc(&bad_node(&raw), 513, 0);
}

#[test]
fn dag_510_level_param_k_gt_64() {
    let mut raw = vec![OP_SORT, 0, 0];
    raw.extend(uleb(65));
    err(&bad_node_ua(64, &raw), 510, 0, 1);
}

#[test]
fn dag_511_level_c_eff_zero_with_params_is_valid() {
    // (0, [(0, 0), (1, 5)]) is canonical
    let mut d = Dag::new(&[]);
    let t = d.sort(
        0,
        &L {
            c: 0,
            t: vec![(0, 1), (1, 6)],
        },
    );
    let b = d.sort(
        0,
        &L {
            c: 0,
            t: vec![(0, 0), (1, 5)],
        },
    );
    ok(&Slab::new(vec![d.thm(2, t, b)]).bytes());
}

#[test]
fn dag_512_slice_lit_zero_len_at_arena_end_is_ok() {
    // word_off = 2, word_len = 0 with arena_word_count = 2 is valid (2 + 0 <= 2)
    let mut s = slab1(|d| {
        let t = d.leaf(OP_WSLICE);
        let b = d.slice_lit(2, 0, &[]);
        (t, b)
    });
    s.words = vec![10, 20];
    ok(&s.bytes());
}

#[test]
fn dag_inline_primitives_match_opcode_canon_hash() {
    // Verify that using inline `11`-tag `NAT` produces the exact same ClaimCID as `OP_NAT`.
    let s1 = slab1(|d| {
        let n = d.leaf(OP_NAT);
        (d.pi(n, n), d.lam(NAT, var(0)))
    });
    let s2 = slab1(|d| (d.pi(NAT, NAT), d.lam(NAT, var(0))));
    let r1 = ok(&s1.bytes());
    let r2 = ok(&s2.bytes());
    assert_eq!(r1.info[0].cid, r2.info[0].cid);
}

#[test]
fn infer_601_lift_level_subst_overflow() {
    // Polymorphic DEF with Lift.{0, p0 + 40000} instantiated at p0 = 30000 -> level_subst > 65534 -> INFER 601
    let mut di = Dag::new(&[]);
    let ty = di.sort(0, &lp(0, 40000));
    let body = di.lift(&lc(0), &lp(0, 40000), NAT);
    let i0 = di.def_imp(1, ty, body);
    let mut dm = Dag::new(&[i0.meta()]);
    let mt = dm.sort(0, &lc(1));
    let mb = dm.konst(0, &[lc(30000)]);
    errc(
        &Slab::with_imports(vec![i0], vec![dm.thm(0, mt, mb)]).bytes(),
        601,
        0,
    );
}

#[test]
fn infer_602_pair_sigma_ty_not_a_sort() {
    let b = slab1(|d| (d.leaf(OP_NAT), d.n(OP_PAIR, &[ZERO, ZERO, ZERO]))).bytes();
    errc(&b, 602, 0);
}

#[test]
fn infer_602_sup_iw_ty_not_a_sort() {
    let b = slab1(|d| (d.leaf(OP_NAT), d.n(OP_SUP, &[ZERO, ZERO, ZERO, ZERO]))).bytes();
    errc(&b, 602, 0);
}

#[test]
fn infer_602_idf_a_not_a_sort() {
    let b = slab1(|d| (d.sort(0, &lc(0)), d.n(OP_IDF, &[ZERO, ZERO, ZERO]))).bytes();
    errc(&b, 602, 0);
}

#[test]
fn infer_603_nat_rec_motive_not_pi() {
    let b = slab1(|d| {
        let s = d.lams(&[NAT, NAT], var(0));
        let r = d.n(OP_NAT_REC, &[NAT, ZERO, s, ZERO]);
        (d.leaf(OP_NAT), r)
    })
    .bytes();
    errc(&b, 603, 0);
}

#[test]
fn infer_603_w64_bin_rec_motive_not_pi() {
    let b = slab1(|d| {
        let w0 = d.w64(0);
        let r = d.n(OP_W64_BIN_REC, &[NAT, ZERO, ZERO, w0]);
        (d.leaf(OP_NAT), r)
    })
    .bytes();
    errc(&b, 603, 0);
}

#[test]
fn infer_607_lift_preserves_strict_stage() {
    // Lift.{0, 1} (EqS Nat 0 0) lives in Sort(S, 1), NOT Sort(F, 1) -> INFER 607
    let b = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let lt = d.lift(&lc(0), &lc(1), eq0);
        (d.sort(0, &lc(1)), lt)
    })
    .bytes();
    errc(&b, 607, 0);
}

#[test]
fn infer_607_mixed_pi_lives_in_strict_stage() {
    // (Nat -> EqS Nat 0 0) lives in Sort(S, 0), NOT Sort(F, 0) -> INFER 607
    let b = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let p = d.pi(NAT, eq0);
        (d.sort(0, &lc(0)), p)
    })
    .bytes();
    errc(&b, 607, 0);
}

#[test]
fn infer_607_mixed_sigma_lives_in_strict_stage() {
    // (Σ (_:Nat), EqS Nat 0 0) lives in Sort(S, 0), NOT Sort(F, 0) -> INFER 607
    let b = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let sg = d.n(OP_SIGMA, &[NAT, eq0]);
        (d.sort(0, &lc(0)), sg)
    })
    .bytes();
    errc(&b, 607, 0);
}

#[test]
fn infer_608_lift_level_mismatch_with_param() {
    // Lift.{p0 + 1, p0 + 2} (Sort(F, p0)): A has type Sort(F, p0 + 1), matches!
    let mut d = Dag::new(&[]);
    let sp = d.sort(0, &lp(0, 0));
    let lt = d.lift(&lp(0, 1), &lp(0, 2), sp);
    let ty = d.sort(0, &lp(0, 2));
    ok(&Slab::new(vec![d.thm(1, ty, lt)]).bytes());
    // Lift.{p0, p0 + 2} (Sort(F, p0)): A has type Sort(F, p0 + 1) != p0 -> INFER 608
    let mut d = Dag::new(&[]);
    let sp = d.sort(0, &lp(0, 0));
    let lt = d.lift(&lp(0, 0), &lp(0, 2), sp);
    let ty = d.sort(0, &lp(0, 2));
    errc(&Slab::new(vec![d.thm(1, ty, lt)]).bytes(), 608, 0);
}

#[test]
fn infer_609_ks_motive_not_sort() {
    let b = slab1(|d| {
        let eq0 = d.n(OP_EQS, &[NAT, ZERO, ZERO]);
        let p = d.lam(eq0, ZERO); // returns zero, not a Sort
        let rs = d.n(OP_REFL_S, &[NAT, ZERO]);
        let k = d.n(OP_K_S, &[NAT, ZERO, p, ZERO, rs]);
        (d.leaf(OP_NAT), k)
    })
    .bytes();
    errc(&b, 609, 0);
}

#[test]
fn conv_701_lift_max_level_mismatch() {
    // Lift.{1, 0} A == Lift.{1, 1} A (both have max=1), but Lift.{1, 2} A != Lift.{1, 1} A!
    let b = slab1(|d| {
        let s0 = d.sort(0, &lc(0));
        let l1 = d.lift(&lc(1), &lc(1), s0);
        let l2 = d.lift(&lc(1), &lc(2), s0);
        let s3 = d.sort(0, &lc(3));
        let eq = d.n(OP_IDF, &[s3, l1, l2]);
        let rf = d.n(OP_REFL_F, &[s3, l1]);
        (eq, rf)
    })
    .bytes();
    // Note: l1 : Sort(F, 1) and l2 : Sort(F, 2); in IdF s3 l1 l2, l1 doesn't even have type Sort(F, 3) -> CONV 701.
    errc(&b, 701, 0);
}

#[test]
fn conv_701_vm_state_has_no_definitional_eta() {
    // 2LTT §8.1: No VMState-eta in conv!
    let b = slab1(|d| {
        let pc = d.n(OP_VM_PC, &[var(0)]);
        let st = d.n(OP_VM_STATUS, &[var(0)]);
        let mut kids = vec![pc, st];
        for r in 0..16u8 {
            kids.push(d.vm_reg(r, var(0)));
        }
        kids.push(d.n(OP_VM_MEM, &[var(0)]));
        let mk = d.n(OP_MK_VM_STATE, &kids);
        let id = d.n(OP_IDF, &[VMSTATE, mk, var(0)]);
        let ty = d.pi(VMSTATE, id);
        let rf = d.n(OP_REFL_F, &[VMSTATE, var(0)]);
        let body = d.lam(VMSTATE, rf);
        (ty, body)
    })
    .bytes();
    errc(&b, 701, 0);
}

#[test]
fn conv_701_alu_sub_borrow_edge_case() {
    // 2LTT §8.2: sub_borrow(0, 2^64-1, 1) has sub_lo = 0, sub_bout = 1 (never wraps b+c!)
    let b = slab1(|d| {
        let w0 = d.w64(0);
        let wmax = d.w64(u64::MAX);
        let w1 = d.w64(1);
        let lo = d.n(OP_SUB_LO, &[w0, wmax, w1]);
        let bout = d.n(OP_SUB_BOUT, &[w0, wmax, w1]);
        let sum = d.n(OP_ADD_LO, &[lo, bout, w0]);
        (
            d.n(OP_IDF, &[WORD64, sum, w1]),
            d.n(OP_REFL_F, &[WORD64, w1]),
        )
    })
    .bytes();
    ok(&b);
    // claiming bout == 0 must fail CONV 701
    let b2 = slab1(|d| {
        let w0 = d.w64(0);
        let wmax = d.w64(u64::MAX);
        let w1 = d.w64(1);
        let bout = d.n(OP_SUB_BOUT, &[w0, wmax, w1]);
        (
            d.n(OP_IDF, &[WORD64, bout, w0]),
            d.n(OP_REFL_F, &[WORD64, w0]),
        )
    })
    .bytes();
    errc(&b2, 701, 0);
}

#[test]
fn conv_701_alu_shift_64_and_clz_0() {
    // shl(x, 64) == 0, shr(x, 64) == 0, clz(0) == 64, bit(x, 64) == false
    let b = slab1(|d| {
        let w0 = d.w64(0);
        let w64 = d.w64(64);
        let wmax = d.w64(u64::MAX);
        let s1 = d.n(OP_SHL, &[wmax, w64]);
        let s2 = d.n(OP_SHR, &[wmax, w64]);
        let c = d.n(OP_CLZ, &[w0]);
        let a1 = d.n(OP_ADD_LO, &[s1, s2, w0]);
        let a2 = d.n(OP_ADD_LO, &[a1, c, w0]);
        (
            d.n(OP_IDF, &[WORD64, a2, w64]),
            d.n(OP_REFL_F, &[WORD64, w64]),
        )
    })
    .bytes();
    ok(&b);
    let b2 = slab1(|d| {
        let w64 = d.w64(64);
        let wmax = d.w64(u64::MAX);
        let bit64 = d.n(OP_W64_BIT, &[wmax, w64]);
        (
            d.n(OP_IDF, &[BOOL, bit64, TRUE]),
            d.n(OP_REFL_F, &[BOOL, TRUE]),
        )
    })
    .bytes();
    errc(&b2, 701, 0);
}

#[test]
fn conv_701_slice_get_oob_is_zero_and_set_oob_is_noop() {
    let mut s = slab1(|d| {
        let sl = d.slice_lit(0, 1, &[77]);
        let w5 = d.w64(5);
        let w9 = d.w64(9);
        let w0 = d.w64(0);
        let w77 = d.w64(77);
        let g = d.n(OP_SLICE_GET, &[sl, w5]); // OOB -> 0
        let sl2 = d.n(OP_SLICE_SET, &[sl, w5, w9]); // OOB -> no-op
        let g0 = d.n(OP_SLICE_GET, &[sl2, w0]); // still 77
        let sum = d.n(OP_ADD_LO, &[g, g0, w0]);
        (
            d.n(OP_IDF, &[WORD64, sum, w77]),
            d.n(OP_REFL_F, &[WORD64, w77]),
        )
    });
    s.words = vec![77];
    ok(&s.bytes());
}

#[test]
fn conv_701_silvm_rd1_eq_rd2_tiebreak() {
    // 2LTT §8.3: when rd1 == rd2 on 2-output opcodes (0..3), rd2 wins!
    // MUL_WIDE rd1=0, rd2=0, rs1=1, rs2=2 with r1=2^32, r2=2^32 -> lo=0, hi=1 -> r0 must be 1!
    let prog_w = [ins(2, 0, 0, 1, 2, 0, 0)];
    let mut s = slab1(|d| {
        let prog = d.slice_lit(0, 1, &prog_w);
        let empty = d.slice_lit(0, 0, &[]);
        let w0 = d.w64(0);
        let w2_32 = d.w64(1u64 << 32);
        let w1 = d.w64(1);
        let st = d.n(
            OP_MK_VM_STATE,
            &[
                w0, w0, w0, w2_32, w2_32, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, empty,
            ],
        );
        let step = d.n(OP_SILVM_STEP, &[prog, empty, st]);
        let r0 = d.vm_reg(0, step);
        (
            d.n(OP_IDF, &[WORD64, r0, w1]),
            d.n(OP_REFL_F, &[WORD64, w1]),
        )
    });
    s.words = prog_w.to_vec();
    ok(&s.bytes());
}

#[test]
fn conv_701_silvm_idle_status_does_not_step() {
    // status == 1 (HALT_OK) -> silvm_step returns st unchanged and charges 0 vm_steps!
    let prog_w = [ins(18, 0, 0, 0, 0, 0, 99)];
    let mut s = slab1(|d| {
        let prog = d.slice_lit(0, 1, &prog_w);
        let empty = d.slice_lit(0, 0, &[]);
        let w0 = d.w64(0);
        let w1 = d.w64(1);
        let st = d.n(
            OP_MK_VM_STATE,
            &[
                w0, w1, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, w0, empty,
            ],
        );
        let step = d.n(OP_SILVM_STEP, &[prog, empty, st]);
        let r0 = d.vm_reg(0, step);
        (
            d.n(OP_IDF, &[WORD64, r0, w0]),
            d.n(OP_REFL_F, &[WORD64, w0]),
        )
    });
    s.words = prog_w.to_vec();
    let r = ok(&s.bytes());
    assert_eq!(r.vm_steps, 0);
}

#[test]
fn edge_def_item_cid_hashes_both_type_and_body() {
    // Two DEF items with the same type `Nat` and different bodies (`zero` vs `succ zero`) must have different DefCIDs.
    let mut d0 = Dag::new(&[]);
    let t0 = d0.leaf(OP_NAT);
    let b0 = d0.leaf(OP_ZERO);
    let m0 = d0.item(1, 0, t0, b0);
    let mut d1 = Dag::new(&[]);
    let t1 = d1.leaf(OP_NAT);
    let b1 = d1.n(OP_SUCC, &[ZERO]);
    let m1 = d1.item(1, 0, t1, b1);
    let s = Slab::new(vec![m0, m1]);
    let r = ok(&s.bytes());
    assert_eq!(r.items, 2);
    assert_eq!(r.info[0].kind, 1);
    assert_eq!(r.info[1].kind, 1);
    assert_eq!(r.info[0].cid, s.items[0].cid);
    assert_eq!(r.info[1].cid, s.items[1].cid);
    assert_ne!(r.info[0].cid, r.info[1].cid);
}

#[test]
fn edge_thm_item_cid_is_proof_irrelevant() {
    // Two THM items with the same type `Nat` and different proof bodies (`zero` vs `succ zero`) must have IDENTICAL ClaimCIDs!
    let mut d0 = Dag::new(&[]);
    let t0 = d0.leaf(OP_NAT);
    let b0 = d0.leaf(OP_ZERO);
    let m0 = d0.thm(0, t0, b0);
    let mut d1 = Dag::new(&[]);
    let t1 = d1.leaf(OP_NAT);
    let b1 = d1.n(OP_SUCC, &[ZERO]);
    let m1 = d1.thm(0, t1, b1);
    let s = Slab::new(vec![m0, m1]);
    let r = ok(&s.bytes());
    assert_eq!(r.info[0].cid, r.info[1].cid);
}
