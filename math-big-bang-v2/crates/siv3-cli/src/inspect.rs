//! `siv3 inspect`: non-TCB viewer for Zone A, Zone B and optional VM traces.
use crate::opt;
use siv3_kernel::{Err, SlabRead, blake3, verify_traced};

fn le(b: &[u8], o: usize, n: usize) -> u64 {
    b.get(o..o + n)
        .map_or(0, |s| s.iter().rev().fold(0u64, |a, &x| a << 8 | x as u64))
}

fn dir(b: &[u8], base: usize, count: usize, rel: usize, what: &str) {
    for i in 0..count {
        let o = base + 16 * i;
        let (t, of, ln) = (le(b, o, 2), rel + le(b, o + 4, 4) as usize, le(b, o + 8, 4));
        println!("  {what} tlv[{i}] tag=0x{t:04X} off={of} len={ln}");
    }
}

pub fn run(args: &[String]) -> i32 {
    let Some(path) = args.first() else { return 3 };
    let Ok(b) = std::fs::read(path) else {
        println!("ERR IO 102 0 0");
        return 3;
    };
    if b.len() < 64 {
        println!("ERR IO 103 0 0");
        return 3;
    }
    let (zl, mc, tc) = (
        le(&b, 24, 4) as usize,
        le(&b, 28, 4) as usize,
        le(&b, 32, 2) as usize,
    );
    let (pr, fl, cp) = (le(&b, 8, 4), le(&b, 12, 4), le(&b, 16, 8));
    println!(
        "file_len={} zone_a_len={zl} item_count={mc} tlv_count={tc}",
        b.len()
    );
    println!("proto=0x{pr:X} flags=0x{fl:X} slab_caps={cp}");
    dir(&b, 64, tc.min(64), 0, "A");
    let want = opt(args, "--item").and_then(|m| m.parse::<u32>().ok());
    let t6 = (0..tc.min(64))
        .map(|i| 64 + 16 * i)
        .find(|&o| le(&b, o, 2) == 6)
        .map(|o| le(&b, o + 4, 4) as usize);
    for k in (0..mc.min(1 << 16)).filter(|k| want.is_none_or(|w| w as usize == *k)) {
        let Some(o) = t6.map(|t| t + 64 * k).filter(|o| o + 64 <= b.len()) else {
            break;
        };
        let kd = if le(&b, o, 4) & 3 == 0 { "THM" } else { "DEF" };
        let (u, n, tr, br) = (
            le(&b, o + 4, 2),
            le(&b, o + 32, 4),
            le(&b, o + 36, 4),
            le(&b, o + 40, 4),
        );
        println!("  item[{k}] {kd} univ={u} nodes={n} type_root={tr} body_root={br}");
    }
    if zl >= 64 && b.len() >= zl + 64 && &b[zl..zl + 4] == b"SZB3" {
        let ok = blake3::derive("SLIR3:SLAB", &b[..zl]) == b[zl + 16..zl + 48];
        let (bl, btc) = (le(&b, zl + 4, 4), le(&b, zl + 8, 4));
        println!("zone_b: len={bl} tlv_count={btc} merkle_match={ok}");
        dir(&b, zl + 64, btc.min(64) as usize, zl, "B");
    }
    let trace = args.iter().any(|a| a == "--trace-vm");
    let max = opt(args, "--max-steps")
        .and_then(|m| m.parse().ok())
        .unwrap_or(64);
    let tr = trace.then_some((want.unwrap_or(0), max));
    let _ = SlabRead::len(&b[..]);
    let (r, rows) = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || verify_traced(&b[..], &[0u8; 16], tr))
        .and_then(|h| h.join().map_err(|_| std::io::Error::other("")))
        .unwrap_or_else(|_| (Err(Err::new(105, 0, 0)), Vec::new()));
    match r {
        Ok(r) => {
            for (k, m) in r
                .info
                .iter()
                .enumerate()
                .filter(|(k, _)| want.is_none_or(|w| w as usize == *k))
            {
                let cid: String = m.cid.iter().map(|x| format!("{x:02x}")).collect();
                println!(
                    "  verified item[{k}] cid={cid} rank={} vm_summary={:016x}",
                    m.rank, m.vm_summary
                );
            }
        }
        Err(e) => println!(
            "  verify: ERR {} {} {} {}",
            e.phase(),
            e.code,
            e.item,
            e.node
        ),
    }
    for (i, t) in rows.iter().enumerate() {
        println!(
            "  trace[{i}] node={} pc={} status={} op={} r={:x?}",
            t.node, t.pc, t.status, t.op, t.regs
        );
    }
    0
}
