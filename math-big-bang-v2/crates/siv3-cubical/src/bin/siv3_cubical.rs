//! `siv3-cubical`: standalone Checker B-Cubical CLI matching SLIR-v3 CLI ABI.
mod sys;

use siv3_cubical::{Err, SlabRead, blake3, verify, verify_traced};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn err_line(e: &Err) -> ! {
    println!("ERR {} {} {} {}", e.phase(), e.code, e.item, e.node);
    std::process::exit(e.exit())
}

fn io_err(code: u16) -> ! {
    err_line(&Err::new(code, 0, 0))
}

fn opt<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1))
        .map(String::as_str)
}

fn parse_nonce(s: &str) -> Option<[u8; 16]> {
    let ok = s.len() == 32 && s.bytes().all(|c| c.is_ascii_hexdigit());
    ok.then(|| core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap_or(0)))
}

/// Dynamic L3 CCX discovery; pin the thread and assert it runs inside its CCX mask.
fn ccx_assert(req: Option<usize>) -> Result<(), u16> {
    let masks = sys::l3_masks();
    let (g, n) = sys::current_processor();
    let t = match req {
        Some(0) => None,
        Some(m) => masks
            .iter()
            .find(|g| m & !g.0 == 0)
            .map(|g| sys::GroupAffinity(m, g.1, [0; 3])),
        None => masks
            .iter()
            .find(|a| a.1 == g && a.0 >> n & 1 == 1)
            .copied(),
    }
    .ok_or(106u16)?;
    if !sys::pin_thread(&t) {
        return Err(106);
    }
    let (g2, n2) = sys::current_processor();
    if g2 != t.1 || t.0 >> n2 & 1 == 0 {
        Err(106)
    } else {
        Ok(())
    }
}

fn cmd_verify(args: &[String]) {
    let Some(path) = args.first().filter(|a| !a.starts_with("--")) else {
        io_err(101)
    };
    let (mut nonce, mut ccx, mut i) = (None, None, 1usize);
    while i < args.len() {
        let Some(v) = args.get(i + 1) else {
            io_err(101)
        };
        match args[i].as_str() {
            "--nonce" if nonce.is_none() => {
                nonce = Some(parse_nonce(v).unwrap_or_else(|| io_err(101)))
            }
            "--ccx" | "--expect-ccx" if ccx.is_none() => {
                let s = v.trim_start_matches("0x").trim_start_matches("0X");
                ccx = Some(usize::from_str_radix(s, 16).unwrap_or_else(|_| io_err(101)));
            }
            "--cas" => {}
            _ => io_err(101),
        }
        i += 2;
    }
    let Some(nonce) = nonce else { io_err(101) };
    let src = sys::Unbuffered::open(path).unwrap_or_else(|c| io_err(c));
    let work = move || {
        ccx_assert(ccx).map_err(|c| Err::new(c, 0, 0))?;
        verify(&src, &nonce)
    };
    match std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(work)
        .map(|h| h.join())
    {
        Ok(Ok(Ok(r))) => println!("OK {} {} {}", hex(&r.rn), r.items, r.vm_steps),
        Ok(Ok(Err(e))) => err_line(&e),
        _ => io_err(105),
    }
}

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

fn cmd_inspect(args: &[String]) -> i32 {
    let Some(path) = args.first() else {
        return 3;
    };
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
                    "  verified item[{k}] cid={cid} rank={} caps={} vm_summary={:016x}",
                    m.rank, m.caps, m.vm_summary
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

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(cmd) = args.first() else { io_err(101) };
    let r = &args[1..];
    match cmd.as_str() {
        "verify" => cmd_verify(r),
        "inspect" => std::process::exit(cmd_inspect(r)),
        _ => io_err(101),
    }
}
