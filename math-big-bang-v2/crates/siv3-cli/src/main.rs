//! `siv3`: standalone Checker B CLI (verify / inspect / cas-check / rollback).
mod inspect;
mod sys;

use siv3_kernel::{Err, verify};
use std::path::Path;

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

pub fn opt<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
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

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(cmd) = args.first() else { io_err(101) };
    let r = &args[1..];
    let cas = || Path::new(opt(r, "--cas").unwrap_or_else(|| io_err(101)));
    match cmd.as_str() {
        "verify" => cmd_verify(r),
        "inspect" => std::process::exit(inspect::run(r)),
        "cas-check" => match siv3_wire::cas_check(cas()) {
            Ok(rep) => {
                rep.issues.iter().for_each(|i| println!("ISSUE {i:?}"));
                rep.warnings.iter().for_each(|w| println!("WARN {w}"));
                println!("{}", if rep.is_clean() { "CLEAN" } else { "DIRTY" });
                std::process::exit(if rep.is_clean() { 0 } else { 1 });
            }
            Err(e) => {
                println!("ERR IO {e}");
                std::process::exit(3);
            }
        },
        "rollback" => {
            let ep = opt(r, "--epoch")
                .and_then(|s| s.parse::<u32>().ok())
                .unwrap_or_else(|| io_err(101));
            match siv3_wire::rollback(cas(), ep) {
                Ok(rep) => println!("ROLLED_BACK {rep:?}"),
                Err(e) => {
                    println!("ERR ROLLBACK {e}");
                    std::process::exit(1);
                }
            }
        }
        _ => io_err(101),
    }
}
