//! Module-A 64-golden bit-exact parity test against MANIFEST.json and Phase-1 `siv3.exe`.
use siv3_cubical::verify;
use std::process::Command;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn vals(chunk: &str, key: &str) -> Vec<String> {
    let pat = format!("\"{key}\": \"");
    chunk
        .split(&pat)
        .skip(1)
        .map(|s| s[..s.find('"').unwrap()].to_string())
        .collect()
}

#[test]
fn golden_moda_64_parity() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../units/golden/");
    let man = std::fs::read_to_string(format!("{root}MANIFEST.json")).unwrap();
    let siv3_a = r"E:\math-big-bang-v2\cargo-target\release\siv3.exe";
    let siv3_b = r"E:\math-big-bang-v2\cargo-target-cubical\release\siv3-cubical.exe";
    let has_cli = std::path::Path::new(siv3_a).exists() && std::path::Path::new(siv3_b).exists();
    let nonce_hex = "00112233445566778899aabbccddeeff";
    let mut nonce = [0u8; 16];
    for i in 0..16 {
        nonce[i] = u8::from_str_radix(&nonce_hex[2 * i..2 * i + 2], 16).unwrap();
    }
    let mut count = 0usize;
    for chunk in man.split("\"id\": \"G").skip(1) {
        let id = format!("G{}", &chunk[..3]);
        let path = format!("{root}{id}.slab");
        let bytes = std::fs::read(&path).unwrap();
        let exp_cids = vals(chunk, "cid");
        let exp_root = vals(chunk, "content_merkle_root");
        let r = std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || verify(&bytes[..], &nonce))
            .unwrap()
            .join()
            .unwrap()
            .unwrap_or_else(|e| panic!("{id}: {e:?}"));
        let cids: Vec<String> = r.info.iter().map(|m| hex(&m.cid)).collect();
        assert_eq!(hex(&r.merkle), exp_root[0], "{id} merkle");
        assert_eq!(cids, exp_cids, "{id} cids");
        if has_cli {
            let out_a = Command::new(siv3_a)
                .args(["verify", &path, "--nonce", nonce_hex])
                .output()
                .unwrap();
            let out_b = Command::new(siv3_b)
                .args(["verify", &path, "--nonce", nonce_hex])
                .output()
                .unwrap();
            assert_eq!(out_a.status.code(), Some(0), "{id} siv3.exe exit");
            assert_eq!(out_b.status.code(), Some(0), "{id} siv3-cubical.exe exit");
            assert_eq!(
                String::from_utf8_lossy(&out_a.stdout).trim(),
                String::from_utf8_lossy(&out_b.stdout).trim(),
                "{id} CLI parity"
            );
        }
        count += 1;
    }
    assert_eq!(count, 64);
}
