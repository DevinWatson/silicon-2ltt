use siv3_kernel::verify;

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

fn run() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../units/golden/");
    let man = std::fs::read_to_string(format!("{root}MANIFEST.json")).unwrap();
    let mut fails = Vec::new();
    let mut ok = 0;
    for chunk in man.split("\"id\": \"G").skip(1) {
        let id = format!("G{}", &chunk[..3]);
        let bytes = std::fs::read(format!("{root}{id}.slab")).unwrap();
        let exp_cids = vals(chunk, "cid");
        let exp_root = vals(chunk, "content_merkle_root");
        let b2 = bytes.clone();
        let h = std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || verify(&b2[..], &[0u8; 16]));
        let res = match h.unwrap().join() {
            Ok(r) => r,
            Err(_) => {
                fails.push(format!("{id}: PANIC"));
                continue;
            }
        };
        match res {
            Ok(r) => {
                let cids: Vec<String> = r.info.iter().map(|m| hex(&m.cid)).collect();
                if hex(&r.merkle) != exp_root[0] {
                    fails.push(format!("{id}: merkle mismatch"));
                } else if cids != exp_cids {
                    fails.push(format!("{id}: cid mismatch"));
                } else {
                    ok += 1;
                    println!("{id} OK {} {} {}", hex(&r.rn), r.items, r.vm_steps);
                }
            }
            Err(e) => fails.push(format!(
                "{id}: ERR {} {} {} {}",
                e.phase(),
                e.code,
                e.item,
                e.node
            )),
        }
    }
    println!("golden ok = {ok}/64");
    assert!(fails.is_empty(), "failures:\n{}", fails.join("\n"));
    assert_eq!(ok, 64);
}

#[test]
#[cfg_attr(miri, ignore)]
fn golden_64() {
    run();
}

#[test]
fn golden_miri_subset() {
    let man = include_str!("../../../units/golden/MANIFEST.json");
    // Representative subset across universes, large IW, SilVM-0 (0 & 87 steps), ALU IdF, Zone-B.
    // (G060 runs in `golden_64` natively; omitted from Miri due to ~100m Tree-Borrows interpreter cost.)
    let cases: [(&str, &[u8]); 6] = [
        ("G001", include_bytes!("../../../units/golden/G001.slab")),
        ("G029", include_bytes!("../../../units/golden/G029.slab")),
        ("G048", include_bytes!("../../../units/golden/G048.slab")),
        ("G049", include_bytes!("../../../units/golden/G049.slab")),
        ("G056", include_bytes!("../../../units/golden/G056.slab")),
        ("G061", include_bytes!("../../../units/golden/G061.slab")),
    ];
    for (id, bytes) in cases {
        let chunk = man.split(&format!("\"id\": \"{id}\"")).nth(1).unwrap();
        let chunk = chunk.split("\"id\": \"").next().unwrap();
        let exp_cids = vals(chunk, "cid");
        let exp_root = vals(chunk, "content_merkle_root");
        let r = verify(bytes, &[0u8; 16]).unwrap_or_else(|e| panic!("{id}: {e:?}"));
        let cids: Vec<String> = r.info.iter().map(|m| hex(&m.cid)).collect();
        assert_eq!(hex(&r.merkle), exp_root[0], "{id} merkle");
        assert_eq!(cids, exp_cids, "{id} cids");
    }
}
