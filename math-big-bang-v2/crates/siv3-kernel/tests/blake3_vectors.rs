use siv3_kernel::blake3;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn field<'a>(line: &'a str, name: &str) -> &'a str {
    let i = line.find(&format!("\"{name}\": ")).unwrap() + name.len() + 4;
    let r = line[i..].trim_start_matches('"');
    let e = r.find(|c| c == '"' || c == ',' || c == '}').unwrap();
    &r[..e]
}

#[test]
fn official_vectors() {
    let s = include_str!("../../../units/blake3_vectors.json");
    let key: [u8; 32] = b"whats the Elvish word for friend".to_owned();
    let ctx = "BLAKE3 2019-12-27 16:29:52 test vectors context";
    let mut n = 0;
    for l in s.lines().filter(|l| l.contains("\"input_len\"")) {
        let len: usize = field(l, "input_len").parse().unwrap();
        let d: Vec<u8> = (0..len).map(|i| (i % 251) as u8).collect();
        assert_eq!(hex(&blake3::hash(&d)), field(l, "hash"), "hash {len}");
        assert_eq!(
            hex(&blake3::keyed(&key, &d)),
            field(l, "keyed_hash"),
            "keyed {len}"
        );
        assert_eq!(
            hex(&blake3::derive(ctx, &d)),
            field(l, "derive_key"),
            "derive {len}"
        );
        n += 1;
    }
    assert_eq!(n, 9);
}
