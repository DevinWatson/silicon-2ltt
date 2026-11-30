#![forbid(unsafe_code)]
//! sbb-v4-gen: REAL Lean-kernel -> `.ixe` -> `.sat4` producer and full bundle driver for silicon-big-bang-20261118.
//!
//! Pipeline (every stage is an existing inspected tool; this crate only wires them and adds the missing front end):
//!   1. `lean4export` NDJSON (format 3.1.0)  --lexport-->  `ix_common::env::Env`   (strict port of `Ix/LeanExport.lean`)
//!   2. `ix_compile::compile_env`            -->  Ixon environment  -->  `<out>/sbb.ixe`   (same recipe as `rs_compile_env`)
//!   3. work-item selection by constant name (`SiliconBigBang.*` + optional dependency closure) via
//!      `ix_kernel::anon_work::build_artifact_work`
//!   4. `atom-emit --format v4 --items-file` : the unchanged Ix Rust kernel emits genuine `.sat4` units + `units.jsonl`
//!   5. `v4check` (table level) and `atom-importer bundle-check` (checker + assumption A2 against the `.ixe`)
//!   6. adversarial tests: 4 standalone `.sat4` byte mutants (m00..m03) + a bundle-level tamper (m04) + a DEPS-level tamper (m05)
//! No floating point is used anywhere in this crate or its outputs.

mod json;
mod lexport;

use bignat::Nat;
use ix_common::address::Address;
use ix_common::env::{ConstantInfo, Expr, ExprData, Level, LevelData};
use ix_compile::compile::{CompileOptions, compile_env_with_options};
use ix_kernel::anon_work::{AnonWorkItem, build_artifact_work};
use ix_kernel::role_admission::ArtifactSource;
use ixon::env::Env as IxonEnv;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

const DISCLAIMER: &str = "Finite and fixed-width results say nothing about the zeros of zeta(s) or L(s, chi) over Q; no route to RH or GRH is claimed.";

struct Cfg {
    ndjson: PathBuf,
    evidence: PathBuf,
    out: PathBuf,
    emit: PathBuf,
    importer: PathBuf,
    v4check: PathBuf,
    workers: usize,
    prefix: String,
    with_deps: bool,
    max_items: Option<usize>,
}

fn usage() -> ! {
    eprintln!(
        "usage: sbb-v4-gen <export.ndjson> <evidence_dir> <out_bundle_dir> [--emit atom-emit.exe] [--importer atom-importer.exe]\n\
         \x20      [--v4check v4check.exe] [--workers N] [--prefix SiliconBigBang.] [--no-deps] [--max-items N]\n\
         <out_bundle_dir> must not exist; it receives sbb.ixe, names.jsonl, items.txt, emit/, check/, bundle-check/, mutants/, summary json."
    );
    std::process::exit(2)
}

fn sha256_hex(b: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(b);
    h.finalize().iter().map(|x| format!("{x:02x}")).collect()
}

fn sha256_file(p: &Path) -> String {
    sha256_hex(&fs::read(p).unwrap_or_else(|e| panic!("read {}: {e}", p.display())))
}

fn parse_args() -> Cfg {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 4 {
        usage()
    }
    let mut c = Cfg {
        ndjson: PathBuf::from(&a[1]),
        evidence: PathBuf::from(&a[2]),
        out: PathBuf::from(&a[3]),
        emit: PathBuf::from("E:/silicon-big-bang-20261118/cargo_target_emit/release/atom-emit.exe"),
        importer: PathBuf::from("E:/silicon-big-bang-20261118/cargo_target_imp/release/atom-importer.exe"),
        v4check: PathBuf::from("E:/silicon-big-bang-20261118/cargo_target/release/v4check.exe"),
        workers: 4,
        prefix: "SiliconBigBang.".to_string(),
        with_deps: true,
        max_items: None,
    };
    let mut i = 4;
    while i < a.len() {
        let flag = a[i].clone();
        let mut take = || -> String {
            i += 1;
            a.get(i).cloned().unwrap_or_else(|| usage())
        };
        match flag.as_str() {
            "--emit" => c.emit = PathBuf::from(take()),
            "--importer" => c.importer = PathBuf::from(take()),
            "--v4check" => c.v4check = PathBuf::from(take()),
            "--workers" => c.workers = take().parse().unwrap_or_else(|_| usage()),
            "--prefix" => c.prefix = take(),
            "--no-deps" => c.with_deps = false,
            "--max-items" => c.max_items = Some(take().parse().unwrap_or_else(|_| usage())),
            _ => usage(),
        }
        i += 1;
    }
    c
}

fn now_ms() -> u128 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_millis()).unwrap_or(0)
}

/// Run a command, capture stdout/stderr into `<log_base>.out/.err`, return the exit code.
fn run(cmd: &mut Command, log_base: &Path) -> i32 {
    let out = cmd.output().unwrap_or_else(|e| panic!("spawn {:?}: {e}", cmd.get_program()));
    fs::write(log_base.with_extension("out"), &out.stdout).ok();
    fs::write(log_base.with_extension("err"), &out.stderr).ok();
    out.status.code().unwrap_or(-1)
}

fn kind_of(ci: &ix_common::env::ConstantInfo) -> &'static str {
    ci.kind_name()
}

fn level_is(l: &Level, n: u32) -> bool {
    match (l.as_data(), n) {
        (LevelData::Zero(_), 0) => true,
        (LevelData::Succ(i, _), k) if k > 0 => level_is(i, k - 1),
        _ => false,
    }
}

fn is_const(e: &Expr, name: &str, lvl: Option<u32>) -> bool {
    match e.as_data() {
        ExprData::Const(n, us, _) => n.pretty() == name && match lvl {
            None => us.is_empty(),
            Some(k) => us.len() == 1 && level_is(&us[0], k),
        },
        _ => false,
    }
}

fn is_bvar(e: &Expr, k: u8) -> bool {
    matches!(e.as_data(), ExprData::Bvar(x, _) if *x == Nat::from_le_bytes(&[k]))
}

fn is_app2(e: &Expr) -> Option<(&Expr, &Expr, &Expr)> {
    match e.as_data() {
        ExprData::App(f, b, _) => match f.as_data() {
            ExprData::App(h, a, _) => Some((h, a, b)),
            _ => None,
        },
        _ => None,
    }
}

/// Structural check (binder names and binder infos ignored) that `ty` is exactly the kernel type of `propext`:
/// `forall (a b : Prop), Iff a b -> @Eq.{1} Prop a b`.
fn is_propext_type(ty: &Expr) -> bool {
    let ExprData::ForallE(_, ta, r1, _, _) = ty.as_data() else { return false };
    let ExprData::ForallE(_, tb, r2, _, _) = r1.as_data() else { return false };
    let ExprData::ForallE(_, th, concl, _, _) = r2.as_data() else { return false };
    let is_prop = |e: &Expr| matches!(e.as_data(), ExprData::Sort(l, _) if level_is(l, 0));
    if !(is_prop(ta) && is_prop(tb)) {
        return false;
    }
    // hypothesis (context [a, b]): Iff a b  with a = bvar 1, b = bvar 0
    let hyp_ok = matches!(is_app2(th), Some((h, a, b)) if is_const(h, "Iff", None) && is_bvar(a, 1) && is_bvar(b, 0));
    // conclusion (context [a, b, h]): @Eq.{1} Prop a b  with a = bvar 2, b = bvar 1
    let concl_ok = match concl.as_data() {
        ExprData::App(f, b, _) => match f.as_data() {
            ExprData::App(g, a, _) => match g.as_data() {
                ExprData::App(eq, sort, _) => is_const(eq, "Eq", Some(1)) && is_prop(sort) && is_bvar(a, 2) && is_bvar(b, 1),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    };
    hyp_ok && concl_ok
}

fn main() {
    let cfg = parse_args();
    let h = std::thread::Builder::new().stack_size(1 << 30).spawn(move || real_main(cfg)).expect("spawn main thread");
    std::process::exit(h.join().unwrap_or(1));
}

fn real_main(cfg: Cfg) -> i32 {
    let t0 = now_ms();
    if cfg.out.exists() {
        eprintln!("refusing: output dir {} already exists", cfg.out.display());
        return 2;
    }
    fs::create_dir_all(&cfg.out).expect("create out");
    let log = |m: &str| eprintln!("[sbb-v4-gen +{}ms] {m}", now_ms() - t0);

    // ---- 1. NDJSON -> Env ----
    log(&format!("reading {}", cfg.ndjson.display()));
    let im = match lexport::import_file(&cfg.ndjson) {
        Ok(i) => i,
        Err(e) => {
            eprintln!("export refused: {e}");
            return 1;
        }
    };
    log(&format!("{} declarations from Lean {} ({}), {} syntax mdata dropped", im.constants.len(), im.lean_version, im.lean_githash, im.dropped_syntax_mdata));
    let sbb_kinds: BTreeMap<String, &'static str> =
        im.constants.iter().filter(|(n, _)| n.pretty().starts_with(&cfg.prefix)).map(|(n, c)| (n.pretty(), kind_of(c))).collect();
    let lean_env = Arc::new(lexport::to_env(&im));

    // ---- 2. compile -> .ixe ----
    log("compiling to Ixon");
    let stt = match compile_env_with_options(&lean_env, CompileOptions::default()) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("compile failed: {e:?}");
            return 1;
        }
    };
    let ungrounded: Vec<(String, String)> = stt.ungrounded.iter().map(|e| (e.key().pretty(), e.value().clone())).collect();
    let mut const_addrs: Vec<Address> = stt.env.consts.iter().map(|e| e.key().clone()).collect();
    const_addrs.sort_unstable();
    let root = ixon::merkle::merkle_root_canonical_sorted(&const_addrs).unwrap_or_else(ixon::merkle::zero_address);
    let ixe_path = cfg.out.join("sbb.ixe");
    let tmp = cfg.out.join("sbb.ixe.tmp");
    let bytes = stt.env.put_file_with_header(&tmp, &const_addrs, &root).expect("serialize ixe");
    fs::rename(&tmp, &ixe_path).expect("rename ixe");
    log(&format!("wrote sbb.ixe: {bytes} bytes, {} consts, {} ungrounded", const_addrs.len(), ungrounded.len()));

    // name -> address (named constants)
    let mut name_addr: BTreeMap<String, Address> = BTreeMap::new();
    for e in stt.name_to_addr.iter() {
        name_addr.insert(e.key().pretty(), e.value().clone());
    }
    drop(stt);
    drop(lean_env);

    // ---- 2b. propext role binding (SOUND FALLBACK) ----
    // The Ix kernel admits the standard axioms (propext / Classical.choice / Quot.sound) only through a genuine
    // `ixon::env::RoleBinding` (RoleTable v3) attached to the .ixe; that table also forces binding and admitting all 26
    // prelude roles (Eq, Nat, PUnit, Empty, False, quotient package, ...) plus ~50 evidenced Nat/Int/String operations,
    // so a hand-built partial table would refuse every unit. `ArtifactSource::snapshot` on this Init-only export therefore
    // yields `role_binding = false` (no binding is attached). Instead of attaching an unadmitted table, we do what
    // the importer documents: verify the exact kernel type of the constant named `propext` in this very export and pass its
    // content address as `--std-axioms` to `atom-importer bundle-check`; the importer then classifies exactly that address.
    let mut std_axioms: Vec<String> = Vec::new();
    let mut propext_note = String::from("not found in export");
    let mut propext_addr_hex = String::new();
    let mut propext_type_exact = false;
    if let Some((_, ci)) = im.constants.iter().find(|(n, _)| n.pretty() == "propext") {
        let is_axiom = matches!(ci, ConstantInfo::AxiomInfo(_));
        let exact = is_axiom && is_propext_type(ci.get_type());
        propext_type_exact = exact;
        if let Some(a) = name_addr.get("propext") {
            propext_addr_hex = a.hex();
            if exact {
                std_axioms.push(a.hex());
                propext_note = "axiom `propext` with the exact kernel type forall (a b : Prop), Iff a b -> @Eq.{1} Prop a b; address passed as --std-axioms (no ixon RoleBinding attached: the binding needs all 26 prelude roles + evidenced operations)".to_string();
            } else {
                propext_note = format!("constant `propext` is an axiom: {is_axiom}, type matches the kernel type of propext: false; NOT classified as standard");
            }
        } else {
            propext_note = "propext has no address in the compiled environment".to_string();
        }
    }
    log(&format!("propext: {propext_note} ({propext_addr_hex})"));
    let std_ax_arg: String = std_axioms.join(",");

    // ---- 3. work items ----
    log("loading sbb.ixe (anon) and enumerating work items");
    let env = IxonEnv::get_anon_mmap(&ixe_path).expect("load ixe");
    let source = ArtifactSource::snapshot(&env).expect("snapshot");
    let work = build_artifact_work(&source).expect("work");
    let mut addr_item: HashMap<[u8; 32], usize> = HashMap::new();
    for (i, w) in work.iter().enumerate() {
        for a in w.proven_targets() {
            addr_item.insert(*a.as_bytes(), i);
        }
    }
    let mut selected: Vec<usize> = Vec::new();
    let mut seen: HashSet<usize> = HashSet::new();
    let mut sbb_missing = 0u64;
    let mut names_rows = Vec::new();
    let mut sbb_items: HashSet<usize> = HashSet::new();
    for (name, kind) in &sbb_kinds {
        match name_addr.get(name).and_then(|a| addr_item.get(a.as_bytes())) {
            Some(&i) => {
                sbb_items.insert(i);
                if seen.insert(i) {
                    selected.push(i);
                }
                names_rows.push(format!(
                    "{{\"name\":{},\"kind\":{},\"address\":{},\"work_item\":{i}}}",
                    json::esc(name),
                    json::esc(kind),
                    json::esc(&name_addr[name].hex())
                ));
            }
            None => {
                sbb_missing += 1;
                names_rows.push(format!("{{\"name\":{},\"kind\":{},\"address\":null,\"work_item\":null}}", json::esc(name), json::esc(kind)));
            }
        }
    }
    let sbb_item_count = selected.len();
    if cfg.with_deps {
        // transitive closure over constant refs, at work-item level
        let mut queue: Vec<usize> = selected.clone();
        while let Some(i) = queue.pop() {
            let base: &Address = match &work[i] {
                AnonWorkItem::Standalone { addr } => addr,
                AnonWorkItem::Block { block_addr, .. } => block_addr,
            };
            if let Some(c) = env.get_const(base) {
                for r in &c.refs {
                    if let Some(&j) = addr_item.get(r.as_bytes()) {
                        if seen.insert(j) {
                            selected.push(j);
                            queue.push(j);
                        }
                    }
                }
            }
        }
    }
    if let Some(m) = cfg.max_items {
        selected.truncate(m);
    }
    selected.sort_unstable();
    fs::write(cfg.out.join("names.jsonl"), names_rows.join("\n") + "\n").expect("names");
    fs::write(cfg.out.join("items.txt"), selected.iter().map(|i| i.to_string()).collect::<Vec<_>>().join("\n") + "\n").expect("items");
    log(&format!("{} SiliconBigBang names ({} missing a work item), {} SBB items, {} items selected of {}", sbb_kinds.len(), sbb_missing, sbb_item_count, selected.len(), work.len()));
    drop(source);
    drop(env);

    // optional cross-check against the evidence statement list
    let stmt = cfg.evidence.join("statements_sbb.jsonl");
    let mut stmt_listed = 0u64;
    let mut stmt_absent = 0u64;
    if let Ok(t) = fs::read_to_string(&stmt) {
        for l in t.lines().filter(|l| !l.is_empty()) {
            if let Ok(j) = json::parse(l) {
                if let Some(n) = j.get("name").and_then(|x| x.as_str()) {
                    stmt_listed += 1;
                    if !name_addr.contains_key(n) {
                        stmt_absent += 1;
                    }
                }
            }
        }
    }

    // ---- 4. atom-emit ----
    let emit_dir = cfg.out.join("emit");
    log("running atom-emit --format v4");
    let rc_emit = run(
        Command::new(&cfg.emit)
            .args(["--ixe", &ixe_path.to_string_lossy(), "--out", &emit_dir.to_string_lossy(), "--format", "v4", "--items-file"])
            .arg(cfg.out.join("items.txt"))
            .args(["--workers", &cfg.workers.to_string()]),
        &cfg.out.join("atom-emit"),
    );
    log(&format!("atom-emit exit {rc_emit}"));
    if rc_emit != 0 {
        return 3;
    }

    // ---- 5. v4check (table level) + bundle-check ----
    let tables = emit_dir.join("tables");
    let units = emit_dir.join("units.jsonl");
    let bc_dir = cfg.out.join("bundle-check");
    log("running atom-importer bundle-check");
    let rc_bc = run(
        Command::new(&cfg.importer)
            .args(["bundle-check", "--ixe"])
            .arg(&ixe_path)
            .arg("--tables")
            .arg(&tables)
            .arg("--records")
            .arg(&units)
            .arg("--out")
            .arg(&bc_dir)
            .args(["--workers", &cfg.workers.to_string()])
            .args(if std_ax_arg.is_empty() { vec![] } else { vec!["--std-axioms".to_string(), std_ax_arg.clone()] }),
        &cfg.out.join("bundle-check-run"),
    );
    log(&format!("bundle-check exit {rc_bc}"));

    // collect table files
    let mut table_files: Vec<PathBuf> = Vec::new();
    fn walk(d: &Path, out: &mut Vec<PathBuf>) {
        if let Ok(rd) = fs::read_dir(d) {
            let mut es: Vec<_> = rd.filter_map(|e| e.ok()).map(|e| e.path()).collect();
            es.sort();
            for p in es {
                if p.is_dir() {
                    walk(&p, out)
                } else if p.extension().is_some_and(|x| x == "sat4") {
                    out.push(p)
                }
            }
        }
    }
    walk(&tables, &mut table_files);

    // ---- 6. adversarial tests ----
    let mut_dir = cfg.out.join("mutants");
    fs::create_dir_all(&mut_dir).expect("mutants");
    let mut mutant_rows = Vec::new();
    let mut mutants_ok = 0u32;
    let base_unit = table_files.iter().find(|p| fs::metadata(p).map(|m| m.len() > 200).unwrap_or(false)).cloned();
    if let Some(bu) = &base_unit {
        let good = fs::read(bu).expect("read unit");
        let mk: Vec<(&str, Vec<u8>, &str)> = vec![
            ("m00_bad_magic.sat4", { let mut b = good.clone(); b[7] ^= 0x01; b }, "format refused (non-v4 magic)"),
            ("m01_flip_body_byte.sat4", { let mut b = good.clone(); let k = b.len() / 2; b[k] ^= 0xFF; b }, "checker rejects or refuses"),
            ("m02_header_budget_over_cap.sat4", { let mut b = good.clone(); b[28..32].copy_from_slice(&0x7FFF_FFFFu32.to_le_bytes()); b }, "budget above cap refused"),
            ("m03_truncated.sat4", good[..good.len() * 2 / 3].to_vec(), "truncated table refused"),
        ];
        for (name, b, expect) in &mk {
            let p = mut_dir.join(name);
            fs::write(&p, b).expect("write mutant");
            let rc = run(Command::new(&cfg.v4check).arg(&p), &mut_dir.join(name));
            let ok = rc != 0;
            if ok {
                mutants_ok += 1;
            }
            mutant_rows.push(format!(
                "{{\"file\":\"mutants/{name}\",\"sha256\":\"{}\",\"bytes\":{},\"expected\":{},\"v4check_exit\":{rc},\"rejected\":{ok}}}",
                sha256_hex(b),
                b.len(),
                json::esc(expect)
            ));
        }
        // m04: bundle-level tamper: copy the full tables dir, flip one byte of one table, bundle-check must fail (records bind sha256)
        let tdir = cfg.out.join("tamper_bundle");
        let t_tables = tdir.join("tables");
        let mut tampered_rel: Option<PathBuf> = None;
        for f in &table_files {
            let rel = f.strip_prefix(&tables).expect("rel");
            let dst = t_tables.join(rel);
            fs::create_dir_all(dst.parent().expect("parent")).expect("mkdir");
            fs::copy(f, &dst).expect("copy table");
            if tampered_rel.is_none() && f == bu {
                let mut b = fs::read(&dst).expect("read");
                let k = b.len() - 9;
                b[k] ^= 0x5A;
                fs::write(&dst, &b).expect("tamper");
                tampered_rel = Some(rel.to_path_buf());
            }
        }
        let rc4 = run(
            Command::new(&cfg.importer)
                .args(["bundle-check", "--ixe"])
                .arg(&ixe_path)
                .arg("--tables")
                .arg(&t_tables)
                .arg("--records")
                .arg(&units)
                .arg("--out")
                .arg(tdir.join("out"))
                .args(["--workers", "2"])
                .args(if std_ax_arg.is_empty() { vec![] } else { vec!["--std-axioms".to_string(), std_ax_arg.clone()] }),
            &mut_dir.join("m04_bundle_tampered_table"),
        );
        let ok4 = rc4 != 0;
        if ok4 {
            mutants_ok += 1;
        }
        mutant_rows.push(format!(
            "{{\"file\":\"tamper_bundle/tables/{}\",\"kind\":\"bundle-level: one byte of one table flipped, records bind sha256\",\"bundle_check_exit\":{rc4},\"rejected\":{ok4}}}",
            json::esc(&tampered_rel.map(|p| p.to_string_lossy().replace('\\', "/")).unwrap_or_default()).trim_matches('"')
        ));
        // m05: DEPS-level tamper against the environment: bundle-check the ORIGINAL tables against a DIFFERENT .ixe (m05 = sbb.ixe with one byte flipped in a blob/const region is
        // not stable); instead check against an .ixe that lacks the constants: the first fixture .ixe from the Ix test-suite.
        let other = PathBuf::from("C:/Users/devin/Desktop/math/external/ix/crates/kernel/tests/fixtures/serialized_units/family-good.ixe");
        if other.exists() {
            let rc5 = run(
                Command::new(&cfg.importer)
                    .args(["bundle-check", "--ixe"])
                    .arg(&other)
                    .arg("--tables")
                    .arg(&tables)
                    .arg("--records")
                    .arg(&units)
                    .arg("--out")
                    .arg(cfg.out.join("tamper_deps_out"))
                    .args(["--workers", "2"]),
                &mut_dir.join("m05_deps_vs_foreign_env"),
            );
            let ok5 = rc5 != 0;
            if ok5 {
                mutants_ok += 1;
            }
            mutant_rows.push(format!(
                "{{\"file\":\"(original tables against a foreign .ixe)\",\"kind\":\"DEPS/A2: every DEPS record must resolve against the environment\",\"bundle_check_exit\":{rc5},\"rejected\":{ok5}}}"
            ));
        }
    }

    // ---- per-name status: SiliconBigBang.* declaration -> unit -> checker / importer / bundle verdicts ----
    // unit rows (emit/units.jsonl): key = declared constant address, status, residue_atoms
    let mut unit_resid: HashMap<String, (String, u64)> = HashMap::new(); // key -> (validate status, residue atoms) (best = zero residue)
    if let Ok(t) = fs::read_to_string(&units) {
        for l in t.lines().filter(|l| !l.is_empty()) {
            if let Ok(j) = json::parse(l) {
                let key = j.get("key").and_then(|x| x.as_str()).unwrap_or("").to_string();
                let st = j.get("status").and_then(|x| x.as_str()).unwrap_or("").to_string();
                let res = j.get("v4").and_then(|v| v.get("residue_atoms")).and_then(|x| x.as_u64()).unwrap_or(u64::MAX);
                let e = unit_resid.entry(key).or_insert((st.clone(), res));
                if res < e.1 {
                    *e = (st, res);
                }
            }
        }
    }
    // status_accept_units.tsv: file decl unit_status bundle_status importer_ok nonstd accept unsafe own_safety accepted bundle_accepted closure_accepted metatheorem
    let mut decl_status: HashMap<String, (String, String, bool, bool, bool)> = HashMap::new();
    if let Ok(t) = fs::read_to_string(bc_dir.join("status_accept_units.tsv")) {
        for l in t.lines().skip(1) {
            let c: Vec<&str> = l.split('\t').collect();
            if c.len() >= 11 {
                let e = (c[2].to_string(), c[3].to_string(), c[8] == "true", c[9] == "true", c[10] == "true");
                let slot = decl_status.entry(c[1].to_string()).or_insert(e.clone());
                if e.4 && !slot.4 || (e.3 && !slot.3) {
                    *slot = e;
                }
            }
        }
    }
    // per kind: (names, with a unit row, checker ACCEPT with 0 residue, importer accepted, bundle_accepted, closure_accepted)
    let mut per_kind: BTreeMap<&str, [u64; 6]> = BTreeMap::new();
    let mut name_rows = Vec::new();
    for (name, kind) in &sbb_kinds {
        let Some(addr) = name_addr.get(name) else { continue };
        let hex = addr.hex();
        let ent = per_kind.entry(kind).or_insert([0; 6]);
        ent[0] += 1;
        let u = unit_resid.get(&hex);
        let d = decl_status.get(&hex);
        let zero = u.map(|(_, r)| *r == 0).unwrap_or(false);
        let acc0 = d.map(|d| d.0 == "ACCEPT").unwrap_or(false) && zero;
        if u.is_some() {
            ent[1] += 1;
        }
        if acc0 {
            ent[2] += 1;
        }
        if d.map(|d| d.2).unwrap_or(false) {
            ent[3] += 1;
        }
        if d.map(|d| d.3).unwrap_or(false) {
            ent[4] += 1;
        }
        if d.map(|d| d.4).unwrap_or(false) {
            ent[5] += 1;
        }
        name_rows.push(format!(
            "{{\"name\":{},\"kind\":{},\"address\":\"{hex}\",\"unit_row\":{},\"residue_atoms\":{},\"unit_status\":{},\"bundle_status\":{},\"accepted\":{},\"bundle_accepted\":{},\"closure_accepted\":{}}}",
            json::esc(name),
            json::esc(kind),
            u.is_some(),
            u.map(|(_, r)| if *r == u64::MAX { "null".to_string() } else { r.to_string() }).unwrap_or_else(|| "null".into()),
            json::esc(d.map(|d| d.0.as_str()).unwrap_or("none")),
            json::esc(d.map(|d| d.1.as_str()).unwrap_or("none")),
            d.map(|d| d.2).unwrap_or(false),
            d.map(|d| d.3).unwrap_or(false),
            d.map(|d| d.4).unwrap_or(false)
        ));
    }
    fs::write(cfg.out.join("sbb-names-status.jsonl"), name_rows.join("\n") + "\n").expect("names-status");
    let kind_rows: Vec<String> = per_kind
        .iter()
        .map(|(k, v)| {
            format!(
                "    {{\"kind\":{},\"names\":{},\"with_unit\":{},\"accept_zero_residue\":{},\"accepted\":{},\"bundle_accepted\":{},\"closure_accepted\":{}}}",
                json::esc(k),
                v[0],
                v[1],
                v[2],
                v[3],
                v[4],
                v[5]
            )
        })
        .collect();
    let thm = per_kind.get("thm").copied().unwrap_or([0; 6]);

    // ---- summary ----
    let receipt = fs::read_to_string(bc_dir.join("bundle-receipt.json")).unwrap_or_default();
    let rj = json::parse(&receipt).ok();
    let imp = |k: &str| -> u64 { rj.as_ref().and_then(|r| r.get("importer")).and_then(|i| i.get(k)).and_then(|x| x.as_u64()).unwrap_or(0) };
    let a2_status = rj
        .as_ref()
        .and_then(|r| r.get("assertions"))
        .and_then(|a| a.as_arr())
        .and_then(|a| a.iter().find(|x| x.get("id").and_then(|i| i.as_str()) == Some("A2")))
        .and_then(|x| x.get("status").and_then(|s| s.as_str()))
        .unwrap_or("")
        .to_string();
    let propext_json = format!(
        "{{\"ixon_role_binding_attached\": false, \"std_axioms_flag\": {}, \"propext_address\": {}, \"propext_type_exact\": {propext_type_exact}, \"note\": {}}}",
        json::esc(&std_ax_arg),
        json::esc(&propext_addr_hex),
        json::esc(&propext_note)
    );
    let bc_json = format!(
        "  \"bundle_check\": {{\"exit_code\": {rc_bc}, \"a2\": {}, \"units_checked\": {}, \"deps_checked\": {}, \"deps_matched\": {}, \"dep_mismatch\": {}, \"dep_unresolved\": {}, \"target_bad\": {}, \"units_importer_ok\": {}, \"units_accepted\": {}, \"units_bundle_accepted\": {}, \"units_closure_accepted\": {}}},\n  \"sbb_theorems\": {{\"names\": {}, \"accept_zero_residue\": {}, \"bundle_accepted\": {}, \"closure_accepted\": {}}},\n  \"sbb_by_kind\": [\n{}\n  ],\n",
        json::esc(&a2_status),
        imp("units_checked"),
        imp("deps_checked"),
        imp("deps_matched"),
        imp("dep_mismatch"),
        imp("dep_unresolved"),
        imp("target_bad"),
        imp("units_importer_ok"),
        imp("units_accepted"),
        imp("units_bundle_accepted"),
        imp("units_closure_accepted"),
        thm[0],
        thm[2],
        thm[4],
        thm[5],
        kind_rows.join(",\n")
    );
    let sum = format!(
        "{{\n  \"disclaimer\": {},\n  \"format_version\": 4,\n  \"producer\": \"sbb-v4-gen (lean4export ndjson -> ix_compile -> .ixe -> atom-emit v4 -> atom-importer bundle-check)\",\n  \"lean_version\": {},\n  \"lean_githash\": {},\n  \"ndjson_sha256\": {},\n  \"ndjson_lines\": {},\n  \"declarations\": {},\n  \"dropped_syntax_mdata\": {},\n  \"ixe_sha256\": {},\n  \"ixe_bytes\": {bytes},\n  \"ixe_consts\": {},\n  \"ungrounded\": {},\n  \"sbb_names\": {},\n  \"sbb_names_without_work_item\": {sbb_missing},\n  \"statements_listed\": {stmt_listed},\n  \"statements_absent_from_export\": {stmt_absent},\n  \"work_items_total\": {},\n  \"sbb_work_items\": {sbb_item_count},\n  \"items_selected\": {},\n  \"with_deps\": {},\n  \"atom_emit_exit\": {rc_emit},\n  \"propext_binding\": {propext_json},\n  \"bundle_check_exit\": {rc_bc},\n{bc_json}  \"tables\": {},\n  \"mutants_rejected\": {mutants_ok},\n  \"mutants\": [\n    {}\n  ],\n  \"elapsed_ms\": {}\n}}\n",
        json::esc(DISCLAIMER),
        json::esc(&im.lean_version),
        json::esc(&im.lean_githash),
        json::esc(&sha256_file(&cfg.ndjson)),
        im.lines,
        im.constants.len(),
        im.dropped_syntax_mdata,
        json::esc(&sha256_file(&ixe_path)),
        const_addrs.len(),
        ungrounded.len(),
        sbb_kinds.len(),
        work.len(),
        selected.len(),
        cfg.with_deps,
        table_files.len(),
        mutant_rows.join(",\n    "),
        now_ms() - t0
    );
    fs::write(cfg.out.join("sbb-v4-summary.json"), sum).expect("summary");
    log(&format!("SBB theorems: {} names, {} accept with zero residue, {} bundle_accepted", thm[0], thm[2], thm[4]));
    log("done");
    let want_mutants: u32 = if base_unit.is_some() { 6 } else { 0 };
    if rc_bc == 0 && mutants_ok >= want_mutants { 0 } else { 4 }
}
