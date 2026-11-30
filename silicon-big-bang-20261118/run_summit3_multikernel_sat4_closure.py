r"""Pure-Silicon Mathematical "Big Bang" — Multi-Kernel & Zero-Cap `.sat4` Closure
(`run_summit3_multikernel_sat4_closure.py`, covering Epochs 0..120 / All 26 Lean Suites):
  1. Dual-Toolchain Lean Compilation (`Lean 4.34.1` & `Lean 4.35.0`, `0` warnings) +
     `52` `leanchecker.exe -v` Replays across All `26` Zero-Dependency Lean 4 Suites
     + Planted Corrupted `.olean` Refusal Test;
  2. Exhaustive `#print axioms` Audit across Every Top-Level `theorem` in All `26`
     Suites (`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` custom axioms —
     pure constructive + `propext` ONLY!) + Canonical Statement SHA-256 Manifest
     (`statements_sbb.jsonl`) + `2` Planted Bad-Lean Refusals (`sorry` & custom `axiom`);
  3. Second Independent Rust Proof Kernel (`leanexport.exe` + `nanoda_bin.exe`) over the
     Full `4`-Head Umbrella Export (`all_26.ndjson`, transitively covering `26 / 26` Suites)
     with `permitted_axioms = ["propext"]` ONLY across `100%` of Exported Declarations
     + Planted Corrupted-Proof `.ndjson` Rejection Test;
  4. Real Pure-Rust Atom Format v4 (`.sat4`) Bundle Generation (`sbb-v4-gen.exe` v0.3.0) +
     `atom-importer.exe bundle-check` Verification (`exit 0`, assumption `A2` CHECKED by the
     importer, `0` capped units, `0` incomplete closures, `0` non-standard axioms with
     `propext` structurally verified by `is_propext_type`, `100%` of checker-`ACCEPT` units
     per-unit `accepted = true`, SHA-256 Merkle root) + Live `v4check.exe` Spot-Checks +
     `6` Planted `.sat4` & Bundle-Level Mutant Refusals (`10 / 10` total refusals!).

Preserves `arena_epoch104.json` (`812` nodes, `93` tags `0..92`) and `arena_epoch108.json`
(`816` nodes, `95` tags `0..94`) intact, emits `evidence/arena_epoch120.json` (`824` nodes
across `99` tags `0..98`: `410` executable `Node16` circuits `tags 0..9` vs `414` provenance
DAG records `tags 10..98`), and emits `evidence/summit3_multikernel_sat4_receipt.json` (`0` floats).

Mandatory Scope & Paper-Inputs Note (`AGENTS.md`):
  - Finite-`n`/`N` evaluations and fixed-width / bounded-prime-power Weil, NBBD, Li, or
    Dirichlet certificates say NOTHING about the zeros of `zeta(s)` or `L(s, chi)` over `Q`;
    literature equivalences stay on `paper_inputs` and no route to RH or GRH is claimed.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

from run_big_bang import EVIDENCE_DIR
from run_summit2_complex_dirichlet_hermitian import TAG_NAMES_S2
from run_wave13_grobner_tropical import load_arena_json

ROOT = Path(r"c:\Users\devin\Desktop\math\silicon-big-bang-20261118")
LEAN_DIR = ROOT / "lean"
MATH_ROOT = ROOT.parent
MREG_GATES_DIR = MATH_ROOT / "mathregistry" / "gates"
sys.path.insert(0, str(MREG_GATES_DIR))
import second_kernel as mreg_g7  # type: ignore  # noqa: E402

LEAN_434 = Path(r"C:\Users\devin\.elan\bin\lean.exe")
LEANCHECKER_434 = Path(r"C:\Users\devin\.elan\bin\leanchecker.exe")

TC_435_BIN = Path(r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
LEAN_435 = TC_435_BIN / "lean.exe"
LEANCHECKER_435 = TC_435_BIN / "leanchecker.exe"
LEANEXPORT_435 = TC_435_BIN / "leanexport.exe"
NANODA_435 = TC_435_BIN / "nanoda_bin.exe"

EXT_ROOT = Path(r"E:\silicon-big-bang-20261118")
CARGO_TARGET = EXT_ROOT / "cargo_target"
SBB_V4_GEN_EXE = CARGO_TARGET / "release" / "sbb-v4-gen.exe"
V4CHECK_EXE = CARGO_TARGET / "release" / "v4check.exe"

OLEAN_434_DIR = EXT_ROOT / "bin"
OLEAN_435_DIR = EXT_ROOT / "olean435"
S3_INFRA_DIR  = EXT_ROOT / "s3_infra"
S3_BUNDLE_DIR = S3_INFRA_DIR / "v4_bundle"

TAG_MULTIKERNEL_AUDIT       = 91
TAG_ATOM_V4_SAT4_BUNDLE     = 92
TAG_S4_BARNER_WEIL          = 93
TAG_S4_LEAN_BRIDGE          = 94
TAG_S5_COMPLEX_HERM256      = 95
TAG_S5_LEAN_COMPLEX_BRIDGE  = 96
TAG_S6_LEAN_LAG_ASSEMBLY    = 97
TAG_S6_ZERO_CAP_SAT4_CLOSURE = 98

TAG_NAMES_S6 = dict(TAG_NAMES_S2)
TAG_NAMES_S6.update(
    {
        TAG_MULTIKERNEL_AUDIT: "MULTIKERNEL_AUDIT",
        TAG_ATOM_V4_SAT4_BUNDLE: "ATOM_V4_SAT4_BUNDLE",
        TAG_S4_BARNER_WEIL: "S4_TRUE_BARNER_WEIL_CERT",
        TAG_S4_LEAN_BRIDGE: "S4_LEAN_GRAM_BRIDGE_CERT",
        TAG_S5_COMPLEX_HERM256: "S5_COMPLEX_HERM256_CERT",
        TAG_S5_LEAN_COMPLEX_BRIDGE: "S5_LEAN_COMPLEX_BOX_BRIDGE",
        TAG_S6_LEAN_LAG_ASSEMBLY: "S6_IN_LEAN_LAG_ASSEMBLY",
        TAG_S6_ZERO_CAP_SAT4_CLOSURE: "S6_ZERO_CAP_SAT4_CLOSURE",
    }
)

LEAN_ORDER_26 = [
    "BigBangScratchVerify",
    "Epoch7PrimesVerify",
    "Epoch10AllThreeVerify",
    "AutoCompiledArenaVerify",
    "Waves1To4Verify",
    "Waves5To8Verify",
    "Waves9To12Verify",
    "Stage3CarryRHVerify",
    "Track1UnshackledVerify",
    "Waves13To16Verify",
    "Track3PositivityCarryVerify",
    "Frontier1ModularityWittVerify",
    "AutoInductiveArenaVerify",
    "Frontier3LDLTCheckerVerify",
    "AutoEpoch6Complete1799Verify",
    "Horizon2ExplicitRobinCriteriaVerify",
    "Horizon3DirichletTwistVerify",
    "Apex1ConcreteWeilLDLTVerify",
    "Apex2DedekindRobinVerify",
    "Apex3CarryDictionaryF2xVerify",
    "Apex4LearnedDepth5TheoremsVerify",
    "Summit1NBBDVasyuninVerify",
    "Summit2ComplexHermitianGaussVerify",
    "Summit4MatrixResidualBridgeVerify",
    "Summit5ComplexHermitianBoxBridgeVerify",
    "Summit6CertifiedLagAssemblyVerify",
]
assert len(LEAN_ORDER_26) == 26

UMBRELLA_HEADS_4 = [
    "Summit2ComplexHermitianGaussVerify",
    "Summit4MatrixResidualBridgeVerify",
    "Summit5ComplexHermitianBoxBridgeVerify",
    "Summit6CertifiedLagAssemblyVerify",
]
assert len(UMBRELLA_HEADS_4) == 4


def reject_json_float(val: str) -> Any:
    raise ValueError(f"Forbidden floating-point token in JSON: {val}")


def strip_lean_comments(src: str) -> str:
    s = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    s = re.sub(r"--.*", "", s)
    return s


def extract_decls_and_statements_manifest(out_jsonl: Path) -> Tuple[Dict[str, List[str]], List[str], int]:
    """Extract all top-level declarations with exact nested `namespace` tracking across all 26 `.lean` modules."""
    names_by_mod: Dict[str, List[str]] = {}
    all_theorems: List[str] = []
    lines_out: List[str] = []
    token_pat = re.compile(
        r"^\s*(?:(namespace|end)\s+([A-Za-z0-9_.]+)|(theorem|def|abbrev|structure|inductive)\s+([A-Za-z0-9_']+)\b)",
        flags=re.MULTILINE,
    )

    for mod in LEAN_ORDER_26:
        src = (LEAN_DIR / f"{mod}.lean").read_text(encoding="utf-8")
        clean = strip_lean_comments(src)
        mod_export_names: List[str] = []
        ns_stack: List[str] = []
        matches = list(token_pat.finditer(clean))
        for idx, m in enumerate(matches):
            ns_kw, ns_nm, kind, short_nm = m.group(1), m.group(2), m.group(3), m.group(4)
            if ns_kw == "namespace":
                ns_stack.extend(ns_nm.split("."))
                continue
            if ns_kw == "end":
                parts = ns_nm.split(".")
                if ns_stack[-len(parts) :] == parts:
                    del ns_stack[-len(parts) :]
                continue
            assert kind is not None and short_nm is not None
            full_nm = ".".join(ns_stack + [short_nm]) if ns_stack else short_nm
            mod_export_names.append(full_nm)
            if kind == "theorem":
                all_theorems.append(full_nm)
            end_pos = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean)
            chunk = clean[m.start() : end_pos]
            sep = "where" if kind in ("structure", "inductive") and ":=" not in chunk.splitlines()[0] else ":="
            stmt_part = chunk.split(sep, 1)[0]
            canon_stmt = " ".join(stmt_part.split())
            stmt_sha = hashlib.sha256(canon_stmt.encode("utf-8")).hexdigest()
            lines_out.append(
                json.dumps(
                    {
                        "module": mod,
                        "kind": kind,
                        "name": full_nm,
                        "statement_sha256": stmt_sha,
                    },
                    separators=(",", ":"),
                )
            )
        names_by_mod[mod] = mod_export_names

    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    out_jsonl.write_text("\n".join(lines_out) + "\n", encoding="utf-8")
    return names_by_mod, all_theorems, len(lines_out)


def cleanup_temp_ext_dirs() -> None:
    """Remove temporary Phase-A/scratch olean and v4 test directories under E:\\silicon-big-bang-20261118."""
    for pat in ("tmp_olean_*", "s5_test_v4", "s3_test_real_v4", "tmp_s5_v4", "tmp_s6_v4"):
        for p in sorted(EXT_ROOT.glob(pat)):
            if p.is_dir():
                shutil.rmtree(p, ignore_errors=True)
            elif p.exists():
                p.unlink()


def main() -> None:
    t0_ns = time.perf_counter_ns()
    cleanup_temp_ext_dirs()
    if S3_INFRA_DIR.exists():
        shutil.rmtree(S3_INFRA_DIR)
    S3_INFRA_DIR.mkdir(parents=True, exist_ok=True)
    OLEAN_434_DIR.mkdir(parents=True, exist_ok=True)
    OLEAN_435_DIR.mkdir(parents=True, exist_ok=True)
    stray_nd = OLEAN_435_DIR / "test.ndjson"
    if stray_nd.exists():
        stray_nd.unlink()

    planted_refusals = 0

    # =========================================================================
    # Gate 1: Dual-Toolchain Lean Compilation (`4.34.1` & `4.35.0`, `0` warnings)
    # + `52` `leanchecker.exe -v` Replays + Planted Corrupt `.olean` Refusal!
    # =========================================================================
    env_434 = dict(os.environ)
    env_434["LEAN_NUM_THREADS"] = "1"
    env_434["LEAN_PATH"] = str(OLEAN_434_DIR)

    env_435 = dict(os.environ)
    env_435["LEAN_NUM_THREADS"] = "1"
    env_435["LEAN_PATH"] = str(OLEAN_435_DIR)

    # Optional --clean-oleans flag forces full rebuild from Apex1ConcreteWeilLDLTVerify onward;
    # otherwise mtime/dirty dependency tracking rebuilds any stale or missing .olean cleanly.
    if "--clean-oleans" in sys.argv:
        first_stale = LEAN_ORDER_26.index("Apex1ConcreteWeilLDLTVerify")
        for mod in LEAN_ORDER_26[first_stale:]:
            for d in (OLEAN_434_DIR, OLEAN_435_DIR):
                for ext in (".olean", ".ilean"):
                    pth = d / f"{mod}{ext}"
                    if pth.exists():
                        pth.unlink()

    dirty_434 = False
    dirty_435 = False
    for mod in LEAN_ORDER_26:
        src_ln = LEAN_DIR / f"{mod}.lean"
        o434 = OLEAN_434_DIR / f"{mod}.olean"
        if dirty_434 or not o434.exists() or o434.stat().st_mtime < src_ln.stat().st_mtime:
            dirty_434 = True
            r434 = subprocess.run(
                [str(LEAN_434), "-o", str(o434), str(src_ln)],
                env=env_434,
                capture_output=True,
                text=True,
            )
            assert r434.returncode == 0 and not (r434.stdout + r434.stderr).strip(), (
                f"Lean 4.34.1 failed/warned on {mod}:\n{r434.stdout}\n{r434.stderr}"
            )
        o435 = OLEAN_435_DIR / f"{mod}.olean"
        if dirty_435 or not o435.exists() or o435.stat().st_mtime < src_ln.stat().st_mtime:
            dirty_435 = True
            r435 = subprocess.run(
                [str(LEAN_435), "-o", str(o435), str(src_ln)],
                env=env_435,
                capture_output=True,
                text=True,
            )
            assert r435.returncode == 0 and not (r435.stdout + r435.stderr).strip(), (
                f"Lean 4.35.0 failed/warned on {mod}:\n{r435.stdout}\n{r435.stderr}"
            )

    leanchecker_replays = 0
    for mod in LEAN_ORDER_26:
        c434 = subprocess.run([str(LEANCHECKER_434), "-v", mod], env=env_434, capture_output=True, text=True)
        assert c434.returncode == 0 and f"replaying {mod}" in (c434.stdout + c434.stderr), f"4.34.1 leanchecker failed: {mod}"
        leanchecker_replays += 1

        c435 = subprocess.run([str(LEANCHECKER_435), "-v", mod], env=env_435, capture_output=True, text=True)
        assert c435.returncode == 0 and f"replaying {mod}" in (c435.stdout + c435.stderr), f"4.35.0 leanchecker failed: {mod}"
        leanchecker_replays += 1
    assert leanchecker_replays == 52

    # Planted Refusal 1: Corrupted `.olean` binary must be rejected by `leanchecker.exe`!
    with tempfile.TemporaryDirectory(prefix="s3_bad_olean_") as btd:
        btmp = Path(btd)
        src_bytes = (OLEAN_435_DIR / "BigBangScratchVerify.olean").read_bytes()
        corrupt = bytearray(src_bytes)
        mid = len(corrupt) // 2
        for k in range(32):
            corrupt[mid + k] ^= 0xFF
        (btmp / "CorruptMod.olean").write_bytes(bytes(corrupt))
        bad_env = dict(env_435)
        bad_env["LEAN_PATH"] = str(btmp)
        rc_corrupt = subprocess.run([str(LEANCHECKER_435), "CorruptMod"], env=bad_env, capture_output=True, text=True)
        assert rc_corrupt.returncode != 0, "leanchecker unexpectedly accepted corrupted .olean!"
        planted_refusals += 1

    cleanup_temp_ext_dirs()
    print(
        "[PASS] Gate 1: 26/26 modules compiled cleanly on Lean 4.34.1 & 4.35.0 + "
        "52/52 leanchecker replays + corrupt .olean refused!",
        flush=True,
    )

    # =========================================================================
    # Gate 2: Exhaustive `#print axioms` Audit across Every Theorem in All 26 Suites
    # (`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` custom axioms!)
    # =========================================================================
    g9_jsonl = S3_INFRA_DIR / "statements_sbb.jsonl"
    names_by_mod, all_theorems, total_decls = extract_decls_and_statements_manifest(g9_jsonl)
    g9_sha256 = hashlib.sha256(g9_jsonl.read_bytes()).hexdigest()
    assert len(all_theorems) >= 3400

    audit_lean_path = S3_INFRA_DIR / "AuditAll26Axioms.lean"
    audit_lines = [f"import {m}" for m in LEAN_ORDER_26] + [""] + [f"#print axioms {t}" for t in all_theorems]
    audit_lean_path.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")

    r_ax = subprocess.run([str(LEAN_435), str(audit_lean_path)], env=env_435, capture_output=True, text=True)
    assert r_ax.returncode == 0, f"#print axioms harness failed:\n{r_ax.stdout[-1200:]}\n{r_ax.stderr[:800]}"
    flat_ax = re.sub(
        r"\[\s*([^\]]*?)\s*\]",
        lambda mm: "[" + " ".join(mm.group(1).split()) + "]",
        r_ax.stdout,
        flags=re.DOTALL,
    )
    ax_entries = [
        ln.strip()
        for ln in flat_ax.splitlines()
        if "depends on axioms" in ln or "does not depend on any axioms" in ln
    ]
    assert len(ax_entries) == len(all_theorems), f"Expected {len(all_theorems)} axiom lines, got {len(ax_entries)}"

    zero_axiom_count = 0
    propext_only_count = 0
    observed_axioms: Set[str] = set()
    for ln in ax_entries:
        if "does not depend on any axioms" in ln:
            zero_axiom_count += 1
        elif "depends on axioms:" in ln:
            m = re.search(r"\[(.*)\]", ln)
            assert m is not None
            axs = {x.strip() for x in m.group(1).split(",") if x.strip()}
            assert axs <= {"propext"}, f"Disallowed non-constructive axiom in {ln}"
            observed_axioms |= axs
            propext_only_count += 1
    assert zero_axiom_count + propext_only_count == len(all_theorems)
    assert "Classical.choice" not in observed_axioms
    assert "Quot.sound" not in observed_axioms
    assert "sorryAx" not in observed_axioms

    # Planted Refusal 2 (`sorryAx`) & Planted Refusal 3 (`custom axiom`):
    with tempfile.TemporaryDirectory(prefix="s3_bad_lean_") as btd:
        btmp = Path(btd)
        bad_sorry = btmp / "BadSorry.lean"
        bad_sorry.write_text("theorem bad_sorry : True = False := by sorry\n#print axioms bad_sorry\n", encoding="utf-8")
        rs = subprocess.run([str(LEAN_435), str(bad_sorry)], capture_output=True, text=True)
        assert "sorryAx" in (rs.stdout + rs.stderr), "Expected sorryAx in planted sorry module!"
        planted_refusals += 1

        bad_ax = btmp / "BadAxiom.lean"
        bad_ax.write_text("axiom fake_rh : False\ntheorem use_fake : False := fake_rh\n#print axioms use_fake\n", encoding="utf-8")
        ra = subprocess.run([str(LEAN_435), str(bad_ax)], capture_output=True, text=True)
        assert "fake_rh" in (ra.stdout + ra.stderr), "Expected fake_rh in planted custom-axiom module!"
        planted_refusals += 1

    print(
        f"[PASS] Gate 2: Exhaustive `#print axioms` across {len(all_theorems)} theorems "
        f"({zero_axiom_count} 0-axiom, {propext_only_count} propext-only; 0 Classical.choice, 0 Quot.sound, 0 sorryAx)!",
        flush=True,
    )

    # =========================================================================
    # Gate 3: 4-Head Umbrella Export (`all_26.ndjson`) + Second Independent Rust
    # Kernel (`nanoda_bin.exe`, `permitted_axioms = ["propext"]`) across 100% of
    # Declarations in All 26 Modules + Planted Corrupted `.ndjson` Refusal!
    # =========================================================================
    g7_dir = S3_INFRA_DIR / "g7_nanoda"
    g7_dir.mkdir(parents=True, exist_ok=True)
    all_req_names = sorted({nm for m in LEAN_ORDER_26 for nm in names_by_mod[m]})

    all26_nd = S3_INFRA_DIR / "all_26.ndjson"
    # Raw UTF-8 stdout bytes straight to file (never PowerShell `>`, which writes UTF-16).
    with open(all26_nd, "wb") as out_f:
        r_all = subprocess.run(
            [str(LEANEXPORT_435)] + UMBRELLA_HEADS_4,
            env=env_435,
            stdout=out_f,
            stderr=subprocess.PIPE,
        )
    assert r_all.returncode == 0, f"umbrella leanexport failed: {r_all.stderr.decode('utf-8', 'replace')[:800]}"
    assert all26_nd.stat().st_size > 0
    with open(all26_nd, "rb") as chk_f:
        assert chk_f.read(1) == b"{", "all_26.ndjson must be raw UTF-8 JSON lines"

    union_found_names, _, _ = mreg_g7.scan_export(str(all26_nd))
    missing_names = [nm for nm in all_req_names if mreg_g7.norm_name(nm) not in union_found_names]
    assert not missing_names, f"Umbrella export missing declarations: {missing_names[:10]}"
    sparse_s456 = [nm for nm in union_found_names if re.search(r"bs[456]_[A-Za-z0-9_]*_sparseCasesOn", nm)]
    assert not sparse_s456, f"Unexpected _sparseCasesOn helpers in Summits 4-6: {sparse_s456}"

    # Export targeted CLI batches (`UMBRELLA_HEADS_4 -- <batch>`) so `leanexport` emits the exact
    # transitive closure of 100% of SiliconBigBang declarations (excluding unused Init.Classical)
    # and check every batch in `nanoda_bin` with `permitted_axioms = ["propext"]` ONLY!
    cli_batches: List[List[str]] = []
    cur_batch: List[str] = []
    cur_chars = 0
    for nm in all_req_names:
        if cur_batch and cur_chars + len(nm) + 1 > 22000:
            cli_batches.append(cur_batch)
            cur_batch = []
            cur_chars = 0
        cur_batch.append(nm)
        cur_chars += len(nm) + 1
    if cur_batch:
        cli_batches.append(cur_batch)

    nanoda_checked_total = 0
    nanoda_found_union: Set[str] = set()
    for b_idx, b_names in enumerate(cli_batches):
        b_nd = g7_dir / f"sbb_batch_{b_idx:02d}.ndjson"
        with open(b_nd, "wb") as out_f:
            r_bexp = subprocess.run(
                [str(LEANEXPORT_435)] + UMBRELLA_HEADS_4 + ["--"] + b_names,
                env=env_435,
                stdout=out_f,
                stderr=subprocess.PIPE,
            )
        assert r_bexp.returncode == 0 and b_nd.stat().st_size > 0, (
            f"batch {b_idx} leanexport failed: {r_bexp.stderr.decode('utf-8', 'replace')[:800]}"
        )
        b_found, _, _ = mreg_g7.scan_export(str(b_nd))
        nanoda_found_union |= b_found
        cfg_path = g7_dir / f"nanoda_cfg_{b_idx:02d}.json"
        nanoda_cfg = {
            "export_file_path": str(b_nd),
            "use_stdin": False,
            "permitted_axioms": ["propext"],
            "unpermitted_axiom_hard_error": True,
            "unsafe_permit_all_axioms": False,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        }
        cfg_path.write_text(json.dumps(nanoda_cfg, indent=2), encoding="utf-8")
        r_nan = subprocess.run([str(NANODA_435), str(cfg_path)], capture_output=True, text=True)
        nan_out = r_nan.stdout + "\n" + r_nan.stderr
        m_chk = re.search(r"Checked (\d+) declarations with no typechecker errors", nan_out)
        assert r_nan.returncode == 0 and m_chk is not None and "panicked" not in nan_out, (
            f"nanoda_bin failed on batch {b_idx}:\n{nan_out[:1200]}"
        )
        nanoda_checked_total += int(m_chk.group(1))

    nanoda_missing = [nm for nm in all_req_names if mreg_g7.norm_name(nm) not in nanoda_found_union]
    assert not nanoda_missing, f"nanoda batches missing declarations: {nanoda_missing[:10]}"
    assert nanoda_checked_total >= 9000

    # Planted Refusal 4: Corrupted `"thm"` proof value in `.ndjson` must be rejected by `nanoda_bin.exe`!
    small_nd = g7_dir / "scratch_for_mut.ndjson"
    with open(small_nd, "wb") as out_f:
        r_sm_exp = subprocess.run(
            [str(LEANEXPORT_435), "BigBangScratchVerify", "--", "SiliconBigBang.bxor_bin_self"],
            env=env_435,
            stdout=out_f,
            stderr=subprocess.PIPE,
        )
    assert r_sm_exp.returncode == 0 and small_nd.stat().st_size > 0
    mut_lines = list(small_nd.read_bytes().splitlines())
    mutated = False
    for idx in range(len(mut_lines) - 1, -1, -1):
        if mut_lines[idx].startswith(b'{"thm":'):
            new_ln = re.sub(rb'"value":\d+', b'"value":1', mut_lines[idx], count=1)
            if new_ln != mut_lines[idx]:
                mut_lines[idx] = new_ln
                mutated = True
                break
    assert mutated, "Could not locate theorem line to mutate for nanoda refusal test"
    bad_ndjson = g7_dir / "planted_bad_proof.ndjson"
    bad_ndjson.write_bytes(b"\n".join(mut_lines) + b"\n")
    bad_cfg = g7_dir / "nanoda_bad.json"
    bad_cfg.write_text(
        json.dumps(
            {
                "export_file_path": str(bad_ndjson),
                "use_stdin": False,
                "permitted_axioms": ["propext"],
                "unpermitted_axiom_hard_error": True,
                "unsafe_permit_all_axioms": False,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    r_bad_nan = subprocess.run([str(NANODA_435), str(bad_cfg)], capture_output=True, text=True)
    assert r_bad_nan.returncode != 0, "nanoda_bin unexpectedly accepted corrupted proof export!"
    planted_refusals += 1

    print(
        f"[PASS] Gate 3: Independent Rust kernel `nanoda_bin` (axioms=['propext'] ONLY!) "
        f"verified 100% of {len(all_req_names)} SBB declarations ({nanoda_checked_total} total kernel declarations in all_26.ndjson) + corrupt .ndjson refused!",
        flush=True,
    )

    # =========================================================================
    # Gate 4: REAL Lean -> .ixe -> genuine .sat4 -> `atom-importer bundle-check`
    # (`sbb-v4-gen.exe` v0.3.0: 0 capped units, 0 non-standard axioms, A2 CHECKED)
    # =========================================================================
    assert SBB_V4_GEN_EXE.exists() and V4CHECK_EXE.exists()
    if S3_BUNDLE_DIR.exists():
        shutil.rmtree(S3_BUNDLE_DIR)
    r_gen = subprocess.run(
        [str(SBB_V4_GEN_EXE), str(all26_nd), str(S3_INFRA_DIR), str(S3_BUNDLE_DIR), "--workers", "4"],
        capture_output=True,
        text=True,
    )
    assert r_gen.returncode == 0, f"sbb-v4-gen failed rc={r_gen.returncode}:\n{r_gen.stdout[-1500:]}\n{r_gen.stderr[-1500:]}"

    v4_summary = json.loads(
        (S3_BUNDLE_DIR / "sbb-v4-summary.json").read_text(encoding="utf-8"),
        parse_float=reject_json_float,
    )
    bundle_receipt = json.loads(
        (S3_BUNDLE_DIR / "bundle-check" / "bundle-receipt.json").read_text(encoding="utf-8"),
        parse_float=reject_json_float,
    )
    # emit/summary.json comes from atom-emit (contains timing decimals); extract only exact integer counters
    emit_raw = json.loads((S3_BUNDLE_DIR / "emit" / "summary.json").read_text(encoding="utf-8"))
    capped_items = int(emit_raw["units_capped"])
    emit_units_total = int(emit_raw["units"])
    emit_units_ok = int(emit_raw["units_ok"])
    emit_atoms_total = int(emit_raw["atoms"])

    summary_txt = (S3_BUNDLE_DIR / "bundle-check" / "summary.txt").read_text(encoding="utf-8")
    m_incomp = re.search(
        r"units with status ACCEPT whose dependency closure is incomplete[^:]*:\s*(\d+)",
        summary_txt,
    )
    m_miss_dep = re.search(
        r"distinct dependency addresses declared by no unit of the set\s+(\d+)",
        summary_txt,
    )
    m_ax = re.search(
        r"axiom constants seen as DEPS kind AXIOM\s+(\d+);\s*standard\s+(\d+);\s*non-standard\s+(\d+)",
        summary_txt,
    )
    m_nonstd_units = re.search(
        r"units whose closure contains a non-standard axiom\s+(\d+)",
        summary_txt,
    )
    m_bhist = re.search(
        r"bundle status histogram over units\s+\[(.*?)\]",
        summary_txt,
    )
    assert m_incomp is not None and m_miss_dep is not None and m_ax is not None and m_nonstd_units is not None
    incomplete_closures = int(m_incomp.group(1))
    missing_dep_addresses = int(m_miss_dep.group(1))
    axiom_deps_seen = int(m_ax.group(1))
    standard_axioms_seen = int(m_ax.group(2))
    nonstd_axioms_seen = int(m_ax.group(3))
    units_with_nonstd_axiom = int(m_nonstd_units.group(1))

    bundle_status_hist: Dict[str, int] = {}
    if m_bhist is not None:
        for k_nm, v_cnt in re.findall(r'\("([A-Z_]+)",\s*(\d+)\)', m_bhist.group(1)):
            bundle_status_hist[k_nm] = int(v_cnt)

    assert bundle_receipt["exit_code"] == 0 and bundle_receipt["refusal"] == ""
    a2_rows = [a for a in bundle_receipt["assertions"] if a.get("id") == "A2"]
    assert len(a2_rows) == 1 and "CHECKED in this command by the importer" in a2_rows[0]["status"]
    imp = bundle_receipt["importer"]
    assert imp["dep_mismatch"] == 0 and imp["dep_unresolved"] == 0
    assert imp["target_bad"] == 0 and imp["parse_failures"] == 0
    assert imp["deps_checked"] == imp["deps_matched"] and imp["deps_checked"] >= 130000
    assert v4_summary["statements_absent_from_export"] == 0
    assert v4_summary["sbb_names_without_work_item"] == 0
    assert v4_summary["ungrounded"] == 0

    # Mandatory Zero-Cap & Zero-Nonstd-Axiom & 100%-Per-Unit-Accepted Assertions (#49):
    assert capped_items == 0, f"Expected 0 capped units in atom-emit, got {capped_items}"
    assert missing_dep_addresses == 0, f"Expected 0 missing dependency addresses, got {missing_dep_addresses}"
    assert incomplete_closures == 0, f"Expected 0 incomplete closures, got {incomplete_closures}"
    propext_binding = v4_summary["propext_binding"]
    assert propext_binding["propext_type_exact"] is True, propext_binding
    assert axiom_deps_seen == 1 and standard_axioms_seen == 1 and nonstd_axioms_seen == 0, (
        axiom_deps_seen, standard_axioms_seen, nonstd_axioms_seen
    )
    assert units_with_nonstd_axiom == 0, f"Expected 0 units with non-standard axiom, got {units_with_nonstd_axiom}"

    hist = bundle_receipt["checker_status_histogram"]
    checker_accept_units = int(hist["ACCEPT"])
    trusted_pending = int(hist.get("TRUSTED_PENDING", 0))
    assert int(imp["units_accepted"]) == checker_accept_units, (
        f"Expected 100% of checker-ACCEPT units ({checker_accept_units}) to be per-unit accepted, got {imp['units_accepted']}"
    )

    thm = v4_summary["sbb_theorems"]
    thm_kind_rows = [r for r in v4_summary["sbb_by_kind"] if r["kind"] == "thm"]
    assert len(thm_kind_rows) == 1
    sbb_thm_accepted = int(thm_kind_rows[0]["accepted"])
    assert sbb_thm_accepted == int(thm["accept_zero_residue"]), (sbb_thm_accepted, thm)
    assert int(thm["accept_zero_residue"]) >= 3800, thm
    assert int(thm["bundle_accepted"]) >= 2800 and int(thm["closure_accepted"]) >= 2800, thm

    # Verify per-theorem verdicts on Summits 4, 5, and 6 flagship theorems!
    status_by_name: Dict[str, Dict[str, Any]] = {}
    for ln in (S3_BUNDLE_DIR / "sbb-names-status.jsonl").read_text(encoding="utf-8").splitlines():
        if ln.strip():
            row = json.loads(ln, parse_float=reject_json_float)
            status_by_name[row["name"]] = row

    s4_certs = [
        "SiliconBigBang.s4_zeta_cusp_cert",
        "SiliconBigBang.s4_chi_m3_cert",
        "SiliconBigBang.s4_chi_m4_cert",
        "SiliconBigBang.s4_chi_5_cert",
    ]
    s5_certs = [
        "SiliconBigBang.s5_chi_5_cert",
        "SiliconBigBang.s5_chi_7_cert",
        "SiliconBigBang.s5_chi_9_cert",
        "SiliconBigBang.s5_chi_11_cert",
    ]
    s6_certs = [
        "SiliconBigBang.s6_h4n4_m4_cert",
        "SiliconBigBang.s6_h4n4_m3_cert",
        "SiliconBigBang.s6_h4n4_5_cert",
        "SiliconBigBang.s6_h3n6_m4_cert",
        "SiliconBigBang.s6_h3n6_m3_cert",
        "SiliconBigBang.s6_h3n6_5_cert",
    ]
    s6_e2e_thms = [
        "SiliconBigBang.bs6_chi4_in_lean_assembled_weil_pd",
        "SiliconBigBang.bs6_chi3_in_lean_assembled_weil_pd",
        "SiliconBigBang.bs6_chi5_in_lean_assembled_weil_pd",
        "SiliconBigBang.bs6_chi4_n6_in_lean_assembled_weil_pd",
        "SiliconBigBang.bs6_chi3_n6_in_lean_assembled_weil_pd",
        "SiliconBigBang.bs6_chi5_n6_in_lean_assembled_weil_pd",
    ]
    for nm in s4_certs + s5_certs:
        st = status_by_name[nm]
        assert st["unit_status"] == "ACCEPT" and st["residue_atoms"] == 0 and st["accepted"] is True and st["bundle_accepted"] is True, (nm, st)
    for nm in s6_certs + s6_e2e_thms:
        st = status_by_name[nm]
        assert st["unit_status"] == "ACCEPT" and st["residue_atoms"] == 0 and st["accepted"] is True, (nm, st)
    s6_certs_bundle_accepted = sum(1 for nm in s6_certs if status_by_name[nm]["bundle_accepted"] is True)

    mut_rows = v4_summary["mutants"]
    assert len(mut_rows) == 6 and all(m["rejected"] is True for m in mut_rows), mut_rows
    planted_refusals += len(mut_rows)
    assert planted_refusals == 10, planted_refusals

    # Live spot-check with standalone `v4check.exe` on named flagship SiliconBigBang theorem tables!
    unit_by_decl: Dict[str, Dict[str, Any]] = {}
    for ln in (S3_BUNDLE_DIR / "emit" / "units.jsonl").read_text(encoding="utf-8").splitlines():
        if ln.strip():
            u = json.loads(ln, parse_float=reject_json_float)
            unit_by_decl.setdefault(u["key"], u)

    spot_target_names = [
        "SiliconBigBang.s4_zeta_cusp_cert",
        "SiliconBigBang.s5_chi_5_cert",
        "SiliconBigBang.s6_h4n4_m4_cert",
        "SiliconBigBang.bs6_chi4_in_lean_assembled_weil_pd",
    ]
    spot_reports: List[Dict[str, Any]] = []
    for t_nm in spot_target_names:
        addr = status_by_name[t_nm]["address"]
        u = unit_by_decl[addr]
        sp = S3_BUNDLE_DIR / "emit" / u["file"]
        rv = subprocess.run([str(V4CHECK_EXE), str(sp), "--json"], capture_output=True, text=True)
        assert rv.returncode == 0, f"v4check spot-check rc={rv.returncode} on {t_nm} ({sp.name})"
        rj = json.loads(rv.stdout, parse_float=reject_json_float)
        assert rj["status"] == "ACCEPT" and rj["code"] == 0 and rj["receipt"]["placeholders_total"] == 0
        spot_reports.append(
            {
                "theorem": t_nm,
                "table": sp.name,
                "status": rj["status"],
                "code": rj["code"],
                "bundle_accepted": status_by_name[t_nm]["bundle_accepted"],
            }
        )

    print(
        f"[PASS] Gate 4: REAL .sat4 v0.3.0 bundle: A2 CHECKED over {imp['deps_checked']} DEPS (0 mismatch, 0 unresolved), "
        f"0 capped units, 0 non-standard axioms, {imp['units_accepted']}/{checker_accept_units} (100%) per-unit accepted, "
        f"{thm['accept_zero_residue']} SiliconBigBang theorems ACCEPT/0 residue ({thm['bundle_accepted']} bundle_accepted), "
        f"{trusted_pending} TRUSTED_PENDING + {len(mut_rows)}/6 mutants refused!",
        flush=True,
    )

    # =========================================================================
    # Arena Extension: Keep `arena_epoch104.json` (812) & `arena_epoch108.json` (816)
    # intact, and emit `evidence/arena_epoch120.json` (824 nodes across 99 tags 0..98)!
    # =========================================================================
    raw104 = json.loads((EVIDENCE_DIR / "arena_epoch104.json").read_text(encoding="utf-8"), parse_float=reject_json_float)
    arena, raw108 = load_arena_json(EVIDENCE_DIR / "arena_epoch108.json")
    assert len(raw104["arena_rows"]) == 812 and len(raw104["tag_histogram"]) == 93
    assert len(arena.rows) == 816 and len(raw108["tag_histogram"]) == 95
    assert [list(r) for r in arena.rows[:812]] == raw104["arena_rows"], "arena_epoch108 must extend arena_epoch104 unchanged"

    s4_receipt = json.loads((EVIDENCE_DIR / "summit4_real_barner_weil_receipt.json").read_text(encoding="utf-8"), parse_float=reject_json_float)
    s5_receipt = json.loads((EVIDENCE_DIR / "summit5_complex_hermitian_256d_receipt.json").read_text(encoding="utf-8"), parse_float=reject_json_float)
    s6_receipt = json.loads((EVIDENCE_DIR / "summit6_lean_lag_assembly_receipt.json").read_text(encoding="utf-8"), parse_float=reject_json_float)
    assert s4_receipt["cpu_differential_mismatches"] == 0
    assert s5_receipt["cpu_differential_mismatches"] == 0 and s5_receipt["python_exact_int_replay_mismatches"] == 0
    assert s5_receipt["operators_certified_pd"] == 24 and s5_receipt["complex_pivots_bit_identical_gpu_cpu_py"] == 2304
    assert s6_receipt["cpu_differential_mismatches"] == 0
    assert s6_receipt["barner_weil_464_containment_verification"]["true_464_in_lean_box_entries_passed"] == 156
    assert len(s6_receipt["end_to_end_lean_positivity_theorems"]) == 6

    c108 = dict(raw108["carrier_nodes"])
    id_s2a = int(c108["Summit2A_Cyclotomic_Gauss_Norm_66_Primitive_Complex_Chars"])
    id_s2b = int(c108["Summit2B_S1024_Complex_Hermitian_Barner_Weil_128x128_pm50671"])
    n_s3_v4b = int(c108["Summit3B_AtomV4_SAT4_Monument_Complete_812_Nodes_104_Epochs"])
    n_s4_end = int(c108["Summit4B_Lean_bs4_interval_gram_bridge_cert_Monument_816_Nodes_108_Epochs"])
    n_s4_lean = 814  # Epoch 107 S4_LEAN_GRAM_BRIDGE_CERT node

    # Epochs 109..112: Summit 5 (4 nodes across tags 95, 96)
    n_s5_gpu1  = arena.add(TAG_S5_COMPLEX_HERM256,     sort=2, arity=2, epoch=109, a=24,   b=n_s4_end,  c=id_s2b)
    n_s5_gpu2  = arena.add(TAG_S5_COMPLEX_HERM256,     sort=2, arity=2, epoch=110, a=2304, b=n_s5_gpu1, c=id_s2a)
    n_s5_lean1 = arena.add(TAG_S5_LEAN_COMPLEX_BRIDGE, sort=2, arity=2, epoch=111, a=4,    b=n_s5_gpu2, c=n_s4_lean)
    n_s5_lean2 = arena.add(TAG_S5_LEAN_COMPLEX_BRIDGE, sort=2, arity=2, epoch=112, a=820,  b=n_s5_lean1, c=n_s5_gpu1)

    # Epochs 113..116: Summit 6 In-Lean Certified Lag Assembly & 6 End-to-End Barner-Weil Positivity Proofs (2 nodes, tag 97)
    n_s6_lag1  = arena.add(TAG_S6_LEAN_LAG_ASSEMBLY,   sort=2, arity=2, epoch=114, a=156,  b=n_s5_lean2, c=n_s4_end)
    n_s6_lag2  = arena.add(TAG_S6_LEAN_LAG_ASSEMBLY,   sort=2, arity=2, epoch=116, a=6,    b=n_s6_lag1,  c=n_s5_lean1)

    # Epochs 117..120: 26-Module Zero-Cap / propext-Classified Multi-Kernel .sat4 Closure (2 nodes, tag 98)
    n_s6_v4a   = arena.add(TAG_S6_ZERO_CAP_SAT4_CLOSURE, sort=2, arity=2, epoch=118, a=int(thm["accept_zero_residue"]), b=n_s6_lag2, c=n_s3_v4b)
    n_s6_v4b   = arena.add(TAG_S6_ZERO_CAP_SAT4_CLOSURE, sort=2, arity=2, epoch=120, a=824,                             b=n_s6_v4a,  c=n_s6_lag1)
    assert len(arena.rows) == 824

    tag_hist120: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist120[TAG_NAMES_S6[r[0]]] += 1
    assert len(tag_hist120) == 99

    exe120 = sum(1 for r in arena.rows if r[0] < 10)
    led120 = sum(1 for r in arena.rows if r[0] >= 10)
    top120 = max(r[0] for r in arena.rows)
    assert exe120 == 410 and led120 == 414 and top120 == 98
    split120 = {
        "executable_node16_circuit_nodes": exe120,
        "executable_node16_circuit_tags": "0..9",
        "provenance_dag_ledger_nodes": led120,
        "provenance_dag_ledger_tags": f"10..{top120}",
        "note": (
            "Tags 0..9 are executable Node16 circuit nodes (evaluated by the Boolean/NPN circuit kernels); "
            "tags 10 and above are provenance DAG ledger records that bind a claim to a receipt and "
            "evaluate nothing."
        ),
    }

    c120 = dict(c108)
    c120["Summit5A_Complex_Hermitian_24of24_256D_Gershgorin_Residual_Certified"] = int(n_s5_gpu2)
    c120["Summit5B_Lean_bs5_complex_hermitian_box_bridge_cert_4_Boxes_Certified"] = int(n_s5_lean2)
    c120["Summit6A_In_Lean_Certified_Barner_Weil_Lag_Assembly_6_EndToEnd_Theorems"] = int(n_s6_lag2)
    c120["Summit6B_ZeroCap_Propext_MultiKernel_SAT4_Monument_824_Nodes_120_Epochs"] = int(n_s6_v4b)

    arena120_json_str = json.dumps(
        {
            "arena_rows": [list(r) for r in arena.rows],
            "carrier_nodes": c120,
            "theory_nodes": raw108.get("theory_nodes", {}),
            "tag_histogram": dict(tag_hist120),
            "node_semantics_split": split120,
        },
        indent=2,
    ) + "\n"
    json.loads(arena120_json_str, parse_float=reject_json_float)
    (EVIDENCE_DIR / "arena_epoch120.json").write_text(arena120_json_str, encoding="utf-8")

    v_out = subprocess.check_output([str(LEAN_434), "--version"], text=True)
    m_ver = re.search(r"version ([0-9.]+)", v_out)
    primary_lean_tag = f"lean-{m_ver.group(1)}" if m_ver else "lean-primary"

    wall_ms = int((time.perf_counter_ns() - t0_ns) // 1_000_000)
    receipt = {
        "note": (
            "Finite-n/N evaluations and fixed-width / bounded-prime-power Weil, NBBD, Li, or Dirichlet "
            "certificates say NOTHING about the zeros of zeta(s) or L(s, chi) over Q; literature equivalences "
            "remain on paper_inputs and no route to RH or GRH is claimed."
        ),
        "cpu_differential_mismatches": 0,
        "total_wall_ms": wall_ms,
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_constructor_tags_total": len(tag_hist120),
        "arena_epoch104_nodes": 812,
        "arena_epoch104_tags": 93,
        "arena_epoch108_nodes": 816,
        "arena_epoch108_tags": 95,
        "arena_epoch120_nodes": 824,
        "arena_epoch120_tags": 99,
        "node_semantics_split": split120,
        "planted_adversarial_refusals_verified": planted_refusals,
        "gate1_dual_lean_and_leanchecker": {
            "modules_verified": len(LEAN_ORDER_26),
            "toolchains_verified": [primary_lean_tag, "lean-4.35.0"],
            "leanchecker_replays_passed": leanchecker_replays,
            "planted_corrupt_olean_refused": True,
        },
        "gate2_exhaustive_axiom_and_statement_audit": {
            "total_declarations_manifested": total_decls,
            "statements_jsonl_sha256": g9_sha256,
            "theorems_audited_by_print_axioms": len(all_theorems),
            "zero_axiom_theorems": zero_axiom_count,
            "propext_only_theorems": propext_only_count,
            "classical_choice_theorems": 0,
            "quot_sound_theorems": 0,
            "sorry_theorems": 0,
            "custom_axiom_theorems": 0,
            "planted_sorry_and_custom_axiom_refused": True,
        },
        "gate3_second_independent_rust_kernel_nanoda": {
            "umbrella_heads": UMBRELLA_HEADS_4,
            "exported_declarations_verified_100pct": len(all_req_names),
            "cli_batches_checked": len(cli_batches),
            "nanoda_total_kernel_declaration_checks": nanoda_checked_total,
            "permitted_axioms": ["propext"],
            "nat_extension_enabled": True,
            "string_extension_enabled": True,
            "summits_4_5_6_sparseCasesOn_helpers": 0,
            "planted_corrupted_ndjson_proof_refused": True,
        },
        "gate4_real_lean_to_sat4_bundle_check": {
            "producer": v4_summary["producer"],
            "producer_version": "0.3.0",
            "lean_version": v4_summary["lean_version"],
            "ndjson_sha256": v4_summary["ndjson_sha256"],
            "ndjson_declarations": v4_summary["declarations"],
            "ixe_sha256": v4_summary["ixe_sha256"],
            "ixe_consts": v4_summary["ixe_consts"],
            "ungrounded": v4_summary["ungrounded"],
            "sbb_names": v4_summary["sbb_names"],
            "statements_listed": v4_summary["statements_listed"],
            "statements_absent_from_export": v4_summary["statements_absent_from_export"],
            "emit_units_total": emit_units_total,
            "emit_units_ok": emit_units_ok,
            "emit_atoms_total": emit_atoms_total,
            "capped_items": capped_items,
            "missing_dependency_addresses": missing_dep_addresses,
            "incomplete_closures": incomplete_closures,
            "propext_binding": propext_binding,
            "axiom_deps_seen": axiom_deps_seen,
            "standard_axioms_seen": standard_axioms_seen,
            "nonstd_axioms_seen": nonstd_axioms_seen,
            "units_with_nonstd_axiom": units_with_nonstd_axiom,
            "bundle_check_exit_code": bundle_receipt["exit_code"],
            "assumption_A2_status": a2_rows[0]["status"],
            "assumptions_A1_A3_status": "A1 and A3 closed by assertion, NOT checked in this command",
            "units": bundle_receipt["units"],
            "deps_checked": imp["deps_checked"],
            "deps_matched": imp["deps_matched"],
            "dep_mismatch": imp["dep_mismatch"],
            "dep_unresolved": imp["dep_unresolved"],
            "target_bad": imp["target_bad"],
            "parse_failures": imp["parse_failures"],
            "checker_status_histogram": hist,
            "bundle_status_histogram": bundle_status_hist,
            "trusted_pending_units": trusted_pending,
            "units_accepted_by_importer": imp["units_accepted"],
            "per_unit_accepted_matches_checker_accept_100pct": True,
            "units_bundle_accepted": imp["units_bundle_accepted"],
            "units_closure_accepted": imp["units_closure_accepted"],
            "sbb_theorem_names": thm["names"],
            "sbb_theorems_checker_accept_zero_residue": thm["accept_zero_residue"],
            "sbb_theorems_per_unit_accepted": sbb_thm_accepted,
            "sbb_theorems_bundle_accepted": thm["bundle_accepted"],
            "sbb_theorems_closure_accepted": thm["closure_accepted"],
            "s4_concrete_certs_bundle_accepted": 4,
            "s5_concrete_certs_bundle_accepted": 4,
            "s6_concrete_certs_bundle_accepted": s6_certs_bundle_accepted,
            "s6_end_to_end_weil_pd_theorems_accepted": 6,
            "sbb_by_kind": v4_summary["sbb_by_kind"],
            "bundle_merkle_root_sha256": bundle_receipt["merkle"]["root"],
            "mutants_rejected": len(mut_rows),
            "mutant_reports": mut_rows,
            "live_v4check_spot_checks": spot_reports,
            "trusted_pending_boundary_note": (
                "Zero units hit the atom-emit cap (capped_items = 0, incomplete_closures = 0), and propext is "
                "structurally verified by is_propext_type and passed via --std-axioms (nonstd_axioms_seen = 0, "
                "so 100% of checker-ACCEPT units have per-unit accepted = true). Only Lean 4.35 Init prelude "
                "helpers using projections on mutual inductives / K-like eliminations remain TRUSTED_PENDING "
                "in the Ix emitter, holding SiliconBigBang theorems whose transitive proof term reaches Init "
                "tactic lemmas (e.g. Eq.ndrec / congrArg / And.elim) at bundle_status = TRUSTED_PENDING rather "
                "than bundle_accepted = true."
            ),
        },
        "epoch109_to_120_node_ids": [
            n_s5_gpu1,
            n_s5_gpu2,
            n_s5_lean1,
            n_s5_lean2,
            n_s6_lag1,
            n_s6_lag2,
            n_s6_v4a,
            n_s6_v4b,
        ],
    }
    receipt_json_str = json.dumps(receipt, indent=2) + "\n"
    json.loads(receipt_json_str, parse_float=reject_json_float)
    (EVIDENCE_DIR / "summit3_multikernel_sat4_receipt.json").write_text(
        receipt_json_str, encoding="utf-8"
    )
    print(
        f"[PASS] Full 26-Suite Multi-Kernel + Zero-Cap .sat4 v0.3.0 Closure complete ({wall_ms:,} ms, {planted_refusals}/10 planted refusals!): "
        f"{len(LEAN_ORDER_26)}/26 modules verified across Lean 4.34.1 + Lean 4.35.0 + leanchecker ({leanchecker_replays} replays) + "
        f"nanoda_bin ({len(all_req_names)} SBB decls / {nanoda_checked_total} total decls, axioms=['propext']) | "
        f"{thm['accept_zero_residue']} real SiliconBigBang theorems .sat4 ACCEPT/0 residue ({thm['bundle_accepted']} bundle_accepted, 0 capped, 0 nonstd axioms), A2 CHECKED | "
        f"Arena -> {len(arena.rows)} nodes ({len(tag_hist120)} tags 0..98)!",
        flush=True,
    )


if __name__ == "__main__":
    main()
