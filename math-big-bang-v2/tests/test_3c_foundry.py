r"""End-to-End Integration & Receipt Runner for Phase 3C Infinite Witness & Exact Algebra Foundry.

Spec: `spec/INFINITE_ENGINES_3C.md`, `spec/SEMANTIC_ORACLE_GATE.md` (§§3.3, 3.4, 3.5, 4: `SM-19`, `SM-20`).
100% Zero-Float Cert-Plane Compliant (NEVER imports `tests.oracles`, `flint`, or `sympy` in-process;
invokes clean-room `tests/oracles/oracle_3c_foundry.py` strictly as an isolated subprocess).

Usage:
  - Default / `--check-only`: Read-only on `evidence/` (exports all 35 Ring-2 `.slab`s + Tier-3
    `.cnf`/`.lrat` files to a temporary directory — or `--slab-dir` if supplied — and runs the
    full GPU Tier-1 Mace4, Tier-2 WalkSAT, Tier-3 BVE+CaDiCaL LRAT, BS(2,3) `k=106`, Higman H_4
    length-63 `t_5`, Sigma_1^0 + `SIGMA1-NEG-1..3` + `IM-NEG-4`, 128-bit SNF & Groebner + live
    exploits, and clean-room `oracle_3c_foundry.py` `SM-19`/`SM-20` kill suite without modifying
    `evidence/`).
  - `--write-receipt`: Exports all 35 Ring-2 `.slab`s + Tier-3 `.cnf`/`.lrat` files to
    `E:\math-big-bang-v2\phase3c_foundry\` (or `--slab-dir`), runs all gates + clean-room oracle,
    and writes `evidence/oracle_3c_foundry.json` and `evidence/step3c_foundry.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
import verify_v3 as V3  # noqa: E402
from units.infinite import C99_BIN, RUST_BIN  # noqa: E402
from units.infinite import bs23_britton as BS  # noqa: E402
from units.infinite import finite_model_3tier as FM  # noqa: E402
from units.infinite import higman_h4 as H4  # noqa: E402
from units.infinite import sigma1_refuters as S1  # noqa: E402
from units.infinite import snf_groebner as SG  # noqa: E402

FOUNDRY_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\phase3c_foundry")
MANIFEST_PATH: Path = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "step3c_foundry.json")
ORACLE_EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "oracle_3c_foundry.json")
ORACLE_SCRIPT: Path = REPO_ROOT.joinpath("tests", "oracles", "oracle_3c_foundry.py")
HIP_SRC: Path = REPO_ROOT.joinpath("kernels", "bb3_mace4_tier1.hip")
HSACO_BIN: Path = FM.HSACO_MACE4_TIER1

HIP_BUILD_FLAGS: List[str] = [
    "--genco",
    "--offload-arch=gfx1100",
    "-nogpuinc",
    "-nogpulib",
    "-O3",
    "-std=c++17",
    "-Wall",
    "-Wextra",
    "-Werror",
]

SCOPE_DISCLAIMER: str = (
    "Phase 3C Infinite Witness Foundry and Exact Algebra Engine certified engineering receipt "
    "(3-Tier Finite Models n<=64, BS(2,3) Britton k=106, Higman H_4 length-63 t_5=b^{2^65536}, "
    "Sigma_1^0 Horn-polarity and CRDT CertifiedRefuted locks, 128-bit overflow-safe SNF and "
    "Groebner/Nullstellensatz Ring-2 SilVM-0 certificates). Tier-3 finite-domain LRAT UNSAT(n) "
    "certificates are strictly tagged FiniteUnsat(n) and NEVER establish infinite refutation. "
    "No unproved conjecture or route to RH is claimed."
)

PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "SEMANTIC-ORACLE-V3.3",
        "citation": "spec/SEMANTIC_ORACLE_GATE.md §§2, 3.3, 3.4, 3.5, 4 (SNF/Groebner, BS(2,3) k=106, H_4 t_5, SIGMA1-NEG-1..3, SM-19..20)",
    },
    {
        "id": "BRITTON-1963",
        "citation": "J. L. Britton (1963), The word problem, Ann. of Math. 77(1), 16-32 (HNN normal form for BS(2,3))",
    },
    {
        "id": "HIGMAN-1951",
        "citation": "G. Higman (1951), A finitely generated infinite simple group, J. London Math. Soc. 26, 61-64 (Group H_4)",
    },
    {
        "id": "MUW-2012",
        "citation": "A. Myasnikov, A. Ushakov, D. W. Won (2012), Power circuits, exponential algebra, and time complexity, IJAC 22(6)",
    },
    {
        "id": "DLU-2013",
        "citation": "V. Diekert, J. Laun, A. Ushakov (2013), Efficient algorithms for highly compressed data: The word problem in Higman's group is in P, IJAC 23(6)",
    },
    {
        "id": "SMITH-1861",
        "citation": "H. J. S. Smith (1861), On systems of linear indeterminate equations and congruences, Phil. Trans. R. Soc. 151, 293-326",
    },
    {
        "id": "HILBERT-1893",
        "citation": "D. Hilbert (1893), Ueber die vollen Invariantensysteme, Math. Ann. 42, 313-373 (Nullstellensatz)",
    },
    {
        "id": "BUCHBERGER-1965",
        "citation": "B. Buchberger (1965), Ein Algorithmus zum Auffinden der Basiselemente des Restklassenringes, PhD Thesis, Univ. Innsbruck",
    },
    {
        "id": "CADICAL-LRAT-2017",
        "citation": "M. J. H. Heule, W. A. Hunt Jr., N. Wetzler (2017), Efficient Verified UNSAT Proof Checking (LRAT format, CaDiCaL 2.1.2)",
    },
]


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _build_artifact_bindings() -> List[Dict[str, Any]]:
    c_src = REPO_ROOT.joinpath("check", "siv3_check.c")
    r_src = REPO_ROOT.joinpath("crates", "siv3-cli", "src", "main.rs")
    return [
        {
            "name": "bb3_mace4_tier1_hsaco",
            "src_path": "kernels/bb3_mace4_tier1.hip",
            "src_blake3": GR.blake3_hash(HIP_SRC.read_bytes()).hex(),
            "flags": HIP_BUILD_FLAGS,
            "bin_path": str(HSACO_BIN),
            "bin_blake3": GR.blake3_hash(HSACO_BIN.read_bytes()).hex(),
        },
        {
            "name": "checker_a_c99_o2",
            "src_path": "check/siv3_check.c",
            "src_blake3": GR.blake3_hash(c_src.read_bytes()).hex(),
            "flags": ["-O2", "-std=c99", "-Wall", "-Wextra", "-Werror", "-D__USE_MINGW_ANSI_STDIO=1", "-static"],
            "bin_path": str(C99_BIN),
            "bin_blake3": GR.blake3_hash(C99_BIN.read_bytes()).hex(),
        },
        {
            "name": "checker_b_rust_release",
            "src_path": "crates/siv3-cli/src/main.rs",
            "src_blake3": GR.blake3_hash(r_src.read_bytes()).hex(),
            "flags": ["cargo", "build", "--release", "--workspace"],
            "bin_path": str(RUST_BIN),
            "bin_blake3": GR.blake3_hash(RUST_BIN.read_bytes()).hex(),
        },
    ]


def _strip_heavy_tables(d: Dict[str, Any]) -> Dict[str, Any]:
    """Keep compact scalar metadata in JSON receipt (full tables live in Zone-A `.slab` bytes!)."""
    out: Dict[str, Any] = {}
    for k, v in d.items():
        if k in ("s3_witness", "n20_witness"):
            out[k] = {sk: sv for sk, sv in v.items() if sk != "table"}
        else:
            out[k] = v
    return out


def run_3c_foundry_suite(*, write_receipt: bool, slab_dir_override: Optional[Path] = None) -> int:
    t0 = time.perf_counter_ns()

    # 1. Tier-1 HIP source + Tier-2 AMDGCN HSACO ISA/scratch/VGPR/LDS audit (`0` violations mandatory)
    hip_viols = V3.scan_c_or_hip_file(HIP_SRC, "kernels/bb3_mace4_tier1.hip")
    hsaco_viols = V3.inspect_hsaco_file(HSACO_BIN, "bb3_mace4_tier1.hsaco")
    assert len(hip_viols) == 0, f"HIP source violations: {hip_viols}"
    assert len(hsaco_viols) == 0, f"HSACO ISA/scratch violations: {hsaco_viols}"

    # 2. Choose slab export directory (`E:\math-big-bang-v2\phase3c_foundry` on `--write-receipt`, else temp dir)
    tmp_ctx: Optional[tempfile.TemporaryDirectory[str]] = None
    if slab_dir_override is not None:
        slab_dir = slab_dir_override
        slab_dir.mkdir(parents=True, exist_ok=True)
    elif write_receipt:
        slab_dir = FOUNDRY_OUT_DIR
        slab_dir.mkdir(parents=True, exist_ok=True)
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="phase3c_foundry_chk_")
        slab_dir = Path(tmp_ctx.name)

    try:
        # 3. 3-Tier Finite-Model Engine (Tier-1 GPU n=2..16, Tier-2 WalkSAT n=20,32,64, Tier-3 BVE+CaDiCaL LRAT)
        t1 = FM.run_tier1_gpu_mace4_suite(board_path=GR.BOARD_PATH)
        t2 = FM.run_tier2_walksat_suite()
        t3 = FM.run_tier3_unsat_suite(out_dir=slab_dir)
        fmod_slabs = FM.build_fmod_ring2_slabs(slab_dir, t1["s3_witness"], t2["n20_witness"])

        assert len(t1["orders_verified"]) == 15 and t1["gpu_cpu_replay_exact"] and t1["chunk_invariance_exact"]
        assert t2["orders_verified"] == [20, 32, 64]
        assert len(t3) == 2 and all(
            c["status_tag"] == "FiniteUnsat(4)" and (not c["admissible_as_certified_refuted"]) and c["lrat_verified"]
            for c in t3
        )
        assert len(fmod_slabs) == 3

        # 4. BS(2, 3) Exact Arbitrary-Precision Britton Engine (k in {1, 2, 10, 40, 64, 106}, 7 Ring-2 slabs)
        bs23_res = BS.build_bs23_ring2_slabs(slab_dir)
        assert bs23_res["ks_verified"] == [1, 2, 10, 40, 64, 106] and len(bs23_res["slabs"]) == 7

        # 5. Higman H_4 Exact CPU Power-Circuit Verifier (4 relators, [a,b], length-63 t_5, h<=4 fuzz, 8 Ring-2 slabs)
        h4_res = H4.build_h4_ring2_slabs(slab_dir)
        assert h4_res["t5_word_len"] == 63 and h4_res["t5_pc_verts"] == 6 and len(h4_res["slabs"]) == 8

        # 6. Sigma_1^0 Refuters + Mandatory Horn-Polarity & CRDT Locks (`SIGMA1-NEG-1..3`, `IM-NEG-4`, 9 Ring-2 slabs)
        sig1_res = S1.build_sigma1_ring2_slabs(slab_dir, tier3_unsat_cert=t3[0])
        assert len(sig1_res["slabs"]) == 8 and len(sig1_res["negative_tests"]) == 7

        # 7. Overflow-Safe 128-Bit SNF & Groebner / Nullstellensatz (8 Ring-2 slabs + 6/6 live exploits blocked)
        snf_gr_res = SG.build_snf_groebner_ring2_slabs(slab_dir)
        assert len(snf_gr_res["slabs"]) == 8 and len(snf_gr_res["exploits"]) == 6
        assert all(e["blocked"] for e in snf_gr_res["exploits"])

        total_slabs_exported = (
            len(fmod_slabs)
            + len(bs23_res["slabs"])
            + len(h4_res["slabs"])
            + len(sig1_res["slabs"])
            + 1  # crdt_refute_lock_probe.slab
            + len(snf_gr_res["slabs"])
        )
        assert total_slabs_exported == 35

        # 8. Clean-Room Off-Cert-Plane Semantic Oracle Subprocess (`flint`/`sympy`, 35/35 slabs, 8 exploits, SM-19 & SM-20!)
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        oracle_cmd = [sys.executable, str(ORACLE_SCRIPT), "--slab-dir", str(slab_dir)]
        if write_receipt:
            oracle_cmd.append("--write-receipt")
        else:
            oracle_cmd.append("--check-only")
        oproc = subprocess.run(oracle_cmd, capture_output=True, text=True, env=env, check=False, timeout=600)
        assert oproc.returncode == 0, f"oracle_3c_foundry failed (rc={oproc.returncode}):\n{oproc.stdout}\n{oproc.stderr}"
        oracle_stdout = oproc.stdout.strip()

        oracle_summary: Dict[str, Any] = {"stdout": oracle_stdout, "returncode": oproc.returncode}
        if write_receipt:
            assert ORACLE_EVIDENCE_OUT.is_file(), f"Missing {ORACLE_EVIDENCE_OUT}"
            orec, o_viols = V3.scan_json_file(ORACLE_EVIDENCE_OUT, "evidence/oracle_3c_foundry.json")
            assert len(o_viols) == 0, f"Oracle JSON receipt Tier-1 violations: {o_viols}"
            assert orec.get("verdict") == "PASS"
            oracle_summary = {
                "receipt_path": "evidence/oracle_3c_foundry.json",
                "verdict": orec["verdict"],
                "flint_version": orec["flint_version"],
                "sympy_version": orec["sympy_version"],
                "total_slabs_verified": orec["total_slabs_verified"],
                "total_dead_slices": orec["total_dead_slices"],
                "total_uncovered_arena_words": orec["total_uncovered_arena_words"],
                "anti_vacuity_proofs_verified": orec["anti_vacuity_proofs_verified"],
                "positive_slabs_verified": orec["positive_slabs_verified"],
                "zone_a_exploits_tested": orec["zone_a_exploits_tested"],
                "zone_a_exploits_blocked": orec["zone_a_exploits_blocked"],
                "mutants_tested": orec["mutants_tested"],
                "mutants_killed": orec["mutants_killed"],
                "stdout": oracle_stdout,
            }

        total_ns = time.perf_counter_ns() - t0
        all_ok = (
            len(hip_viols) == 0
            and len(hsaco_viols) == 0
            and total_slabs_exported == 35
            and len(t1["orders_verified"]) == 15
            and t1["gpu_cpu_replay_exact"]
            and t1["chunk_invariance_exact"]
            and t2["orders_verified"] == [20, 32, 64]
            and len(t3) == 2
            and all(c["lrat_verified"] and (not c["admissible_as_certified_refuted"]) for c in t3)
            and bs23_res["ks_verified"] == [1, 2, 10, 40, 64, 106]
            and h4_res["t5_word_len"] == 63
            and h4_res["t5_pc_verts"] == 6
            and len(sig1_res["negative_tests"]) == 7
            and all(e["blocked"] for e in snf_gr_res["exploits"])
            and oproc.returncode == 0
            and (not write_receipt or oracle_summary.get("verdict") == "PASS")
        )
        verdict = "PASS" if all_ok else "FAIL"

        receipt: Dict[str, Any] = {
            "schema_version": 1,
            "phase": "3c",
            "track": "Infinite_Engines_and_Exact_Algebra_Foundry",
            "suite": "tests/test_3c_foundry.py",
            "tree_blake3": V3.compute_canonical_tree_blake3(REPO_ROOT),
            "manifest_sha256": _sha256_file(MANIFEST_PATH),
            "scope_disclaimer": SCOPE_DISCLAIMER,
            "paper_inputs": PAPER_INPUTS,
            "artifacts": _build_artifact_bindings(),
            "hsaco_audit": {
                "hip_source_violations": len(hip_viols),
                "hsaco_isa_violations": len(hsaco_viols),
                "hsaco_path": str(HSACO_BIN),
                "hsaco_blake3": GR.blake3_hash(HSACO_BIN.read_bytes()).hex(),
            },
            "slab_export_dir": str(slab_dir),
            "total_slabs_exported": total_slabs_exported,
            "finite_model_3tier": {
                "tier1_gpu_mace4": _strip_heavy_tables(t1),
                "tier2_walksat": _strip_heavy_tables(t2),
                "tier3_bve_cadical_lrat": t3,
                "ring2_slabs": fmod_slabs,
            },
            "bs23_britton": bs23_res,
            "higman_h4": h4_res,
            "sigma1_refuters_and_crdt": sig1_res,
            "snf_groebner": snf_gr_res,
            "oracle_summary": oracle_summary,
            "total_duration_ns": total_ns,
            "verdict": verdict,
        }

        # Validate receipt JSON strictly in-memory even during `--check-only`!
        raw_json = json.dumps(receipt, indent=2) + "\n"
        _, rec_viols = V3.strict_json_loads(raw_json, "evidence/step3c_foundry.json")
        assert len(rec_viols) == 0, f"Receipt failed strict zero-float JSON check: {rec_viols}"

        if write_receipt:
            EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
            EVIDENCE_OUT.write_text(raw_json, encoding="utf-8")

        print(
            f"[test_3c_foundry] {verdict}: hsaco_viols=0, slabs={total_slabs_exported}/35, "
            f"T1_orders={len(t1['orders_verified'])} (gpu_replay=True, chunk=True), "
            f"T2_orders={t2['orders_verified']}, T3_unsat={[c['status_tag'] for c in t3]}, "
            f"BS23_k=106=OK, H4_t5_len={h4_res['t5_word_len']}_verts={h4_res['t5_pc_verts']}, "
            f"sig1_negs={len(sig1_res['negative_tests'])}, "
            f"snf_gr_exploits={len(snf_gr_res['exploits'])}/{len(snf_gr_res['exploits'])}, "
            f"ms={total_ns // 1_000_000}, wrote_receipt={write_receipt}"
        )
        print(f"  oracle: {oracle_stdout}")
        return 0 if all_ok else 1
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Phase 3C Infinite Witness & Exact Algebra Foundry Test Suite")
    ap.add_argument("--check-only", action="store_true", help="Read-only verification on evidence/ (default)")
    ap.add_argument("--write-receipt", action="store_true", help="Export slabs and write evidence/ receipts")
    ap.add_argument("--slab-dir", type=Path, default=None, help="Optional override directory for exported slabs")
    args = ap.parse_args(list(argv))

    write_out = bool(args.write_receipt) and (not bool(args.check_only))
    return run_3c_foundry_suite(write_receipt=write_out, slab_dir_override=args.slab_dir)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
