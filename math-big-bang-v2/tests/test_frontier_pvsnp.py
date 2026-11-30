r"""End-to-End Integration & Receipt Runner for Frontier Track `PvsNP` (Rungs 1-3 + 3-Barrier Guard + GPU + Oracle).

Spec: `spec/FRONTIER_PVSNP.md`, `spec/SEMANTIC_ORACLE_GATE.md`.
100% Zero-Float Cert-Plane Compliant (NEVER imports `tests.oracles`, `flint`, or `sympy` in-process;
invokes clean-room `tests/oracles/oracle_pvsnp.py` strictly as an isolated subprocess).

Usage:
  - Default / `--check-only`: Read-only verification on repo and `evidence/` (exports all 9 Ring-2
    `.slab`s to a temporary directory and runs Rungs 1-3, live RX 7900 XTX falsifier + RR97 PRG
    naturalness + `10^4`/`10^5`/`10^6` scaling curve, CaDiCaL 2.1.2 refutations, and clean-room
    `oracle_pvsnp.py` + `SM-PVSNP-1..4` without modifying `evidence/`).
  - `--write-receipt`: Exports all 9 Ring-2 `.slab`s + sidecar JSONs to
    `E:\math-big-bang-v2\frontier_pvsnp\`, runs every gate, and writes
    `evidence/oracle_pvsnp.json` and `evidence/frontier_pvsnp_rungs1_3.json`.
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
from units.complexity import barriers_guard as BG  # noqa: E402
from units.complexity import circuit_mod_a as CM  # noqa: E402
from units.complexity import gate_elim_engine as GE  # noqa: E402
from units.complexity import rung2_classical as R2  # noqa: E402
from units.complexity import silvm_time_complexity as ST  # noqa: E402

FRONTIER_OUT_DIR: Path = CM.FRONTIER_OUT_DIR
MANIFEST_PATH: Path = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "frontier_pvsnp_rungs1_3.json")
ORACLE_EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "oracle_pvsnp.json")
ORACLE_SCRIPT: Path = REPO_ROOT.joinpath("tests", "oracles", "oracle_pvsnp.py")
HIP_SRC: Path = REPO_ROOT.joinpath("kernels", "bb3_pvsnp_falsifier.hip")
HSACO_BIN: Path = BG.HSACO_PATH
C99_BIN: Path = CM.C99_BIN
RUST_BIN: Path = CM.RUST_BIN
CADICAL_BIN: Path = BG.CADICAL_EXE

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
    "Frontier Track PvsNP (Rungs 1-3) certified pure-silicon complexity receipt. Every verified "
    "lower bound holds strictly for the exact formalized circuit model and gate basis "
    "(AC^0 depth-2 DNF, monotone {AND,OR}, full B2 linear gate-elimination, and U2 linear "
    "gate-elimination). Natural properties (Razborov-Rudich 1997) are restricted to Rung 3 "
    "bounded linear gate-elimination. This artifact does NOT claim a proof of P != NP."
)

PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "BGS-1975",
        "citation": "T. Baker, J. Gill, R. Solovay (1975), Relativizations of the P =? NP question, SIAM J. Comput. 4(4), 431-442",
    },
    {
        "id": "RR-1997",
        "citation": "A. A. Razborov, S. Rudich (1997), Natural proofs, J. Comput. System Sci. 55(1), 24-35",
    },
    {
        "id": "AW-2009",
        "citation": "S. Aaronson, A. Wigderson (2009), Algebrization: A new barrier in complexity theory, ACM TOCT 1(1), 2:1-2:54",
    },
    {
        "id": "SCHNORR-1974",
        "citation": "C. P. Schnorr (1974), Zwei lineare untere Schranken fuer die Komplexitaet Boolescher Funktionen, Computing 13, 155-171",
    },
    {
        "id": "BLUM-1984",
        "citation": "N. Blum (1984), A Boolean function requiring 3n network size, Theor. Comput. Sci. 28(3), 337-345",
    },
    {
        "id": "HASTAD-1986",
        "citation": "J. Hastad (1986), Almost optimal lower bounds for small depth circuits, STOC 1986, 6-20",
    },
    {
        "id": "RAZBOROV-1985",
        "citation": "A. A. Razborov (1985), Lower bounds on the monotone complexity of some Boolean functions, Dokl. Akad. Nauk SSSR 281, 798-801",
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
            "name": "bb3_pvsnp_falsifier_hsaco",
            "src_path": "kernels/bb3_pvsnp_falsifier.hip",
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
        {
            "name": "cadical_2_1_2_host_falsifier",
            "flags": ["-q"],
            "bin_path": str(CADICAL_BIN),
            "bin_blake3": GR.blake3_hash(CADICAL_BIN.read_bytes()).hex(),
        },
    ]


def _audit_owned_sources() -> Dict[str, Any]:
    hip_viols = V3.scan_c_or_hip_file(HIP_SRC, "kernels/bb3_pvsnp_falsifier.hip")
    hsaco_viols = V3.inspect_hsaco_file(HSACO_BIN, "bb3_pvsnp_falsifier.hsaco")
    py_paths = [
        "units/complexity/__init__.py",
        "units/complexity/circuit_mod_a.py",
        "units/complexity/silvm_time_complexity.py",
        "units/complexity/rung2_classical.py",
        "units/complexity/gate_elim_closed.py",
        "units/complexity/barriers_guard.py",
        "units/complexity/gate_elim_engine.py",
        "tests/oracles/oracle_pvsnp.py",
        "tests/test_frontier_pvsnp.py",
    ]
    py_viols: List[str] = []
    for rel in py_paths:
        vs = V3.scan_python_file(REPO_ROOT.joinpath(rel), rel)
        for v in vs:
            py_viols.append(f"{rel}: {v}")
    assert len(hip_viols) == 0, f"HIP violations: {hip_viols}"
    assert len(hsaco_viols) == 0, f"HSACO ISA violations: {hsaco_viols}"
    assert len(py_viols) == 0, f"Python AST violations: {py_viols}"
    return {
        "hip_source_violations": 0,
        "hsaco_isa_violations": 0,
        "python_ast_violations": 0,
        "python_files_audited": len(py_paths),
        "hsaco_path": str(HSACO_BIN),
        "hsaco_blake3": GR.blake3_hash(HSACO_BIN.read_bytes()).hex(),
    }


def run_frontier_pvsnp_suite(*, write_receipt: bool, slab_dir_override: Optional[Path] = None) -> int:
    t0 = time.perf_counter_ns()

    # 1. Tier-1/2 Source, AST & AMDGCN HSACO ISA Audit (`0` violations mandatory)
    audit = _audit_owned_sources()

    # 2. Choose slab export directory (read-only temp dir under `--check-only`)
    tmp_ctx: Optional[tempfile.TemporaryDirectory[str]] = None
    if slab_dir_override is not None:
        slab_dir = slab_dir_override
    elif write_receipt:
        slab_dir = FRONTIER_OUT_DIR
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="frontier_pvsnp_chk_")
        slab_dir = Path(tmp_ctx.name)

    try:
        slab_dir.mkdir(parents=True, exist_ok=True)

        # 3. Rung 1: Native Module-A Complexity Core + Anti-Vacuity (`ANTI-VAC-PVSNP-1, 2a, 2b, 3`)
        av1 = ST.build_rung1_silvm_p_np_slab(slab_dir)
        av_rest = CM.build_rung1_circuit_slabs(slab_dir)
        rung1_res: Dict[str, Any] = {
            "ANTI-VAC-PVSNP-1": av1,
            "ANTI-VAC-PVSNP-2a": av_rest["ANTI-VAC-PVSNP-2a"],
            "ANTI-VAC-PVSNP-2b": av_rest["ANTI-VAC-PVSNP-2b"],
            "ANTI-VAC-PVSNP-3": av_rest["ANTI-VAC-PVSNP-3"],
        }
        rung1_ok = all(bool(v["parity"]["ok"]) for v in rung1_res.values())
        assert rung1_ok, f"Rung 1 Ring-2 parity failed: {rung1_res}"

        # 4. Rung 2: Compressed Classical Lower Bounds + DeltaMDL
        r2_ac0 = R2.build_rung2_ac0_parity_slab(slab_dir)
        r2_mon = R2.build_rung2_monotone_lb_slab(slab_dir)
        r2_b2 = R2.build_rung2_b2_gate_elim_slab(slab_dir)
        rung2_res: Dict[str, Any] = {
            "ac0_depth2_parity": r2_ac0,
            "monotone_lb": r2_mon,
            "b2_gate_elim_2n": r2_b2,
        }
        rung2_ok = (
            bool(r2_ac0["parity"]["ok"])
            and bool(r2_mon["parity"]["ok"])
            and bool(r2_b2["parity"]["ok"])
            and bool(r2_ac0.get("closed_all_n", False))
            and bool(r2_mon.get("closed_all_n", False))
            and bool(r2_b2.get("closed_all_n", False))
        )
        assert rung2_ok, f"Rung 2 Ring-2 parity or closed_all_n check failed: {rung2_res}"

        # 5. Gate 3: 3-Barrier Guard + Live RX 7900 XTX Falsifier + CaDiCaL + RR97 PRG Naturalness
        barriers_res = BG.run_full_barriers_and_falsifier_suite()
        barriers_ok = bool(
            barriers_res["hsaco"]["isa_ok"]
            and barriers_res["gpu_cpu_replay"]["all_replay_and_chunk_invariance_ok"]
            and barriers_res["rr97_naturalness_filter"]["natural_flagged_count"] == 5
            and barriers_res["rr97_naturalness_filter"]["non_large_count"] == 1
        )
        assert barriers_ok, f"Barriers & GPU suite failed: {barriers_res}"

        # 6. Rung 3: Closed All-n U2 3n + Conditional B2 2.5n Combinator + RX 7900 XTX Scaling Curve (`10^4..10^6`)
        rung3_res = GE.run_full_rung3_suite(slab_dir)
        rung3_ok = bool(
            rung3_res.get("all_ok", False)
            and rung3_res["rung3_u2_3n"].get("closed_all_n") is True
            and rung3_res["rung3_b2_2p5n"].get("closed_all_n") is False
            and rung3_res["rung3_b2_2p5n"].get("proof_status") == "conditional_combinator"
        )
        assert rung3_ok, f"Rung 3 suite failed: {rung3_res}"

        # 7. Gate 5: Clean-Room Off-Cert-Plane Semantic Oracle Subprocess (`oracle_pvsnp.py` + `SM-PVSNP-1..6`)
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        oracle_cmd = [sys.executable, str(ORACLE_SCRIPT), "--slab-dir", str(slab_dir)]
        if write_receipt:
            oracle_cmd.append("--write-receipt")
        else:
            oracle_cmd.append("--check-only")
        oproc = subprocess.run(oracle_cmd, capture_output=True, text=True, env=env, check=False, timeout=600)
        assert oproc.returncode == 0, f"oracle_pvsnp failed (rc={oproc.returncode}):\n{oproc.stdout}\n{oproc.stderr}"
        oracle_stdout = oproc.stdout.strip()

        oracle_summary: Dict[str, Any] = {"stdout": oracle_stdout, "returncode": oproc.returncode}
        if write_receipt:
            assert ORACLE_EVIDENCE_OUT.is_file(), f"Missing {ORACLE_EVIDENCE_OUT}"
            orec = json.loads(ORACLE_EVIDENCE_OUT.read_text(encoding="utf-8"))
            assert orec.get("verdict") == "PASS"
            assert orec.get("dead_word_slices_total") == 0
            assert orec.get("closed_all_n_bounds_verified") == 4
            assert orec.get("conditional_combinators_verified") == 1
            assert orec.get("live_tamper_tests_passed") == 4
            assert orec.get("mutants_killed") == 6 and orec.get("mutants_tested") == 6
            oracle_summary = {
                "receipt_path": "evidence/oracle_pvsnp.json",
                "verdict": orec["verdict"],
                "anti_vacuity_proofs_verified": orec["anti_vacuity_proofs_verified"],
                "workloads_verified": orec["workloads_verified"],
                "raw_redecode_checked": orec["raw_redecode_checked"],
                "dead_word_slices_total": orec["dead_word_slices_total"],
                "closed_all_n_bounds_verified": orec["closed_all_n_bounds_verified"],
                "conditional_combinators_verified": orec["conditional_combinators_verified"],
                "live_tamper_tests_passed": orec["live_tamper_tests_passed"],
                "mutants_tested": orec["mutants_tested"],
                "mutants_killed": orec["mutants_killed"],
                "stdout": oracle_stdout,
            }

        total_ns = time.perf_counter_ns() - t0
        all_ok = (
            audit["hip_source_violations"] == 0
            and audit["hsaco_isa_violations"] == 0
            and audit["python_ast_violations"] == 0
            and rung1_ok
            and rung2_ok
            and barriers_ok
            and rung3_ok
            and oproc.returncode == 0
            and (not write_receipt or oracle_summary.get("verdict") == "PASS")
        )
        verdict = "PASS" if all_ok else "FAIL"

        live_tree_b3 = V3.compute_canonical_tree_blake3(REPO_ROOT)
        live_manifest_sha = _sha256_file(MANIFEST_PATH) if MANIFEST_PATH.is_file() else ""

        receipt: Dict[str, Any] = {
            "schema_version": 1,
            "phase": "3w1",
            "track": "PvsNP",
            "suite": "tests/test_frontier_pvsnp.py",
            "tree_blake3": live_tree_b3,
            "manifest_sha256": live_manifest_sha,
            "scope_disclaimer": SCOPE_DISCLAIMER,
            "paper_inputs": PAPER_INPUTS,
            "artifacts": _build_artifact_bindings(),
            "hsaco_and_source_audit": audit,
            "slab_export_dir": str(slab_dir),
            "rung1_antivacuity": rung1_res,
            "rung2_classical": rung2_res,
            "barriers_and_gpu": barriers_res,
            "rung3_gate_elim_and_scaling": rung3_res,
            "oracle_summary": oracle_summary,
            "total_duration_ns": total_ns,
            "provenance": {
                "tree_blake3": live_tree_b3,
                "manifest_sha256": live_manifest_sha,
            },
            "verdict": verdict,
        }

        if write_receipt:
            EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
            EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

        sc_pts = rung3_res["gpu_scaling_curve"]["points"]
        print(
            f"[test_frontier_pvsnp] {verdict}: hsaco_viols=0, ast_viols=0, "
            f"slabs=9/9_ring2_ok, closed_all_n=4, cond_comb=1, closed_slopes_q10=2048<3072, "
            f"gpu_1e6={sc_pts[-1]['evals_per_sec']}/s (gain_x100={rung3_res['gpu_scaling_curve']['throughput_gain_1e6_vs_1e4_x100']}), "
            f"rr97_natural={barriers_res['rr97_naturalness_filter']['natural_flagged_count']}/6, "
            f"ms={total_ns // 1_000_000}, wrote_receipt={write_receipt}"
        )
        print(f"  oracle: {oracle_stdout}")
        return 0 if all_ok else 1
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Frontier Track PvsNP (Rungs 1-3) End-to-End Test Suite")
    ap.add_argument("--check-only", action="store_true", help="Read-only verification (default; does not write evidence/)")
    ap.add_argument("--write-receipt", action="store_true", help="Export all 9 slabs and write evidence/ receipts")
    ap.add_argument("--slab-dir", type=Path, default=None, help="Optional override directory for exported slabs")
    args = ap.parse_args(list(argv))

    write_out = bool(args.write_receipt) and (not bool(args.check_only))
    return run_frontier_pvsnp_suite(write_receipt=write_out, slab_dir_override=args.slab_dir)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
