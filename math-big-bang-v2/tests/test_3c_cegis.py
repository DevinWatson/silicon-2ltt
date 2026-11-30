r"""End-to-End Integration & Receipt Runner for Phase 3C Wave 2 (`IW-CEGIS-EG` & `IM-CO-CEGIS`).

Spec: `spec/CEGIS_COINDUCTION_3C.md`, `spec/SEMANTIC_ORACLE_GATE.md` (§§3.5, 4: `IM-NEG-1..4`, `SM-17`, `SM-18`).
100% Zero-Float Cert-Plane Compliant (NEVER imports `tests.oracles`, `flint`, or `sympy` in-process;
invokes clean-room `tests/oracles/oracle_3c_cegis.py` strictly as an isolated subprocess).

Usage:
  - Default / `--check-only`: Read-only verification on repo and `evidence/` (exports all 16
    Ring-2 `.slab`s to a temporary directory and runs Tier-1/Tier-2 HIP+HSACO audit, live RX 7900 XTX
    64-witness `IW-SemSig` replay + `B == B//4` chunk invariance + fuel-overflow non-collision suite,
    E-graph rippling + anti-unification speculation (`depth <= 3`), Ring-2 opposite-CCX verification
    of all 16 `.slab`s, live `IM-NEG-1..4` regressions, and the clean-room `oracle_3c_cegis.py`
    subprocess including `2/2` live semantic mutant kills on `SM-17` & `SM-18`, WITHOUT modifying
    `evidence/` or `E:\math-big-bang-v2\phase3c_cegis\`).
  - `--write-receipt`: Exports all 16 Ring-2 `.slab`s to `E:\math-big-bang-v2\phase3c_cegis\`,
    runs all suites & clean-room oracle gates, and writes `evidence/oracle_3c_cegis.json` and
    `evidence/step3c_cegis.json`.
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
from units import silvm_asm as S  # noqa: E402
from units.cegis import im_co_cegis as IM  # noqa: E402
from units.cegis import iw_cegis_eg as IW  # noqa: E402

SLAB_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\phase3c_cegis")
MANIFEST_PATH: Path = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "step3c_cegis.json")
ORACLE_EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "oracle_3c_cegis.json")
ORACLE_SCRIPT: Path = REPO_ROOT.joinpath("tests", "oracles", "oracle_3c_cegis.py")
HIP_SRC: Path = REPO_ROOT.joinpath("kernels", "bb3_iw_semsig.hip")
HSACO_BIN: Path = IW.HSACO_IW_SEMSIG
C99_BIN: Path = IW.C99_BIN
RUST_BIN: Path = IW.RUST_BIN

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
    "Phase 3C Wave 2 certified engineering receipt for IW-CEGIS-EG inductive dominoes and "
    "predicative IM-CO-CEGIS coinductive bisimulation. GPU 64-witness IW-SemSig evaluation "
    "screens candidate equations only and never certifies universal claims. Every universal "
    "inductive law, Forded/Hedberg UIP theorem, predicative causal combinator bisimulation, "
    "MSB/LSB lag-invariant bisimulation, unfolded-DEF COIH guard, signed-digit apartness witness, "
    "and IM-NEG-1..4 anti-vacuity refutation is certified strictly by Ring-2 opposite-CCX "
    "siv3_check_gcc_o2.exe == siv3.exe parity at axiom_mask = 0x0000, caps = 0. "
    "This artifact does NOT claim a proof of RH or any open millennium problem."
)

PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "HEDBERG-1998",
        "citation": "M. Hedberg (1998), A coherence theorem for Martin-Loef's type theory, J. Funct. Program. 8(4), 413-436",
    },
    {
        "id": "MCBRIDE-1999",
        "citation": "C. McBride (1999), Dependently Typed Functional Programs and their Proofs (Fording for indexed inductive families), PhD Thesis, Univ. of Edinburgh",
    },
    {
        "id": "BUNDY-1993",
        "citation": "A. Bundy, A. Stevens, F. van Harmelen, A. Ireland, A. Smaill (1993), Rippling: A heuristic for guiding inductive proofs, Artif. Intell. 62(2), 185-253",
    },
    {
        "id": "POUS-2016",
        "citation": "D. Pous (2016), Coinduction All the Way Up, LICS 2016, 307-316 (replaced by strictly predicative Nat-iterated Module-A causal combinators; no impredicative join used)",
    },
    {
        "id": "AVIZIENIS-1961",
        "citation": "A. Avizienis (1961), Signed-digit number representations for fast parallel arithmetic, IRE Trans. Electron. Comput. EC-10(3), 389-400",
    },
    {
        "id": "COCKETT-2001",
        "citation": "J. R. B. Cockett (2001), Deforestation, program transformation, and cut-elimination (MSB/LSB stream transducers and signed-digit apartness threshold |P_k| >= 3)",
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
            "name": "bb3_iw_semsig_hsaco",
            "src_path": "kernels/bb3_iw_semsig.hip",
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


def run_im_neg_regressions() -> List[Dict[str, Any]]:
    """Run all 5 live `IM-NEG-1..4` negative rejections across both reference & `SilVM-0` checkers."""
    canon = IM.canonical_frontiers_and_specs()
    bisim_prog = IM.assemble_im_bisim_checker(enforce_c0=True, swap_mode=False)
    coih_prog = IM.assemble_im_coih_checker(unfold_defs=True)
    apr_prog = IM.assemble_im_apartness_checker()

    out: List[Dict[str, Any]] = []

    # IM-NEG-1
    ok1, r1 = IM.check_bisim_frontier_ref(canon["im_neg_1"])
    st1, steps1 = S.silvm_exec(
        bisim_prog, IM.encode_bisim_frontier(canon["im_neg_1"]), S.make_initial_state(mem_words=(0,) * 80), 50_000
    )
    blk1 = (not ok1) and (st1.status == S.STATUS_HALT_OK) and (st1.regs[0] == 0)
    assert blk1, f"IM-NEG-1 not rejected: ref=({ok1},{r1}), vm={st1}"
    out.append({"id": "IM-NEG-1", "ref_reason": r1, "vm_r0": st1.regs[0], "vm_steps": steps1, "rejected": blk1})

    # IM-NEG-2a (MSB on LSB)
    ok2a, r2a = IM.check_bisim_frontier_ref(canon["im_neg_2a"])
    st2a, steps2a = S.silvm_exec(
        bisim_prog, IM.encode_bisim_frontier(canon["im_neg_2a"]), S.make_initial_state(mem_words=(0,) * 80), 50_000
    )
    blk2a = (not ok2a) and (st2a.status == S.STATUS_HALT_OK) and (st2a.regs[0] == 0)
    assert blk2a, f"IM-NEG-2a not rejected: ref=({ok2a},{r2a}), vm={st2a}"
    out.append({"id": "IM-NEG-2a", "ref_reason": r2a, "vm_r0": st2a.regs[0], "vm_steps": steps2a, "rejected": blk2a})

    # IM-NEG-2b (LSB on MSB)
    ok2b, r2b = IM.check_bisim_frontier_ref(canon["im_neg_2b"])
    st2b, steps2b = S.silvm_exec(
        bisim_prog, IM.encode_bisim_frontier(canon["im_neg_2b"]), S.make_initial_state(mem_words=(0,) * 80), 50_000
    )
    blk2b = (not ok2b) and (st2b.status == S.STATUS_HALT_OK) and (st2b.regs[0] == 0)
    assert blk2b, f"IM-NEG-2b not rejected: ref=({ok2b},{r2b}), vm={st2b}"
    out.append({"id": "IM-NEG-2b", "ref_reason": r2b, "vm_r0": st2b.regs[0], "vm_steps": steps2b, "rejected": blk2b})

    # IM-NEG-3 (DEF-wrapped TAIL hiding unguarded COIH)
    ok3, md3, r3 = IM.check_coih_guarded_ref(canon["im_neg_3"], unfold_defs=True)
    st3, steps3 = S.silvm_exec(
        coih_prog, IM.encode_coih_spec(canon["im_neg_3"]), S.make_initial_state(mem_words=(0,) * 384), 50_000
    )
    blk3 = (not ok3) and (st3.status == S.STATUS_HALT_OK) and (st3.regs[0] == 0)
    assert blk3, f"IM-NEG-3 not rejected: ref=({ok3},{md3},{r3}), vm={st3}"
    out.append(
        {
            "id": "IM-NEG-3",
            "ref_reason": r3,
            "min_depth": md3,
            "vm_r0": st3.regs[0],
            "vm_steps": steps3,
            "rejected": blk3,
        }
    )

    # IM-NEG-4 (|P_k| = 2 MUST NOT refute; |P_k| >= 3 MUST refute!)
    d1_p2, d2_p2 = canon["im_neg_4_p2_prefix3"]
    ok4_p2, pk4_p2 = IM.check_signed_digit_apartness_ref(d1_p2, d2_p2)
    st4_p2, steps4_p2 = S.silvm_exec(
        apr_prog, IM.encode_apartness_prefix(d1_p2, d2_p2), S.make_initial_state(mem_words=(0,) * 16), 20_000
    )
    d1_p3, d2_p3 = canon["im_apart_p3_tight"]
    ok4_p3, pk4_p3 = IM.check_signed_digit_apartness_ref(d1_p3, d2_p3)
    st4_p3, steps4_p3 = S.silvm_exec(
        apr_prog, IM.encode_apartness_prefix(d1_p3, d2_p3), S.make_initial_state(mem_words=(0,) * 16), 20_000
    )
    blk4 = (
        (not ok4_p2)
        and abs(pk4_p2) == 2
        and st4_p2.status == S.STATUS_HALT_OK
        and st4_p2.regs[0] == 0
        and ok4_p3
        and abs(pk4_p3) == 3
        and st4_p3.status == S.STATUS_HALT_OK
        and st4_p3.regs[0] == 1
    )
    assert blk4, f"IM-NEG-4 boundary check failed: p2=({ok4_p2},{pk4_p2},{st4_p2}), p3=({ok4_p3},{pk4_p3},{st4_p3})"
    out.append(
        {
            "id": "IM-NEG-4",
            "p2_P_k": pk4_p2,
            "p2_vm_r0": st4_p2.regs[0],
            "p2_vm_steps": steps4_p2,
            "p3_P_k": pk4_p3,
            "p3_vm_r0": st4_p3.regs[0],
            "p3_vm_steps": steps4_p3,
            "rejected": blk4,
        }
    )

    return out


def run_step3c_cegis_suite(*, write_receipt: bool, slab_dir_override: Optional[Path] = None) -> int:
    t0_ns = time.perf_counter_ns()

    # 1. Tier-1 HIP source + Tier-2 AMDGCN HSACO audit (`0` violations mandatory)
    hip_viols = V3.scan_c_or_hip_file(HIP_SRC, "kernels/bb3_iw_semsig.hip")
    hsaco_viols = V3.inspect_hsaco_file(HSACO_BIN, "bb3_iw_semsig.hsaco")
    assert len(hip_viols) == 0, f"HIP source violations: {hip_viols}"
    assert len(hsaco_viols) == 0, f"HSACO ISA/scratch violations: {hsaco_viols}"

    # 2. Live RX 7900 XTX 64-Witness LDS `IW-SemSig` Replay + `B == B//4` Chunk Invariance + Fuel-Overflow Masking
    gpu_raw = IW.run_iw_semsig_gpu_suite(batch_size=2048, board_path=GR.BOARD_PATH)
    raw_pair_bytes = bytes(gpu_raw["raw_pair_bytes"])
    num_pairs = len(gpu_raw["pair_records"])
    gpu_summary = {k: v for k, v in gpu_raw.items() if k != "raw_pair_bytes"}
    gpu_summary["raw_pair_bytes_len"] = len(raw_pair_bytes)

    # 3. E-Graph Rippling + Anti-Unification Lemma Speculation (`depth <= 3`)
    rippling_res = IW.run_rippling_and_speculation_engine()

    # 4. Export & Opposite-CCX Ring-2 Verify ALL 16 `.slab`s (6 `IW-CEGIS-EG` + 10 `IM-CO-CEGIS`)
    tmp_ctx: Optional[tempfile.TemporaryDirectory[str]] = None
    if slab_dir_override is not None:
        slab_dir = slab_dir_override
    elif write_receipt:
        slab_dir = SLAB_OUT_DIR
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="step3c_cegis_chk_")
        slab_dir = Path(tmp_ctx.name)

    try:
        iw_slabs = IW.export_all_iw_cegis_slabs(slab_dir, gpu_pair_bytes=raw_pair_bytes, num_pairs=num_pairs)
        im_slabs = IM.export_all_im_co_cegis_slabs(slab_dir)

        # 5. Live `IM-NEG-1..4` Regression Suite
        im_neg_regs = run_im_neg_regressions()

        # 6. Isolated Subprocess Invocation of Clean-Room Off-Cert-Plane `tests/oracles/oracle_3c_cegis.py`
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        oracle_cmd = [sys.executable, str(ORACLE_SCRIPT), "--slab-dir", str(slab_dir)]
        if write_receipt:
            oracle_cmd.append("--write-receipt")
        else:
            oracle_cmd.append("--check-only")
        oproc = subprocess.run(oracle_cmd, capture_output=True, text=True, env=env, check=False, timeout=600)
        assert oproc.returncode == 0, (
            f"oracle_3c_cegis failed (rc={oproc.returncode}):\nSTDOUT:\n{oproc.stdout}\nSTDERR:\n{oproc.stderr}"
        )
        oracle_stdout = oproc.stdout.strip()

        oracle_summary: Dict[str, Any] = {"stdout": oracle_stdout, "returncode": oproc.returncode}
        if write_receipt:
            assert ORACLE_EVIDENCE_OUT.is_file(), f"Missing {ORACLE_EVIDENCE_OUT}"
            orec = json.loads(ORACLE_EVIDENCE_OUT.read_text(encoding="utf-8"))
            assert orec.get("verdict") == "PASS", f"Oracle receipt verdict != PASS: {orec.get('verdict')}"
            oracle_summary = {
                "receipt_path": "evidence/oracle_3c_cegis.json",
                "verdict": orec["verdict"],
                **orec["summary"],
                "stdout": oracle_stdout,
            }

        total_ns = time.perf_counter_ns() - t0_ns
        all_ok = (
            len(hip_viols) == 0
            and len(hsaco_viols) == 0
            and gpu_summary["gpu_cpu_replay_exact"]
            and gpu_summary["chunk_invariance_exact"]
            and gpu_summary["false_collision_count"] == 0
            and gpu_summary["truncated_pairs_blocked"] >= 2
            and rippling_res["initially_blocked"]
            and rippling_res["rippling_unblocked_and_closed"]
            and rippling_res["max_speculation_depth"] <= 3
            and rippling_res["lemmas_discovered_count"] >= 8
            and rippling_res["false_generalizations_rejected_count"] >= 3
            and len(im_neg_regs) == 5
            and all(x["rejected"] for x in im_neg_regs)
            and oproc.returncode == 0
            and (not write_receipt or oracle_summary.get("verdict") == "PASS")
        )
        verdict = "PASS" if all_ok else "FAIL"

        receipt: Dict[str, Any] = {
            "schema_version": "step3c_cegis.v1",
            "phase": "3c",
            "track": "IW_CEGIS_EG_and_IM_CO_CEGIS",
            "suite": "tests/test_3c_cegis.py",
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
            "gpu_iw_semsig": gpu_summary,
            "rippling_speculation": rippling_res,
            "slab_export_dir": str(slab_dir),
            "iw_cegis_slabs": iw_slabs,
            "im_co_cegis_slabs": im_slabs,
            "im_neg_regressions": im_neg_regs,
            "oracle_summary": oracle_summary,
            "total_duration_ns": total_ns,
            "verdict": verdict,
        }

        if write_receipt:
            EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
            EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")

        print(
            f"[test_3c_cegis] {verdict}: hsaco_viols=0, "
            f"gpu_replay={gpu_summary['gpu_cpu_replay_exact']}, chunk_b4={gpu_summary['chunk_invariance_exact']}, "
            f"false_coll={gpu_summary['false_collision_count']}, "
            f"rippling={rippling_res['lemmas_discovered_count']} discovered / {rippling_res['false_generalizations_rejected_count']} rejected, "
            f"slabs=16 (6 IW + 10 IM), im_neg={sum(1 for x in im_neg_regs if x['rejected'])}/5, "
            f"ms={total_ns // 1_000_000}, wrote_receipt={write_receipt}"
        )
        print(f"  oracle: {oracle_stdout}")
        return 0 if all_ok else 1
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Phase 3C Wave 2 IW-CEGIS-EG & IM-CO-CEGIS End-to-End Test Suite")
    ap.add_argument("--check-only", action="store_true", help="Read-only verification (default; does not write evidence/)")
    ap.add_argument("--write-receipt", action="store_true", help="Export 16 slabs and write evidence/ receipts")
    ap.add_argument("--slab-dir", type=Path, default=None, help="Optional override directory for exported slabs")
    args = ap.parse_args(list(argv))

    write_out = bool(args.write_receipt) and (not bool(args.check_only))
    return run_step3c_cegis_suite(write_receipt=write_out, slab_dir_override=args.slab_dir)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
