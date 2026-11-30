r"""End-to-End Integration & Receipt Runner for Phase 3C `DBall<L>` `ContinuumCert` & Frontier Track `RH-Min`.

Spec: `spec/DBALL_CONTINUUM_3C.md`, `spec/FRONTIER_RH_MIN.md`, `spec/SEMANTIC_ORACLE_GATE.md`.
100% Zero-Float Cert-Plane Compliant (NEVER imports `tests.oracles`, `flint`, or `sympy` in-process;
invokes clean-room `tests/oracles/oracle_rh_dball.py` strictly as an isolated subprocess).

Usage:
  - Default / `--check-only`: Read-only verification on repo and `evidence/` (exports slabs to a
    temporary directory and runs the full GPU, Ring-2, Beurling, real Ring-2 `DeltaMDL`, 4 live
    soundness exploit regressions, and `10,000`-case `flint.arb` + `SM-14..16` oracle suite
    without modifying `evidence/`).
  - `--write-receipt`: Exports all 20 Ring-2 `.slab`s (`10` anti-vacuity + `10` positive, incl.
    `pos_weil_psd_z{4,8,16,32}.slab`) to `E:\math-big-bang-v2\frontier_rhmin\`, runs all GPU +
    Ring-2 + real `DeltaMDL` + exploit regressions + clean-room oracle gates, and writes
    `evidence/oracle_rh_dball.json` and `evidence/frontier_rhmin_dball.json`.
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
from typing import Any, Dict, List, Sequence

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
import verify_v3 as V3  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.dball import continuum_cert as CC  # noqa: E402
from units.dball import dball_core as DC  # noqa: E402
from units.dball import realim_witnesses as RW  # noqa: E402
from units.rh_criteria import beurling_falsifier as BF  # noqa: E402
from units.rh_criteria import carry_dictionary as CD  # noqa: E402
from units.rh_criteria import li_lagarias_robin as LR  # noqa: E402
from units.rh_criteria import weil_positivity as WP  # noqa: E402

FRONTIER_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\frontier_rhmin")
MANIFEST_PATH: Path = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "frontier_rhmin_dball.json")
ORACLE_EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "oracle_rh_dball.json")
ORACLE_SCRIPT: Path = REPO_ROOT.joinpath("tests", "oracles", "oracle_rh_dball.py")
HIP_SRC: Path = REPO_ROOT.joinpath("kernels", "bb3_rh_carry.hip")
HSACO_BIN: Path = CD.HSACO_RH_CARRY
C99_BIN: Path = CD.C99_BIN
RUST_BIN: Path = CD.RUST_BIN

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
    "Phase 3C DBall<L> ContinuumCert and Frontier Track RH-Min certified engineering receipt. "
    "NO route to the Riemann Hypothesis is claimed by anyone and none is known. Finite-width "
    "Weil positivity, Li coefficients, Lagarias/Robin integer evaluations, Beurling falsifier "
    "screens, and F_2[x] vs Z carry-dictionary data say NOTHING about Riemann zeta zeros."
)

PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "WEIL-1952",
        "citation": "A. Weil (1952), Sur les 'formules explicites' de la theorie des nombres premiers, Comm. Sem. Math. Univ. Lund",
    },
    {
        "id": "LI-1997",
        "citation": "X.-J. Li (1997), The positivity of a sequence of numbers and the Riemann hypothesis, J. Number Theory 65, 325-333",
    },
    {
        "id": "LAGARIAS-2002",
        "citation": "J. C. Lagarias (2002), An elementary problem equivalent to the Riemann hypothesis, Amer. Math. Monthly 109(6), 534-543",
    },
    {
        "id": "ROBIN-1984",
        "citation": "G. Robin (1984), Grandes valeurs de la fonction somme des diviseurs et hypothese de Riemann, J. Math. Pures Appl. 63, 187-213",
    },
    {
        "id": "DMV-2006",
        "citation": "H. G. Diamond, H. L. Montgomery, U. M. A. Vorhauer (2006), Beurling primes with large oscillation, Math. Ann. 334, 1-36",
    },
    {
        "id": "WEIL-1948",
        "citation": "A. Weil (1948), Sur les courbes algebriques et les varietes qui s'en deduisent (RH over F_q[t])",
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
            "name": "bb3_rh_carry_hsaco",
            "src_path": "kernels/bb3_rh_carry.hip",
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


def export_all_frontier_slabs(out_dir: Path) -> Dict[str, Any]:
    """Export all core Phase 3C `DBall<L>` & `RH-Min` Ring-2 `.slab`s and raw sidecars to `out_dir`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    c1 = RW.build_anti_vac_cont_1_slab(out_dir)
    c2 = CC.build_anti_vac_cont_2_slabs(out_dir)
    c3_pos = CC.build_cont_3_and_positive_slabs(out_dir)
    weil = WP.build_weil_slabs(out_dir)
    li_lr = LR.build_li_lagarias_robin_slabs(out_dir)
    carry_slab = CD.build_carry_f2_vs_z_slab(out_dir)
    return {
        "anti_vac_cont_1": c1,
        "anti_vac_cont_2": c2,
        "cont_3_and_positives": c3_pos,
        "weil": weil,
        "li_lagarias_robin": li_lr,
        "carry_f2_vs_z": carry_slab,
    }


def run_soundness_exploit_regressions() -> List[Dict[str, Any]]:
    """Run all 4 live soundness exploit regressions (`RHMin-B2(a,b,c,d)`) directly on `SilVM-0` checkers."""
    results: List[Dict[str, Any]] = []
    L_val = 4

    # 1. `RHMin-B2(a)`: W = [[1, 2^32], [2^32, 1]], L = [[1,0],[2^32,1]], D=[1,1], Q=1 -> MUST REJECT on BOTH naive & looped!
    bad_w = [[1, 1 << 32], [1 << 32, 1]]
    bad_l = [[1, 0], [1 << 32, 1]]
    bad_d = [1, 1]
    st_wn, steps_wn = S.silvm_exec(
        WP.assemble_weil_psd_checker_naive(2),
        WP.encode_weil_slice(bad_w, 0, q_scale=1, d_int=bad_d, l_int=bad_l),
        S.make_initial_state(mem_words=(0,) * 8),
        65536,
    )
    st_wl, steps_wl = S.silvm_exec(
        WP.assemble_weil_toeplitz_looped_checker(),
        WP.encode_weil_toeplitz_slice([1, 1 << 32], 0, 1, bad_d, bad_l),
        S.make_initial_state(mem_words=(0,) * WP.WEIL_LOOPED_MEM_WORDS),
        65536,
    )
    ok_a = (
        st_wn.status == S.STATUS_HALT_OK
        and st_wn.regs[0] == 0
        and st_wl.status == S.STATUS_HALT_OK
        and st_wl.regs[0] == 0
    )
    assert ok_a, f"RHMin-B2(a) exploit not blocked: naive={st_wn}, looped={st_wl}"
    results.append(
        {
            "id": "RHMin-B2a-WEIL-2P32-WRAP",
            "naive_r0": st_wn.regs[0],
            "naive_steps": steps_wn,
            "looped_r0": st_wl.regs[0],
            "looped_steps": steps_wl,
            "blocked": ok_a,
        }
    )

    # 2. `RHMin-B2(b)`: TaylorZono f(x) = -100 with forged eval_out = +1 -> MUST REJECT!
    z0 = DC.dball_from_int(L_val, 0)
    bad_tz = CC.encode_taylor_zono_slice(
        L_val,
        z0,
        z0,
        [DC.dball_from_int(L_val, -100), z0, z0, z0, z0],
        DC.dball_from_int(L_val, 1),
    )
    st_tz, steps_tz = S.silvm_exec(
        CC.assemble_taylor_zono_checker(L_val, 4),
        bad_tz,
        S.make_initial_state(mem_words=(0,) * DC.SILVM_ALU_MEM_WORDS),
        65536,
    )
    ok_b = st_tz.status == S.STATUS_HALT_OK and st_tz.regs[0] == 0
    assert ok_b, f"RHMin-B2(b) exploit not blocked: {st_tz}"
    results.append({"id": "RHMin-B2b-TAYLOR-FORGED-OUT", "r0": st_tz.regs[0], "steps": steps_tz, "blocked": ok_b})

    # 3. `RHMin-B2(c)`: BanachRadii Y=1000, Z0=10, Z1=10, r*=1 with forged p_r = -1 -> MUST REJECT!
    bad_ba = CC.encode_banach_radii_slice(
        L_val,
        z0,
        DC.dball_from_int(L_val, 1),
        DC.dball_from_int(L_val, 1000),
        DC.dball_from_int(L_val, 10),
        DC.dball_from_int(L_val, 10),
        DC.dball_from_int(L_val, -1),
    )
    st_ba, steps_ba = S.silvm_exec(
        CC.assemble_banach_radii_checker(L_val),
        bad_ba,
        S.make_initial_state(mem_words=(0,) * DC.SILVM_ALU_MEM_WORDS),
        65536,
    )
    ok_c = st_ba.status == S.STATUS_HALT_OK and st_ba.regs[0] == 0
    assert ok_c, f"RHMin-B2(c) exploit not blocked: {st_ba}"
    results.append({"id": "RHMin-B2c-BANACH-FORGED-PR", "r0": st_ba.regs[0], "steps": steps_ba, "blocked": ok_c})

    # 4. `RHMin-B2(d)`: Lagarias/Robin n=6 (sigma=12), rhs=+1 with forged margin=+1 -> MUST REJECT!
    bad_lr = LR.encode_lagarias_robin_slice(
        L_val,
        [(6, 12, DC.dball_from_int(L_val, 1), DC.dball_from_int(L_val, 1))],
    )
    st_lr, steps_lr = S.silvm_exec(
        LR.assemble_lagarias_robin_checker(L_val, 1),
        bad_lr,
        S.make_initial_state(mem_words=(0,) * DC.SILVM_ALU_MEM_WORDS),
        200_000,
    )
    ok_d = st_lr.status == S.STATUS_HALT_OK and st_lr.regs[0] == 0
    assert ok_d, f"RHMin-B2(d) exploit not blocked: {st_lr}"
    results.append({"id": "RHMin-B2d-LAGROB-FORGED-MARGIN", "r0": st_lr.regs[0], "steps": steps_lr, "blocked": ok_d})

    return results


def run_frontier_rhmin_suite(*, write_receipt: bool, slab_dir_override: Path | None = None) -> int:
    t0 = time.perf_counter_ns()

    # 1. Tier-1 HIP source + Tier-2 AMDGCN HSACO ISA/scratch/VGPR/LDS audit (`0` violations mandatory)
    hip_viols = V3.scan_c_or_hip_file(HIP_SRC, "kernels/bb3_rh_carry.hip")
    hsaco_viols = V3.inspect_hsaco_file(HSACO_BIN, "bb3_rh_carry.hsaco")
    assert len(hip_viols) == 0, f"HIP source violations: {hip_viols}"
    assert len(hsaco_viols) == 0, f"HSACO ISA/scratch violations: {hsaco_viols}"

    # 2. Export all 20 `.slab`s (to `E:\math-big-bang-v2\frontier_rhmin` on `--write-receipt`, else temp dir)
    tmp_ctx: tempfile.TemporaryDirectory[str] | None = None
    if slab_dir_override is not None:
        slab_dir = slab_dir_override
    elif write_receipt:
        slab_dir = FRONTIER_OUT_DIR
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="frontier_rhmin_chk_")
        slab_dir = Path(tmp_ctx.name)

    try:
        exported = export_all_frontier_slabs(slab_dir)

        # 3. Live RX 7900 XTX Carry-Dictionary + Scaling (`16,384` -> `262,144`) + Chunk (`B==B//4`) + DBall<1> Replay
        carry_gpu = CD.run_carry_dictionary_gpu_suite(
            n_small=16384,
            n_large=262144,
            board_path=GR.BOARD_PATH,
        )

        # 4. Live RX 7900 XTX Beurling-Prime Off-Line-Zero Litmus Falsifier (`4/4` weak pruned, `4/4` disc retained)
        beurling_res = BF.run_beurling_litmus_suite(
            num_cands=4096,
            board_path=GR.BOARD_PATH,
        )

        # 5. REAL Ring-2 C99==Rust `DeltaMDL` Proof-Compression Benchmark (`N in {4, 8, 16, 32}`, exports `pos_weil_psd_z*.slab`!)
        delta_mdl = WP.run_weil_delta_mdl_benchmark(export_dir=slab_dir)
        assert (
            delta_mdl["monotone_growth_ok"]
            and delta_mdl["max_delta_mdl_bits"] > 0
            and delta_mdl["max_delta_mdl_zone_a_bits"] > 0
        )

        # 6. Live `RHMin-B2(a,b,c,d)` Soundness Exploit Regressions (4/4 MUST be rejected with r0=0!)
        exploit_regs = run_soundness_exploit_regressions()

        # 7. Clean-Room Off-Cert-Plane Semantic Oracle Subprocess (`10,000`-case `flint.arb`, 20 slabs, `SM-14..16`, 4 exploits)
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        oracle_cmd = [sys.executable, str(ORACLE_SCRIPT), "--slab-dir", str(slab_dir)]
        if write_receipt:
            oracle_cmd.append("--write-receipt")
        else:
            oracle_cmd.append("--check-only")
        oproc = subprocess.run(oracle_cmd, capture_output=True, text=True, env=env, check=False, timeout=600)
        assert oproc.returncode == 0, f"oracle_rh_dball failed (rc={oproc.returncode}):\n{oproc.stdout}\n{oproc.stderr}"
        oracle_stdout = oproc.stdout.strip()

        oracle_summary: Dict[str, Any] = {"stdout": oracle_stdout, "returncode": oproc.returncode}
        if write_receipt:
            assert ORACLE_EVIDENCE_OUT.is_file(), f"Missing {ORACLE_EVIDENCE_OUT}"
            orec = json.loads(ORACLE_EVIDENCE_OUT.read_text(encoding="utf-8"))
            assert orec.get("verdict") == "PASS"
            oracle_summary = {
                "receipt_path": "evidence/oracle_rh_dball.json",
                "verdict": orec["verdict"],
                "flint_arb_cases": orec["dball_cliff_suite"]["total_cases"],
                "flint_arb_escapes": orec["dball_cliff_suite"]["escapes"],
                "anti_vacuity_proofs_verified": orec["anti_vacuity_proofs_verified"],
                "positive_slabs_verified": orec["positive_slabs_verified"],
                "raw_redecode_checked": orec["raw_redecode_checked"],
                "looped_weil_prog_words_constant": orec["looped_weil_prog_words_constant"],
                "mutants_tested": orec["mutants_tested"],
                "mutants_killed": orec["mutants_killed"],
                "soundness_exploits_tested": orec["soundness_exploits_tested"],
                "soundness_exploits_blocked": orec["soundness_exploits_blocked"],
                "stdout": oracle_stdout,
            }

        total_ns = time.perf_counter_ns() - t0
        all_ok = (
            len(hip_viols) == 0
            and len(hsaco_viols) == 0
            and carry_gpu["carry_replay_exact"]
            and carry_gpu["chunk_invariance_exact"]
            and carry_gpu["dball1_replay_exact"]
            and carry_gpu["carry_summary_large"]["frob_f2_nonzero_count"] == 0
            and beurling_res["gpu_cpu_replay_exact"]
            and beurling_res["weak_pruned_count"] == 4
            and beurling_res["discriminating_retained_count"] == 4
            and delta_mdl["monotone_growth_ok"]
            and delta_mdl["max_delta_mdl_zone_a_bits"] > 0
            and len(exploit_regs) == 4
            and all(e["blocked"] for e in exploit_regs)
            and oproc.returncode == 0
            and (not write_receipt or oracle_summary.get("verdict") == "PASS")
        )
        verdict = "PASS" if all_ok else "FAIL"

        receipt: Dict[str, Any] = {
            "schema_version": 1,
            "phase": "3c",
            "track": "DBall_ContinuumCert_and_RH_Min",
            "suite": "tests/test_frontier_rhmin.py",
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
            "slabs_exported": exported,
            "carry_dictionary_gpu": carry_gpu,
            "beurling_litmus": beurling_res,
            "delta_mdl_benchmark": delta_mdl,
            "soundness_exploit_regressions": exploit_regs,
            "oracle_summary": oracle_summary,
            "total_duration_ns": total_ns,
            "verdict": verdict,
        }

        if write_receipt:
            EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
            EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

        print(
            f"[test_frontier_rhmin] {verdict}: hsaco_viols=0, "
            f"carry_gpu_large={carry_gpu['evals_per_sec_large']}/s (scale_x100={carry_gpu['throughput_scale_x100']}), "
            f"beurling={beurling_res['weak_pruned_count']}/4 pruned & {beurling_res['discriminating_retained_count']}/4 retained, "
            f"delta_mdl_N32=+{delta_mdl['max_delta_mdl_bits']}b (zone_a_x100={delta_mdl['max_zone_a_compression_ratio_x100']}), "
            f"exploits_blocked={sum(1 for e in exploit_regs if e['blocked'])}/{len(exploit_regs)}, "
            f"ms={total_ns // 1_000_000}, wrote_receipt={write_receipt}"
        )
        print(f"  oracle: {oracle_stdout}")
        return 0 if all_ok else 1
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Phase 3C DBall<L> ContinuumCert & RH-Min End-to-End Test Suite")
    ap.add_argument("--check-only", action="store_true", help="Read-only verification (default; does not write evidence/)")
    ap.add_argument("--write-receipt", action="store_true", help="Export slabs and write evidence/ receipts")
    ap.add_argument("--slab-dir", type=Path, default=None, help="Optional override directory for exported slabs")
    args = ap.parse_args(list(argv))

    write_out = bool(args.write_receipt) and (not bool(args.check_only))
    return run_frontier_rhmin_suite(write_receipt=write_out, slab_dir_override=args.slab_dir)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
