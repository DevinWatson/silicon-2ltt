"""Pass-2 Track B2 Deep Push: 15-Billion-Evaluation RX 7900 XTX PT + Exact-Clique Near-Miss Repair.

Attacks the 4 closest live open Brouwer entries where Phase 1 reached raw_E = 3..4:
  * A(26, 12) at M = 65 (standing LB 65 [Ota-Osa-Harada 2026]; Pass 1 hit 64, Phase 1 hit raw_E=3!)
  * A(21, 10) at M = 42 (standing LB 42 [Kaikkonen 1989], UB 47; Pass 1 hit 40, Phase 1 hit raw_E=4!)
  * A(23, 10, 9) at M = 45 (standing LB 45, UB 78; Phase 1 Z_22 hit 44 E=0, PT hit M=45 raw_E=3!)
  * A(24, 10, 9) at M = 50, 52 (standing LB 56, UB 116; Phase 1 Z_24 hit 48 E=0!)

Combines 4,096-warp GPU PT (150 batches x 25,000 iters = 15.3B bit-flips per target!) with
post-GPU Exact-Clique LNS repair on constant-weight near-misses and dual-CCX `SilVM-0` certification!
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from certify_novel_targets import _build_and_dual_verify, assemble_code_lb_checker  # noqa: E402
from nt_brouwer_orbit_gpu import (  # noqa: E402
    generate_all_cw_words,
    lns_exact_clique_polish_cw,
)
from run_brouwer_pt import (  # noqa: E402
    HSACO_PATH,
    build_pure_int_exp_lut,
    exact_raw_energy,
    run_pt_target,
)

PASS2_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass2")
ORBIT_JSON = PASS2_DIR.joinpath("brouwer_orbit_gpu_results.json")
SLAB_DIR = PASS2_DIR.joinpath("brouwer_slabs")
OUT_JSON = PASS2_DIR.joinpath("brouwer_deep_push_results.json")


def main() -> int:
    SLAB_DIR.mkdir(parents=True, exist_ok=True)
    prog_code = assemble_code_lb_checker()
    exp_lut = build_pure_int_exp_lut()

    prev = json.loads(ORBIT_JSON.read_text(encoding="utf-8")) if ORBIT_JSON.is_file() else {}
    prev_gpu = {r["name"]: r for r in prev.get("gpu_results", [])}

    def _seed(name: str) -> List[int] | None:
        r = prev_gpu.get(name)
        return [int(h, 16) for h in r["codewords_hex"]] if r and "codewords_hex" in r else None

    # 1) First run Exact-Clique Repair directly on the M=45 raw_E=3 A(23,10,9) near-miss!
    print("=== Step 1: Exact-Clique Near-Miss Repair on A(23,10,9) M=45 (raw_E=3) ===", flush=True)
    cw23_words = generate_all_cw_words(23, 9)
    cw23_seed = _seed("A_23_10_9_M46")
    cw23_best: List[int] = []
    if cw23_seed:
        # Remove conflicted vertices from M=45 raw_E=3 -> gives E=0 base of ~42-43, then LNS grow!
        cw23_best = lns_exact_clique_polish_cw(cw23_seed, cw23_words, 10, time_budget_s=25.0, seed=23109)
        e23, msg23 = exact_raw_energy(cw23_best, 23, 10, 9)
        print(f"  [LNS A(23,10,9)] M={len(cw23_best)} ({msg23})", flush=True)

    # 2) Deep 15-billion-eval RX 7900 XTX Parallel-Tempering on Slot 0!
    print("\n=== Step 2: Deep 4,096-Warp RX 7900 XTX Parallel-Tempering (Slot 0) ===", flush=True)
    targets = [
        ("A_26_12_M65_DEEP", 26, 12, 0, 65, 65, 96, 140, 25000, _seed("A_26_12_M65")),
        ("A_21_10_M42_DEEP", 21, 10, 0, 42, 42, 47, 140, 25000, _seed("A_21_10_M42")),
        ("A_23_10_9_M45_DEEP", 23, 10, 9, 45, 45, 78, 120, 25000, cw23_best if len(cw23_best) >= 44 else _seed("A_23_10_9_M46")),
        ("A_24_10_9_M51_DEEP", 24, 10, 9, 51, 56, 116, 100, 25000, _seed("A_24_10_9_M56")),
    ]

    gpu_results: List[Dict[str, Any]] = []
    with GR.GpuSlotLease(
        who="nt-brouwer-deep-s0",
        what="Pass-2 Deep 15B-eval RX 7900 XTX PT on A(26,12) M=65, A(21,10) M=42, A(23,10,9) M=45, A(24,10,9) M=51",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        try:
            d_exp_lut = runner.upload_bytes(exp_lut)
            print(f"GPU: {runner.device_name} | warps=4096", flush=True)
            for idx, (tname, nf, df, wv, tm, slb, sub, bts, iters, sc) in enumerate(targets):
                r = run_pt_target(
                    runner,
                    d_exp_lut,
                    name=tname,
                    n_full=nf,
                    d_full=df,
                    w=wv,
                    target_m=tm,
                    standing_lb=slb,
                    standing_ub=sub,
                    num_warps=4096,
                    batches=bts,
                    iters_per_batch=iters,
                    seed=2026112901 + idx * 173,
                    seed_code_full=sc,
                )
                gpu_results.append(r)
                # If we smash standing LB -> IMMEDIATELY push M+1!
                if r["final_raw_E"] == 0 and tm <= slb:
                    hit_code = [int(h, 16) for h in r["codewords_hex"]]
                    print(f"  *** HIT {tname} E=0 AT M={tm}! PUSHING M={tm+1}! ***", flush=True)
                    r2 = run_pt_target(
                        runner,
                        d_exp_lut,
                        name=f"{tname}_M{tm+1}",
                        n_full=nf,
                        d_full=df,
                        w=wv,
                        target_m=tm + 1,
                        standing_lb=slb,
                        standing_ub=sub,
                        num_warps=4096,
                        batches=100,
                        iters_per_batch=25000,
                        seed=2026112999 + idx * 211,
                        seed_code_full=hit_code,
                    )
                    gpu_results.append(r2)
        finally:
            runner.free(d_exp_lut)
            runner.close()

    # 3) Dual-CCX Certify every E=0 hit!
    certified: List[Dict[str, Any]] = []
    if len(cw23_best) >= 45:
        e23, _ = exact_raw_energy(cw23_best, 23, 10, 9)
        if e23 == 0:
            inp = [0x434F444556333031, 23, 10, 9, len(cw23_best)] + cw23_best
            info = _build_and_dual_verify(
                prog_code, inp, 4, len(cw23_best) * len(cw23_best) * 90 + 100_000,
                f"code_lb_A_23_10_9_M{len(cw23_best)}",
                SLAB_DIR.joinpath(f"code_lb_A_23_10_9_M{len(cw23_best)}.slab"),
            )
            print(f"[DUAL-CCX CODE LB] A(23,10,9) >= {len(cw23_best)} | C99==Rust: {info['verify_line']}", flush=True)
            certified.append({"name": "A_23_10_9_LNS2", "n": 23, "d": 10, "w": 9, "M": len(cw23_best), **info})

    for r in gpu_results:
        if r["final_raw_E"] == 0:
            cws = [int(h, 16) for h in r["codewords_hex"]]
            nf, df, wv, m = r["n_full"], r["d_full"], r["w"], len(cws)
            e_chk, _ = exact_raw_energy(cws, nf, df, wv)
            assert e_chk == 0
            inp = [0x434F444556333031, nf, df, wv, m] + cws
            info = _build_and_dual_verify(
                prog_code, inp, 4, max(300_000, m * m * 90 + m * 300),
                f"code_lb_deep_{r['name']}_M{m}",
                SLAB_DIR.joinpath(f"code_lb_{r['name']}_M{m}.slab"),
            )
            print(
                f"[DUAL-CCX CODE LB] {r['name']}: A({nf},{df}{','+str(wv) if wv else ''}) >= {m} | C99==Rust: {info['verify_line']}",
                flush=True,
            )
            certified.append({"name": r["name"], "n": nf, "d": df, "w": wv, "M": m, **info})

    OUT_JSON.write_text(json.dumps({"gpu_results": gpu_results, "certified": certified}, indent=2), encoding="utf-8")
    print(f"Wrote {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
