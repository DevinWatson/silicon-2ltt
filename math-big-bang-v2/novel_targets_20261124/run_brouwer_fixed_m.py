"""Pure-Silicon Zero-Float Fixed-M Hamming-Repulsion Brouwer World-Record Hunter.

Uses A(n, 2t) == A(n-1, 2t-1) so all (n-1) exact 1-bit neighbors of a conflicted codeword
evaluate in parallel across lanes 0..n-2 of a Wave32 warp! Also runs constant-weight A(n, d, w).
"""

from __future__ import annotations

import argparse
import json
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402

HSACO_PATH = Path(r"E:\math-big-bang-v2\novel_targets_20261124\hsaco\nt_brouwer_fixed_m.hsaco")
OUT_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124")
PREV_RESULTS = OUT_DIR.joinpath("brouwer_results.json")

MAX_M = 160


def exact_raw_energy(code: Sequence[int], n: int, d: int, w: int) -> Tuple[int, str]:
    """Pure-integer exact conflicting pair count."""
    mask_n = (1 << n) - 1
    seen = set()
    dups = 0
    for cw in code:
        if cw < 0 or (cw & ~mask_n) != 0:
            raise ValueError(f"Codeword {cw:#x} out of {n}-bit range")
        if w > 0 and cw.bit_count() != w:
            raise ValueError(f"Codeword {cw:#x} weight {cw.bit_count()} != {w}")
        if cw in seen:
            dups += 1
        seen.add(cw)
    m = len(code)
    raw = 0
    for i in range(m):
        ci = code[i]
        for j in range(i + 1, m):
            if (ci ^ code[j]).bit_count() < d:
                raw += 1
    return (raw, f"raw_E={raw},dups={dups},M={m},n={n},d={d},w={w}")


def extend_parity(code_punct: Sequence[int], n_full: int) -> List[int]:
    """Lift an (n_full-1, d-1) code to an exact even-weight (n_full, d) code via parity bit."""
    bit_pos = n_full - 1
    return [cw | ((cw.bit_count() & 1) << bit_pos) for cw in code_punct]


def rand_cw_py(rng: GR.SplitMix64, n: int, w: int) -> int:
    avail = list(range(n))
    x = 0
    for _ in range(w):
        x |= 1 << avail.pop(int(rng.next_u64() % len(avail)))
    return x


def run_fixed_m_target(
    runner: GR.HipModuleRunner,
    *,
    name: str,
    n_full: int,
    d_full: int,
    w: int,
    target_m: int,
    standing_lb: int,
    standing_ub: int,
    num_warps: int,
    batches: int,
    iters_per_batch: int,
    seed: int,
    seed_code_full: Optional[List[int]] = None,
) -> Dict[str, Any]:
    """Search for an exact E=0 code of size target_m."""
    t0_ns = time.perf_counter_ns()
    # For general binary even-d codes, optimize in (n_full - 1, d_full - 1) and lift via parity!
    use_parity_lift = (w == 0) and ((d_full & 1) == 0)
    n_opt = (n_full - 1) if use_parity_lift else n_full
    d_opt = (d_full - 1) if use_parity_lift else d_full
    mask_opt = (1 << n_opt) - 1

    seed_opt: Optional[List[int]] = None
    if seed_code_full:
        if use_parity_lift:
            # Puncture top bit (assuming even-weight or valid distance >= d_full -> >= d_full - 1)
            seed_opt = [cw & mask_opt for cw in seed_code_full]
            # Ensure 0 is at index 0 via XOR translation
            c0 = seed_opt[0]
            seed_opt = [cw ^ c0 for cw in seed_opt]
        else:
            seed_opt = list(seed_code_full)

    init_codes = bytearray(num_warps * MAX_M * 4)
    init_E = bytearray(num_warps * 4)
    init_rngs = bytearray(num_warps * 8)

    for wid in range(num_warps):
        rv = GR.sg3_rng_u64(seed, 0, 303, wid)
        struct.pack_into("<Q", init_rngs, wid * 8, rv)
        struct.pack_into("<I", init_E, wid * 4, 999_999)
        rng = GR.SplitMix64(rv ^ 0x55AA55AA55AA55AA)
        words: List[int] = []
        if seed_opt is not None and (wid & 1) == 0:
            words = list(seed_opt[:target_m])
            # Pad to target_m with random words
            while len(words) < target_m:
                if w > 0:
                    cand = rand_cw_py(rng, n_opt, w)
                else:
                    cand = int(rng.next_u64() & mask_opt)
                if cand not in words:
                    words.append(cand)
            # Slight diversity perturbation on some seeded warps
            n_pert = (wid >> 1) & 7
            for _ in range(n_pert):
                start_i = 1 if w == 0 else 0
                ki = start_i + int(rng.next_u64() % (target_m - start_i))
                if w == 0:
                    words[ki] ^= 1 << int(rng.next_u64() % n_opt)
                else:
                    ones = [b for b in range(n_opt) if (words[ki] >> b) & 1]
                    zeros = [b for b in range(n_opt) if not ((words[ki] >> b) & 1)]
                    words[ki] ^= (1 << ones[int(rng.next_u64() % len(ones))]) | (
                        1 << zeros[int(rng.next_u64() % len(zeros))]
                    )
        else:
            if w == 0:
                words.append(0)
            while len(words) < target_m:
                cand = rand_cw_py(rng, n_opt, w) if w > 0 else int(rng.next_u64() & mask_opt)
                if cand not in words:
                    words.append(cand)
        off = wid * MAX_M * 4
        for j, cw in enumerate(words):
            struct.pack_into("<I", init_codes, off + j * 4, cw)

    d_best_codes = runner.upload_bytes(bytes(init_codes))
    d_best_E = runner.upload_bytes(bytes(init_E))
    d_cur_codes = runner.upload_bytes(bytes(init_codes))
    d_cur_E = runner.upload_bytes(bytes(init_E))
    d_rng_states = runner.upload_bytes(bytes(init_rngs))
    d_stalls = runner.zeros(num_warps * 4)
    d_elite = runner.zeros(MAX_M * 4)

    global_best_E = 999_999
    global_best_opt: List[int] = []
    total_gpu_ns = 0

    try:
        for b in range(batches):
            dec = runner.launch(
                "nt_brouwer_fixed_m_step",
                total_threads=num_warps * 32,
                args=[
                    d_best_codes,
                    d_best_E,
                    d_cur_codes,
                    d_cur_E,
                    d_rng_states,
                    d_stalls,
                    d_elite,
                    GR.u32(global_best_E),
                    GR.u32(target_m),
                    GR.u32(n_opt),
                    GR.u32(d_opt),
                    GR.u32(w),
                    GR.u32(iters_per_batch),
                    GR.u32(b),
                ],
                block_x=32,
            )
            total_gpu_ns += dec.elapsed_ns

            e_raw = runner.download_bytes(d_best_E, num_warps * 4)
            es = struct.unpack(f"<{num_warps}I", e_raw)
            top_wid = 0
            top_e = es[0]
            for wid_i, ev in enumerate(es):
                if ev < top_e:
                    top_e = ev
                    top_wid = wid_i

            if top_e < global_best_E:
                all_raw = runner.download_bytes(d_best_codes, num_warps * MAX_M * 4)
                off = top_wid * MAX_M * 4
                cand_opt = list(struct.unpack_from(f"<{target_m}I", all_raw, off))
                cpu_e, msg = exact_raw_energy(cand_opt, n_opt, d_opt, w)
                if cpu_e != top_e:
                    raise RuntimeError(
                        f"EXACT_REPLAY_MISMATCH on {name} M={target_m}: gpu_E={top_e} != cpu_E={cpu_e} ({msg})"
                    )
                global_best_E = cpu_e
                global_best_opt = cand_opt
                eb = bytearray(MAX_M * 4)
                for j, cw in enumerate(cand_opt):
                    struct.pack_into("<I", eb, j * 4, cw)
                runner.free(d_elite)
                d_elite = runner.upload_bytes(bytes(eb))
                print(
                    f"  [{name} M={target_m}] batch {b+1}/{batches}: NEW_GPU_BEST raw_E={global_best_E} "
                    f"(standing {standing_lb}..{standing_ub}, gpu_ms={total_gpu_ns // 1_000_000})",
                    flush=True,
                )
                if global_best_E == 0:
                    break
    finally:
        runner.free_all()

    final_full = extend_parity(global_best_opt, n_full) if use_parity_lift else list(global_best_opt)
    full_e, full_msg = exact_raw_energy(final_full, n_full, d_full, w)
    if full_e != global_best_E:
        raise RuntimeError(f"PARITY_LIFT_MISMATCH on {name}: opt_E={global_best_E} vs full_E={full_e}")
    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    verdict = (
        "NEW_WORLD_RECORD"
        if (full_e == 0 and target_m > standing_lb)
        else ("MATCHED_RECORD" if (full_e == 0 and target_m == standing_lb) else ("EXACT_E0" if full_e == 0 else f"NEAR_MISS_E{full_e}"))
    )
    print(
        f"[DONE {name} M={target_m}] raw_E={full_e} (standing={standing_lb}..{standing_ub}) -> {verdict} "
        f"| {full_msg} | gpu_ms={total_gpu_ns // 1_000_000} | wall_ms={wall_ms}",
        flush=True,
    )
    return {
        "name": name,
        "n_full": n_full,
        "d_full": d_full,
        "w": w,
        "target_m": target_m,
        "standing_lb": standing_lb,
        "standing_ub": standing_ub,
        "final_raw_E": full_e,
        "verdict": verdict,
        "total_gpu_ms": total_gpu_ns // 1_000_000,
        "wall_ms": wall_ms,
        "codewords_hex": [f"0x{cw:07x}" for cw in sorted(final_full)],
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--warps", type=int, default=2048)
    ap.add_argument("--batches", type=int, default=25)
    ap.add_argument("--iters", type=int, default=6000)
    ap.add_argument("--seed", type=int, default=2026112488)
    ap.add_argument("--out", type=Path, default=OUT_DIR.joinpath("brouwer_fixed_m_results.json"))
    args = ap.parse_args()

    # Load previous GPU+SAT champion seeds if available
    prev_seeds: Dict[str, List[int]] = {}
    if PREV_RESULTS.is_file():
        data = json.loads(PREV_RESULTS.read_text(encoding="utf-8"))
        for r in data.get("results", []):
            prev_seeds[r["name"]] = [int(h, 16) for h in r["codewords_hex"]]

    results: List[Dict[str, Any]] = []
    with GR.GpuSlotLease(
        who="nt-brouwer-fixedm-s0",
        what="Novel-target Fixed-M Hamming-repulsion Brouwer world-record hunt (A(26,12)>=66, A(21,10)>=43, A(25,12)>=53, A(23,10,9)>=46, A(24,10,9)>=57)",
        evidence=str(args.out),
    ):
        runner = GR.HipModuleRunner(
            hsaco_path=HSACO_PATH,
            sync_hard_stop_ns=60_000_000_000,
        )
        try:
            print(f"GPU: {runner.device_name} (HIP runtime {runner.runtime_ver})", flush=True)
            # 1) A(26, 12): standing 65..96 — seed from our M=64 champion, try M=65 then M=66!
            s26 = prev_seeds.get("A_26_12")
            r26_65 = run_fixed_m_target(
                runner, name="A_26_12", n_full=26, d_full=12, w=0, target_m=65,
                standing_lb=65, standing_ub=96, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 1, seed_code_full=s26,
            )
            results.append(r26_65)
            seed66 = [int(h, 16) for h in r26_65["codewords_hex"]] if r26_65["final_raw_E"] == 0 else s26
            r26_66 = run_fixed_m_target(
                runner, name="A_26_12", n_full=26, d_full=12, w=0, target_m=66,
                standing_lb=65, standing_ub=96, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 2, seed_code_full=seed66,
            )
            results.append(r26_66)

            # 2) A(21, 10): standing 42..47 — seed from our M=40 champion, try M=42 then M=43!
            s21 = prev_seeds.get("A_21_10")
            r21_42 = run_fixed_m_target(
                runner, name="A_21_10", n_full=21, d_full=10, w=0, target_m=42,
                standing_lb=42, standing_ub=47, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 3, seed_code_full=s21,
            )
            results.append(r21_42)
            seed43 = [int(h, 16) for h in r21_42["codewords_hex"]] if r21_42["final_raw_E"] == 0 else s21
            r21_43 = run_fixed_m_target(
                runner, name="A_21_10", n_full=21, d_full=10, w=0, target_m=43,
                standing_lb=42, standing_ub=47, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 4, seed_code_full=seed43,
            )
            results.append(r21_43)

            # 3) A(25, 12): standing 52..55 — try M=53!
            r25_53 = run_fixed_m_target(
                runner, name="A_25_12", n_full=25, d_full=12, w=0, target_m=53,
                standing_lb=52, standing_ub=55, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 5, seed_code_full=prev_seeds.get("A_25_12"),
            )
            results.append(r25_53)

            # 4) Constant-weight A(23, 10, 9): standing 45..78 — try M=46!
            r23_46 = run_fixed_m_target(
                runner, name="A_23_10_9", n_full=23, d_full=10, w=9, target_m=46,
                standing_lb=45, standing_ub=78, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 6, seed_code_full=prev_seeds.get("A_23_10_9"),
            )
            results.append(r23_46)

            # 5) Constant-weight A(24, 10, 9): standing 56..116 — try M=57!
            r24_57 = run_fixed_m_target(
                runner, name="A_24_10_9", n_full=24, d_full=10, w=9, target_m=57,
                standing_lb=56, standing_ub=116, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 7, seed_code_full=prev_seeds.get("A_24_10_9"),
            )
            results.append(r24_57)

            # 6) A(22, 10): standing 64..84 — try M=65!
            r22_65 = run_fixed_m_target(
                runner, name="A_22_10", n_full=22, d_full=10, w=0, target_m=65,
                standing_lb=64, standing_ub=84, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 8, seed_code_full=prev_seeds.get("A_22_10"),
            )
            results.append(r22_65)
        finally:
            runner.close()

    args.out.write_text(json.dumps({"schema": "nt_brouwer_fixed_m_v1", "results": results}, indent=2), encoding="utf-8")
    print(f"Wrote {args.out}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
