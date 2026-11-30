"""Pure-Silicon Zero-Float Parallel-Tempering Metropolis SA Brouwer Hunter (v3).

Runs 4,096 simultaneous Wave32 warps (131,072 threads) across 16 geometric Metropolis
temperatures (pure-integer exp_lut via fixed-point decay, ZERO floats!) on RX 7900 XTX.
Moves BOTH conflicted and non-conflicted codewords so the entire sphere packing relaxes
globally from raw_E = 2..6 down to raw_E = 0!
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

HSACO_PATH = Path(r"E:\math-big-bang-v2\novel_targets_20261124\hsaco\nt_brouwer_pt.hsaco")
OUT_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124")
PREV_FIXED = OUT_DIR.joinpath("brouwer_fixed_m_results.json")
PREV_GREEDY = OUT_DIR.joinpath("brouwer_results.json")

MAX_M = 160


def build_pure_int_exp_lut() -> bytes:
    """Build 16x64 u16 Metropolis acceptance table using pure-integer fixed-point decay (ZERO floats!).

    Level 0 = hot (decay 58000/65536 ~ exp(-0.122) per unit d_score)
    Level 14 = cold (decay 8000/65536 ~ exp(-2.10) per unit d_score)
    Level 15 = strict quench (0 for all d_score > 0).
    """
    decays = [
        46000, 41000, 36000, 31000,
        26500, 22500, 19000, 15500,
        12500,  9800,  7500,  5500,
         3800,  2400,  1200,     0,
    ]
    buf = bytearray(16 * 64 * 2)
    for t_idx, dec in enumerate(decays):
        cur = 65535
        for d in range(64):
            if d == 0:
                val = 65535
            else:
                cur = (cur * dec) >> 16
                val = cur
            struct.pack_into("<H", buf, (t_idx * 64 + d) * 2, val)
    return bytes(buf)


def exact_raw_energy(code: Sequence[int], n: int, d: int, w: int) -> Tuple[int, str]:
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
    bit_pos = n_full - 1
    return [cw | ((cw.bit_count() & 1) << bit_pos) for cw in code_punct]


def rand_cw_py(rng: GR.SplitMix64, n: int, w: int) -> int:
    avail = list(range(n))
    x = 0
    for _ in range(w):
        x |= 1 << avail.pop(int(rng.next_u64() % len(avail)))
    return x


def run_pt_target(
    runner: GR.HipModuleRunner,
    d_exp_lut: Any,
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
    t0_ns = time.perf_counter_ns()
    use_parity_lift = (w == 0) and ((d_full & 1) == 0)
    n_opt = (n_full - 1) if use_parity_lift else n_full
    d_opt = (d_full - 1) if use_parity_lift else d_full
    mask_opt = (1 << n_opt) - 1

    seed_opt: Optional[List[int]] = None
    if seed_code_full:
        if use_parity_lift:
            seed_opt = [cw & mask_opt for cw in seed_code_full]
            c0 = seed_opt[0]
            seed_opt = [cw ^ c0 for cw in seed_opt]
        else:
            seed_opt = list(seed_code_full)

    init_codes = bytearray(num_warps * MAX_M * 4)
    init_E = bytearray(num_warps * 4)
    init_rngs = bytearray(num_warps * 8)

    for wid in range(num_warps):
        rv = GR.sg3_rng_u64(seed, 0, 404, wid)
        struct.pack_into("<Q", init_rngs, wid * 8, rv)
        struct.pack_into("<I", init_E, wid * 4, 999_999)
        rng = GR.SplitMix64(rv ^ 0x33CC33CC33CC33CC)
        words: List[int] = []
        if seed_opt is not None and (wid & 3) != 3:
            words = list(seed_opt[:target_m])
            while len(words) < target_m:
                cand = rand_cw_py(rng, n_opt, w) if w > 0 else int(rng.next_u64() & mask_opt)
                if cand not in words:
                    words.append(cand)
            n_pert = (wid >> 2) & 15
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
                "nt_brouwer_pt_step",
                total_threads=num_warps * 32,
                args=[
                    d_best_codes,
                    d_best_E,
                    d_cur_codes,
                    d_cur_E,
                    d_rng_states,
                    d_stalls,
                    d_elite,
                    d_exp_lut,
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
                        f"EXACT_REPLAY_MISMATCH on {name} M={target_m}: gpu={top_e} != cpu={cpu_e} ({msg})"
                    )
                global_best_E = cpu_e
                global_best_opt = cand_opt
                eb = bytearray(MAX_M * 4)
                for j, cw in enumerate(cand_opt):
                    struct.pack_into("<I", eb, j * 4, cw)
                runner.free(d_elite)
                d_elite = runner.upload_bytes(bytes(eb))
                print(
                    f"  [PT {name} M={target_m}] batch {b+1}/{batches}: NEW_GPU_BEST raw_E={global_best_E} "
                    f"(standing {standing_lb}..{standing_ub}, gpu_ms={total_gpu_ns // 1_000_000})",
                    flush=True,
                )
                if global_best_E == 0:
                    break
    finally:
        for ptr in (d_best_codes, d_best_E, d_cur_codes, d_cur_E, d_rng_states, d_stalls, d_elite):
            runner.free(ptr)

    final_full = extend_parity(global_best_opt, n_full) if use_parity_lift else list(global_best_opt)
    full_e, full_msg = exact_raw_energy(final_full, n_full, d_full, w)
    if full_e != global_best_E:
        raise RuntimeError(f"PARITY_LIFT_MISMATCH {name}: {global_best_E} vs {full_e}")
    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    verdict = (
        "NEW_WORLD_RECORD"
        if (full_e == 0 and target_m > standing_lb)
        else ("MATCHED_RECORD" if (full_e == 0 and target_m == standing_lb) else f"NEAR_MISS_E{full_e}")
    )
    print(
        f"[DONE PT {name} M={target_m}] raw_E={full_e} (standing={standing_lb}..{standing_ub}) -> {verdict} "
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
    ap.add_argument("--warps", type=int, default=4096)
    ap.add_argument("--batches", type=int, default=40)
    ap.add_argument("--iters", type=int, default=40000)
    ap.add_argument("--seed", type=int, default=2026112499)
    ap.add_argument("--out", type=Path, default=OUT_DIR.joinpath("brouwer_pt_results.json"))
    args = ap.parse_args()

    # Load previous best seeds (prefer PT results if present, then fixed_m, then greedy)
    seeds_by_key: Dict[Tuple[str, int], List[int]] = {}
    if PREV_FIXED.is_file():
        for r in json.loads(PREV_FIXED.read_text(encoding="utf-8")).get("results", []):
            seeds_by_key[(r["name"], int(r["target_m"]))] = [int(h, 16) for h in r["codewords_hex"]]
    prev_pt = OUT_DIR.joinpath("brouwer_pt_results.json")
    if prev_pt.is_file():
        for r in json.loads(prev_pt.read_text(encoding="utf-8")).get("results", []):
            seeds_by_key[(r["name"], int(r["target_m"]))] = [int(h, 16) for h in r["codewords_hex"]]
    seeds_greedy: Dict[str, List[int]] = {}
    if PREV_GREEDY.is_file():
        for r in json.loads(PREV_GREEDY.read_text(encoding="utf-8")).get("results", []):
            seeds_greedy[r["name"]] = [int(h, 16) for h in r["codewords_hex"]]

    exp_lut_bytes = build_pure_int_exp_lut()
    results: List[Dict[str, Any]] = []

    with GR.GpuSlotLease(
        who="nt-brouwer-pt-s0",
        what="Novel-target Parallel-Tempering Metropolis SA Brouwer world-record hunt",
        evidence=str(args.out),
    ):
        runner = GR.HipModuleRunner(
            hsaco_path=HSACO_PATH,
            sync_hard_stop_ns=60_000_000_000,
        )
        try:
            d_exp_lut = runner.upload_bytes(exp_lut_bytes)
            print(f"GPU: {runner.device_name} | warps={args.warps} | iters/batch={args.iters}", flush=True)

            # 1) A(21, 10): standing 42..47 -> push 42 (match) then 43 (NEW WORLD RECORD!)
            r21_42 = run_pt_target(
                runner, d_exp_lut, name="A_21_10", n_full=21, d_full=10, w=0, target_m=42,
                standing_lb=42, standing_ub=47, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 1,
                seed_code_full=seeds_by_key.get(("A_21_10", 42), seeds_greedy.get("A_21_10")),
            )
            results.append(r21_42)
            s21_43 = [int(h, 16) for h in r21_42["codewords_hex"]] if r21_42["final_raw_E"] == 0 else seeds_by_key.get(("A_21_10", 43))
            r21_43 = run_pt_target(
                runner, d_exp_lut, name="A_21_10", n_full=21, d_full=10, w=0, target_m=43,
                standing_lb=42, standing_ub=47, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 2, seed_code_full=s21_43,
            )
            results.append(r21_43)

            # 2) A(26, 12): standing 65..96 -> push 65 (match) then 66 (NEW WORLD RECORD!)
            r26_65 = run_pt_target(
                runner, d_exp_lut, name="A_26_12", n_full=26, d_full=12, w=0, target_m=65,
                standing_lb=65, standing_ub=96, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 3,
                seed_code_full=seeds_by_key.get(("A_26_12", 65), seeds_greedy.get("A_26_12")),
            )
            results.append(r26_65)
            s26_66 = [int(h, 16) for h in r26_65["codewords_hex"]] if r26_65["final_raw_E"] == 0 else seeds_by_key.get(("A_26_12", 66))
            r26_66 = run_pt_target(
                runner, d_exp_lut, name="A_26_12", n_full=26, d_full=12, w=0, target_m=66,
                standing_lb=65, standing_ub=96, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 4, seed_code_full=s26_66,
            )
            results.append(r26_66)

            # 3) Constant-weight A(23, 10, 9): standing 45..78 -> push 46!
            r23_46 = run_pt_target(
                runner, d_exp_lut, name="A_23_10_9", n_full=23, d_full=10, w=9, target_m=46,
                standing_lb=45, standing_ub=78, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 5,
                seed_code_full=seeds_by_key.get(("A_23_10_9", 46)),
            )
            results.append(r23_46)

            # 4) Constant-weight A(24, 10, 9): standing 56..116 -> push 57!
            r24_57 = run_pt_target(
                runner, d_exp_lut, name="A_24_10_9", n_full=24, d_full=10, w=9, target_m=57,
                standing_lb=56, standing_ub=116, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 6,
                seed_code_full=seeds_by_key.get(("A_24_10_9", 57)),
            )
            results.append(r24_57)

            runner.free(d_exp_lut)
        finally:
            runner.close()

    args.out.write_text(json.dumps({"schema": "nt_brouwer_pt_v1", "results": results}, indent=2), encoding="utf-8")
    print(f"Wrote {args.out}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
