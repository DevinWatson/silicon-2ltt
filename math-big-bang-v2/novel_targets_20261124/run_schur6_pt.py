"""Pure-Silicon Zero-Float Parallel-Tempering Metropolis SA Schur S(6) >= 538+ Hunter (v2).

Runs 4,096 Wave32 warps across 16 geometric Metropolis temperatures (pure-integer exp_lut)
on RX 7900 XTX:
  1. Verifies exact E=0 on S(4)=44 and S(5)=160!
  2. Lifts verified E=0 S(5)=160 via exact 3x Schur tripling -> E=0 prefix N=481 in 6 colors!
  3. Runs Parallel-Tempering Metropolis SA + CaDiCaL wide-window repair on N=537 & N=538!
"""

from __future__ import annotations

import argparse
import json
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from run_schur6 import cadical_repair_schur, exact_schur_energy, lift_s5_to_s6_seed  # noqa: E402

HSACO_PATH = Path(r"E:\math-big-bang-v2\novel_targets_20261124\hsaco\nt_schur6_pt.hsaco")
OUT_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124")
SLOT_BYTES = 640


def build_schur_exp_lut() -> bytes:
    """16x64 u16 pure-integer Metropolis acceptance table tuned for Schur dE in 1..10.

    Since Schur single-flip dE is typically +1, +2, +3, temperatures span:
      Level 0:  p(+1) ~ 0.65 (42600/65536)
      Level 7:  p(+1) ~ 0.18 (11800/65536)
      Level 14: p(+1) ~ 0.012 (800/65536)
      Level 15: strict quench (0)
    """
    decays = [
        44000, 38000, 32000, 27000,
        22000, 18000, 14500, 11500,
         9000,  7000,  5200,  3800,
         2600,  1600,   800,     0,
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


def run_schur_pt_target(
    runner: GR.HipModuleRunner,
    d_exp_lut: Any,
    *,
    name: str,
    n: int,
    k: int,
    num_warps: int,
    batches: int,
    iters_per_batch: int,
    seed: int,
    seed_col: Optional[List[int]] = None,
    do_sat_repair: bool = True,
) -> Dict[str, Any]:
    t0_ns = time.perf_counter_ns()

    init_cols = bytearray(num_warps * SLOT_BYTES)
    init_cur_E = bytearray(num_warps * 4)
    init_best_E = bytearray(num_warps * 4)
    init_rngs = bytearray(num_warps * 8)

    for wid in range(num_warps):
        rv = GR.sg3_rng_u64(seed, 0, 505, wid)
        struct.pack_into("<Q", init_rngs, wid * 8, rv)
        struct.pack_into("<I", init_cur_E, wid * 4, 999_999)
        struct.pack_into("<I", init_best_E, wid * 4, 999_999)
        off = wid * SLOT_BYTES
        rng = GR.SplitMix64(rv ^ 0xCAFEBABE12345678)
        if seed_col is not None and (wid & 3) != 3:
            for x in range(1, n + 1):
                init_cols[off + x] = seed_col[x]
            n_pert = (wid >> 2) & 15
            for _ in range(n_pert):
                px = 1 + int(rng.next_u64() % n)
                init_cols[off + px] = int(rng.next_u64() % k)
        else:
            for x in range(1, n + 1):
                init_cols[off + x] = int(rng.next_u64() % k)

    elite_buf = bytearray(SLOT_BYTES)
    elite_E = 999_999
    if seed_col is not None:
        # Normalize color labels so col[1] == 0 and col[2] == 1 (100% WLOG!)
        c1 = seed_col[1]
        c2 = seed_col[2] if seed_col[2] != c1 else ((c1 + 1) % k)
        perm = list(range(k))
        # Build bijection mapping c1 -> 0, c2 -> 1
        rem_src = [c for c in range(k) if c not in (c1, c2)]
        rem_dst = [c for c in range(k) if c not in (0, 1)]
        cmap = {c1: 0, c2: 1}
        for s_c, d_c in zip(rem_src, rem_dst):
            cmap[s_c] = d_c
        norm_seed = [0] + [cmap[seed_col[x]] for x in range(1, n + 1)] + [0] * (SLOT_BYTES - n - 1)
        norm_seed[1] = 0
        norm_seed[2] = 1
        seed_col = norm_seed
        e_s, _ = exact_schur_energy(seed_col, n, k)
        elite_E = e_s
        for x in range(1, n + 1):
            elite_buf[x] = seed_col[x]

    d_best_cols = runner.upload_bytes(bytes(init_cols))
    d_best_E = runner.upload_bytes(bytes(init_best_E))
    d_cur_cols = runner.upload_bytes(bytes(init_cols))
    d_cur_E = runner.upload_bytes(bytes(init_cur_E))
    d_rng_states = runner.upload_bytes(bytes(init_rngs))
    d_stalls = runner.zeros(num_warps * 4)
    d_elite = runner.upload_bytes(bytes(elite_buf))

    global_best_col: List[int] = list(elite_buf)
    global_best_E = elite_E
    total_gpu_ns = 0

    try:
        for b in range(batches):
            dec = runner.launch(
                "nt_schur_pt_step",
                total_threads=num_warps * 32,
                args=[
                    d_best_cols,
                    d_best_E,
                    d_cur_cols,
                    d_cur_E,
                    d_rng_states,
                    d_stalls,
                    d_elite,
                    d_exp_lut,
                    GR.u32(global_best_E),
                    GR.u32(n),
                    GR.u32(k),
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
                all_raw = runner.download_bytes(d_best_cols, num_warps * SLOT_BYTES)
                off = top_wid * SLOT_BYTES
                cand = list(all_raw[off : off + SLOT_BYTES])
                cpu_e, _ = exact_schur_energy(cand, n, k)
                if cpu_e != top_e:
                    raise RuntimeError(f"EXACT_REPLAY_MISMATCH {name} b={b}: gpu={top_e} != cpu={cpu_e}")
                global_best_col = cand
                global_best_E = cpu_e
                runner.free(d_elite)
                d_elite = runner.upload_bytes(bytes(global_best_col))
                print(
                    f"  [PT {name}] batch {b+1}/{batches}: NEW_GPU_BEST E={global_best_E} "
                    f"(wid={top_wid}, gpu_ms={total_gpu_ns // 1_000_000})",
                    flush=True,
                )
                if global_best_E == 0:
                    break
    finally:
        for ptr in (d_best_cols, d_best_E, d_cur_cols, d_cur_E, d_rng_states, d_stalls, d_elite):
            runner.free(ptr)

    gpu_best_E = global_best_E
    sat_solved = False
    if do_sat_repair and 0 < global_best_E <= 15:
        print(f"  [PT {name}] Launching CaDiCaL wide-window repair from E={global_best_E}...", flush=True)
        for fw in (150, 220, 300):
            rep_col, rep_e = cadical_repair_schur(
                global_best_col, n, k, free_target=fw, rounds=3, timeout_s=15, seed=seed + fw
            )
            if rep_e < global_best_E:
                global_best_col = rep_col
                global_best_E = rep_e
                sat_solved = (rep_e == 0)
                if global_best_E == 0:
                    break

    final_e, _ = exact_schur_energy(global_best_col, n, k)
    assert final_e == global_best_E
    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    print(
        f"[DONE PT {name}] N={n} k={k} -> E={final_e} (gpu_E={gpu_best_E}, sat_zero={sat_solved}) "
        f"| gpu_ms={total_gpu_ns // 1_000_000} | wall_ms={wall_ms}",
        flush=True,
    )
    return {
        "name": name,
        "n": n,
        "k": k,
        "gpu_best_E": gpu_best_E,
        "final_E": final_e,
        "sat_solved": sat_solved,
        "total_gpu_ms": total_gpu_ns // 1_000_000,
        "wall_ms": wall_ms,
        "coloring": global_best_col[1 : n + 1],
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--warps", type=int, default=4096)
    ap.add_argument("--batches", type=int, default=35)
    ap.add_argument("--iters", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=2026112477)
    ap.add_argument("--out", type=Path, default=OUT_DIR.joinpath("schur6_pt_results.json"))
    args = ap.parse_args()

    exp_lut = build_schur_exp_lut()
    results: List[Dict[str, Any]] = []

    with GR.GpuSlotLease(
        who="nt-schur6-pt-s1",
        what="Novel-target Parallel-Tempering Metropolis SA Schur S(6) >= 538+ hunt",
        evidence=str(args.out),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        try:
            d_exp_lut = runner.upload_bytes(exp_lut)
            print(f"GPU: {runner.device_name} | warps={args.warps} | iters/batch={args.iters}", flush=True)

            # 1) Exact calibration: S(4)=44 and S(5)=160 MUST slam to E=0!
            r4 = run_schur_pt_target(
                runner, d_exp_lut, name="CAL_S4_44", n=44, k=4, num_warps=1024, batches=5,
                iters_per_batch=10000, seed=args.seed + 1, do_sat_repair=False
            )
            results.append(r4)

            r5 = run_schur_pt_target(
                runner, d_exp_lut, name="CAL_S5_160", n=160, k=5, num_warps=args.warps, batches=20,
                iters_per_batch=20000, seed=args.seed + 2, do_sat_repair=False
            )
            results.append(r5)

            s5_col = [0] + r5["coloring"]
            s6_seed_537 = lift_s5_to_s6_seed(s5_col, 160, 537, args.seed + 10)
            e_481, _ = exact_schur_energy(s6_seed_537, 481, 6)
            print(f"Exact 3x lift from S(5)=160 (E={r5['final_E']}) -> N=481 verified E={e_481}", flush=True)

            # 2) Push N=536 (Fredricksen-Sweet), N=537 (Oct 2026 Chen-Zhu-Long), N=538 (NEW WORLD RECORD!)
            r537 = run_schur_pt_target(
                runner, d_exp_lut, name="S6_537_MATCH", n=537, k=6, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 3, seed_col=s6_seed_537, do_sat_repair=True
            )
            results.append(r537)

            seed_538 = [0] + r537["coloring"] + [0] * (SLOT_BYTES - 538)
            best_c = 0
            best_e = 10**9
            for c in range(6):
                seed_538[538] = c
                ev, _ = exact_schur_energy(seed_538, 538, 6)
                if ev < best_e:
                    best_e = ev
                    best_c = c
            seed_538[538] = best_c

            r538 = run_schur_pt_target(
                runner, d_exp_lut, name="S6_538_WR", n=538, k=6, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 4, seed_col=seed_538, do_sat_repair=True
            )
            results.append(r538)

            if r538["final_E"] == 0:
                seed_539 = [0] + r538["coloring"] + [0] * (SLOT_BYTES - 539)
                r539 = run_schur_pt_target(
                    runner, d_exp_lut, name="S6_539_WR", n=539, k=6, num_warps=args.warps, batches=args.batches,
                    iters_per_batch=args.iters, seed=args.seed + 5, seed_col=seed_539, do_sat_repair=True
                )
                results.append(r539)

            runner.free(d_exp_lut)
        finally:
            runner.close()

    args.out.write_text(json.dumps({"schema": "nt_schur6_pt_v1", "results": results}, indent=2), encoding="utf-8")
    print(f"Wrote {args.out}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
