"""Pass-2 Pure-Silicon Anti-Cheat Weighted-Energy Schur S(5)=160 & S(6)>=538+ Hunter.

Eliminates the Pass-1 `{d, 2d, 3d, 4d}` trash-color attractor by scoring every triple
with `W = E_all + low_wt * E_low` (where `E_low` counts triples with `z = a+b <= low_cut`).
Drives `S(5) = 160` -> exact `E = 0` (matching Heule's exact theorem!), lifts via exact `3x`
tripling -> `E = 0` prefix at `N = 481` in 6 colors, then pushes `S(6)` at `N = 536, 537, 538`!
"""

from __future__ import annotations

import argparse
import json
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from run_schur6 import cadical_repair_schur, exact_schur_energy, lift_s5_to_s6_seed  # noqa: E402
from run_schur6_pt import build_schur_exp_lut  # noqa: E402

HSACO_PATH = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass2\hsaco\nt_schur6_wpt.hsaco")
OUT_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass2")
SLOT_BYTES = 640


def exact_schur_weighted(col: List[int], n: int, k: int, low_cut: int, low_wt: int) -> Tuple[int, int, int, List[Tuple[int, int, int]]]:
    e_all, trips = exact_schur_energy(col, n, k)
    e_low = sum(1 for (_, _, z) in trips if z <= low_cut)
    return (e_all + low_wt * e_low, e_all, e_low, trips)


def normalize_col(seed_col: List[int], n: int, k: int) -> List[int]:
    c1 = seed_col[1]
    c2 = seed_col[2] if seed_col[2] != c1 else ((c1 + 1) % k)
    rem_src = [c for c in range(k) if c not in (c1, c2)]
    rem_dst = [c for c in range(k) if c not in (0, 1)]
    cmap = {c1: 0, c2: 1}
    for s_c, d_c in zip(rem_src, rem_dst):
        cmap[s_c] = d_c
    out = [0] + [cmap[seed_col[x]] for x in range(1, n + 1)] + [0] * (SLOT_BYTES - n - 1)
    out[1] = 0
    out[2] = 1
    return out


def run_wpt_target(
    runner: GR.HipModuleRunner,
    d_exp_lut: Any,
    *,
    name: str,
    n: int,
    k: int,
    low_cut: int,
    low_wt: int,
    num_warps: int,
    batches: int,
    iters_per_batch: int,
    seed: int,
    seed_col: Optional[List[int]] = None,
    do_sat_repair: bool = True,
) -> Dict[str, Any]:
    t0_ns = time.perf_counter_ns()
    if seed_col is not None:
        seed_col = normalize_col(seed_col, n, k)

    init_cols = bytearray(num_warps * SLOT_BYTES)
    init_best_W = bytearray(num_warps * 4)
    init_best_E = bytearray(num_warps * 4)
    init_rngs = bytearray(num_warps * 8)

    for wid in range(num_warps):
        rv = GR.sg3_rng_u64(seed, 0, 707, wid)
        struct.pack_into("<Q", init_rngs, wid * 8, rv)
        struct.pack_into("<I", init_best_W, wid * 4, 99_999_999)
        struct.pack_into("<I", init_best_E, wid * 4, 999_999)
        off = wid * SLOT_BYTES
        rng = GR.SplitMix64(rv ^ 0xDEADBEEF12345678)
        if seed_col is not None and (wid & 3) != 3:
            for x in range(1, n + 1):
                init_cols[off + x] = seed_col[x]
            n_pert = (wid >> 2) & 15
            for _ in range(n_pert):
                px = 3 + int(rng.next_u64() % (n - 2))
                init_cols[off + px] = int(rng.next_u64() % k)
        else:
            init_cols[off + 1] = 0
            init_cols[off + 2] = 1
            for x in range(3, n + 1):
                init_cols[off + x] = int(rng.next_u64() % k)

    elite_buf = bytearray(SLOT_BYTES)
    elite_W = 99_999_999
    elite_E = 999_999
    if seed_col is not None:
        ew, ea, _, _ = exact_schur_weighted(seed_col, n, k, low_cut, low_wt)
        elite_W = ew
        elite_E = ea
        for x in range(1, n + 1):
            elite_buf[x] = seed_col[x]

    d_best_cols = runner.upload_bytes(bytes(init_cols))
    d_best_W = runner.upload_bytes(bytes(init_best_W))
    d_best_E = runner.upload_bytes(bytes(init_best_E))
    d_cur_cols = runner.upload_bytes(bytes(init_cols))
    d_rng_states = runner.upload_bytes(bytes(init_rngs))
    d_stalls = runner.zeros(num_warps * 4)
    d_elite = runner.upload_bytes(bytes(elite_buf))

    global_best_col: List[int] = list(elite_buf)
    global_best_W = elite_W
    global_best_E = elite_E
    total_gpu_ns = 0

    try:
        for b in range(batches):
            dec = runner.launch(
                "nt_schur_wpt_step",
                total_threads=num_warps * 32,
                args=[
                    d_best_cols,
                    d_best_W,
                    d_best_E,
                    d_cur_cols,
                    d_rng_states,
                    d_stalls,
                    d_elite,
                    d_exp_lut,
                    GR.u32(global_best_W),
                    GR.u32(n),
                    GR.u32(k),
                    GR.u32(low_cut),
                    GR.u32(low_wt),
                    GR.u32(iters_per_batch),
                    GR.u32(b),
                ],
                block_x=32,
            )
            total_gpu_ns += dec.elapsed_ns

            w_raw = runner.download_bytes(d_best_W, num_warps * 4)
            ws = struct.unpack(f"<{num_warps}I", w_raw)
            top_wid = 0
            top_w = ws[0]
            for wid_i, wv in enumerate(ws):
                if wv < top_w:
                    top_w = wv
                    top_wid = wid_i

            if top_w < global_best_W:
                all_raw = runner.download_bytes(d_best_cols, num_warps * SLOT_BYTES)
                off = top_wid * SLOT_BYTES
                cand = list(all_raw[off : off + SLOT_BYTES])
                cpu_w, cpu_e, cpu_l, trips = exact_schur_weighted(cand, n, k, low_cut, low_wt)
                if cpu_w != top_w:
                    raise RuntimeError(f"EXACT_REPLAY_MISMATCH {name} b={b}: gpu_W={top_w} != cpu_W={cpu_w}")
                global_best_col = cand
                global_best_W = cpu_w
                global_best_E = cpu_e
                runner.free(d_elite)
                d_elite = runner.upload_bytes(bytes(global_best_col))
                print(
                    f"  [WPT {name}] batch {b+1}/{batches}: NEW_GPU_BEST W={cpu_w} (E_all={cpu_e}, E_low={cpu_l}, "
                    f"gpu_ms={total_gpu_ns // 1_000_000}) sample={trips[:4]}",
                    flush=True,
                )
                if cpu_e == 0:
                    break
    finally:
        for ptr in (d_best_cols, d_best_W, d_best_E, d_cur_cols, d_rng_states, d_stalls, d_elite):
            runner.free(ptr)

    gpu_best_E = global_best_E
    sat_solved = False
    if do_sat_repair and 0 < global_best_E <= 18:
        print(f"  [WPT {name}] Launching CaDiCaL defect-window repair from E_all={global_best_E}...", flush=True)
        for fw in (120, 180, 250):
            rep_col, rep_e = cadical_repair_schur(
                global_best_col, n, k, free_target=fw, rounds=3, timeout_s=15, seed=seed + fw
            )
            if rep_e < global_best_E:
                global_best_col = rep_col
                global_best_E = rep_e
                sat_solved = (rep_e == 0)
                if global_best_E == 0:
                    break

    final_w, final_e, final_l, final_trips = exact_schur_weighted(global_best_col, n, k, low_cut, low_wt)
    pref = min((z - 1 for _, _, z in final_trips), default=n)
    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    print(
        f"[DONE WPT {name}] N={n} k={k} -> E_all={final_e} (E_low={final_l}, exact_E0_prefix={pref}, "
        f"gpu_E={gpu_best_E}, sat_zero={sat_solved}) | gpu_ms={total_gpu_ns // 1_000_000} | wall_ms={wall_ms}",
        flush=True,
    )
    return {
        "name": name,
        "n": n,
        "k": k,
        "low_cut": low_cut,
        "low_wt": low_wt,
        "gpu_best_E": gpu_best_E,
        "final_E": final_e,
        "final_E_low": final_l,
        "exact_E0_prefix": pref,
        "sat_solved": sat_solved,
        "triples": final_trips[:12],
        "total_gpu_ms": total_gpu_ns // 1_000_000,
        "wall_ms": wall_ms,
        "coloring": global_best_col[1 : n + 1],
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--warps", type=int, default=4096)
    ap.add_argument("--batches", type=int, default=50)
    ap.add_argument("--iters", type=int, default=25000)
    ap.add_argument("--seed", type=int, default=2026112566)
    ap.add_argument("--out", type=Path, default=OUT_DIR.joinpath("schur6_wpt_results.json"))
    args = ap.parse_args()

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    exp_lut = build_schur_exp_lut()
    results: List[Dict[str, Any]] = []

    with GR.GpuSlotLease(
        who="nt-schur6-wpt-s1",
        what="Pass-2 Anti-cheat weighted-energy Schur S(5)=160 & S(6)>=538+ GPU+SAT hunt",
        evidence=str(args.out),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        try:
            d_exp_lut = runner.upload_bytes(exp_lut)
            print(f"GPU: {runner.device_name} | warps={args.warps}", flush=True)

            # 1) Slam S(5) = 160 to EXACT E = 0 (with low_cut=128, low_wt=12)!
            r5 = run_wpt_target(
                runner, d_exp_lut, name="S5_160_EXACT", n=160, k=5, low_cut=128, low_wt=12,
                num_warps=args.warps, batches=40, iters_per_batch=25000, seed=args.seed + 1, do_sat_repair=True
            )
            results.append(r5)

            # Lift S(5) -> S(6) prefix N = 481 (E=0 if S(5)=160 hit E=0!)
            s5_col = [0] + r5["coloring"]
            s6_seed_537 = lift_s5_to_s6_seed(s5_col, 160, 537, args.seed + 10)
            e_481, _ = exact_schur_energy(s6_seed_537, 481, 6)
            print(f"3x lift from S(5)=160 (E={r5['final_E']}) -> N=481 verified E={e_481}", flush=True)

            # 2) Attack S(6) = 537 and S(6) = 538 with low_cut=260, low_wt=12 (zero trash-color cheats!)
            r537 = run_wpt_target(
                runner, d_exp_lut, name="S6_537_WPT", n=537, k=6, low_cut=260, low_wt=12,
                num_warps=args.warps, batches=args.batches, iters_per_batch=args.iters,
                seed=args.seed + 2, seed_col=s6_seed_537, do_sat_repair=True
            )
            results.append(r537)

            # Extend best 537 -> 538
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

            r538 = run_wpt_target(
                runner, d_exp_lut, name="S6_538_WPT", n=538, k=6, low_cut=260, low_wt=12,
                num_warps=args.warps, batches=args.batches, iters_per_batch=args.iters,
                seed=args.seed + 3, seed_col=seed_538, do_sat_repair=True
            )
            results.append(r538)

            runner.free(d_exp_lut)
        finally:
            runner.close()

    args.out.write_text(json.dumps({"schema": "nt_schur6_wpt_v1", "results": results}, indent=2), encoding="utf-8")
    print(f"Wrote {args.out}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
