"""Pass-4 KISSING-NUMBER & 2K (M = 1353..2040) LIVE BROUWER WORLD-RECORD STRIKE on RX 7900 XTX!

Targets:
  * A(32, 8, 8) >= 1714  (standing 1713 Lin — DIRECTLY IMPROVES 32D KISSING NUMBER tau_32 by +128 per codeword!!)
  * A(31, 8, 8) >= 1354  (standing 1353 Hu  — kissing-number table row!)
  * ALL 7 live open Brouwer entries with 1525 <= M <= 2040 (up to 8.78x gap!):
      A(32,10,13) 1984..16755 (8.45x), A(31,10,15) 1922..15031 (7.82x), A(31,10,14) 1539..13519 (8.78x),
      A(27,8,10) 1741..4986 (2.86x), A(24,6,8) 1915..4554 (2.38x), A(22,6,9) 1827..3736 (2.04x), A(25,8,11) 1722..3422 (1.99x).

Uses our ISA-audited (`ISA_AUDIT_VIOLATIONS = 0`, 16 KiB LDS) `nt_brouwer_rosin_2k_step` kernel (`MAX_M = 2048`).
Every `E = 0` hit is exact CPU replayed, dual-CCX certified in `SilVM-0` (`C99 == Rust: OK`), saved to `.txt`,
and climbed `M -> M+1 -> M+2 -> ...`!
"""

from __future__ import annotations

import json
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.joinpath("pass3")))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from certify_novel_targets import _build_and_dual_verify, assemble_code_lb_checker  # noqa: E402
from run_brouwer_cw_tabu import _cw_to_str  # noqa: E402
from run_brouwer_fulltable_fast_sweep import fetch_brouwer_seed_complete  # noqa: E402
from run_brouwer_pt import exact_raw_energy, rand_cw_py  # noqa: E402
from run_brouwer_rosin_fig3 import build_echols_append_library  # noqa: E402

PASS4_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass4")
HSACO_PATH = PASS4_DIR.joinpath("hsaco", "nt_brouwer_rosin_2k.hsaco")
REC_DIR = PASS4_DIR.joinpath("brouwer_world_records")
OUT_JSON = PASS4_DIR.joinpath("brouwer_kissing_2k_results.json")

MAX_M = 2048
TABU_SZ = 512


def run_2k_target(
    runner: GR.HipModuleRunner,
    *,
    name: str,
    n: int,
    d: int,
    w: int,
    target_m: int,
    standing_lb: int,
    standing_ub: int,
    seed_code: List[int],
    num_warps: int = 1024,
    resets: int = 5,
    iters_per_reset: int = 12_000,
    seed: int = 2026116001,
) -> Dict[str, Any]:
    t0_ns = time.perf_counter_ns()
    append_lib, lp, lr = build_echols_append_library(
        seed_code, n, d, w, seed ^ (n << 16) ^ (d << 8) ^ w, num_samples=25_000, top_k=512
    )

    best_raw = 999_999
    best_code: List[int] = []
    gpu_ns_total = 0
    resets_done = 0
    n_kicked = (num_warps * 3) // 4

    for rst in range(resets):
        resets_done = rst + 1
        init_codes = bytearray(num_warps * MAX_M * 4)
        init_E = bytearray(num_warps * 4)
        init_rngs = bytearray(num_warps * 8)

        for wid in range(num_warps):
            rv = GR.sg3_rng_u64(seed + rst * 100043, n, target_m, wid)
            struct.pack_into("<Q", init_rngs, wid * 8, rv)
            struct.pack_into("<I", init_E, wid * 4, 999_999)
            rng = GR.SplitMix64(rv ^ 0x9E3779B97F4A7C15)

            words = list(seed_code[:target_m])
            if len(words) < target_m and append_lib:
                v = append_lib[(wid + rst * 137) % len(append_lib)]
                if v not in words:
                    words.append(v)
            while len(words) < target_m:
                cand = rand_cw_py(rng, n, w)
                if cand not in words:
                    words.append(cand)
            if wid >= n_kicked:
                for _ in range(1 + (wid & 1)):
                    idx_k = int(rng.next_u64() % len(words))
                    cw = words[idx_k]
                    ones = [b for b in range(n) if (cw >> b) & 1]
                    zeros = [b for b in range(n) if not ((cw >> b) & 1)]
                    b1 = ones[int(rng.next_u64() % len(ones))]
                    b0 = zeros[int(rng.next_u64() % len(zeros))]
                    ncw = cw ^ (1 << b1) ^ (1 << b0)
                    if ncw not in words:
                        words[idx_k] = ncw

            base = wid * MAX_M * 4
            for i, cw in enumerate(words):
                struct.pack_into("<I", init_codes, base + i * 4, cw)

        d_best_codes = runner.upload_bytes(bytes(init_codes))
        d_best_E = runner.upload_bytes(bytes(init_E))
        d_cur_codes = runner.upload_bytes(bytes(init_codes))
        d_cur_E = runner.upload_bytes(bytes(init_E))
        d_rng_states = runner.upload_bytes(bytes(init_rngs))
        d_tabu_mem = runner.zeros(num_warps * TABU_SZ * 4)

        try:
            dec = runner.launch(
                "nt_brouwer_rosin_2k_step",
                total_threads=num_warps * 32,
                args=[
                    d_best_codes, d_best_E, d_cur_codes, d_cur_E, d_rng_states, d_tabu_mem,
                    GR.u32(target_m), GR.u32(n), GR.u32(d), GR.u32(w),
                    GR.u32(iters_per_reset), GR.u32(0),
                ],
                block_x=32,
            )
            gpu_ns_total += dec.elapsed_ns

            bes = struct.unpack(f"<{num_warps}I", runner.download_bytes(d_best_E, num_warps * 4))
            min_e = min(bes)
            if min_e < best_raw:
                win_wid = bes.index(min_e)
                raw_cw = runner.download_bytes(d_best_codes, num_warps * MAX_M * 4)
                cand_cws = list(struct.unpack_from(f"<{target_m}I", raw_cw, win_wid * MAX_M * 4))
                cpu_e, msg = exact_raw_energy(cand_cws, n, d, w)
                if cpu_e != min_e:
                    raise RuntimeError(f"EXACT REPLAY MISMATCH {name}: gpu={min_e} != cpu={cpu_e} ({msg})")
                best_raw = cpu_e
                best_code = cand_cws
                if best_raw == 0:
                    break
        finally:
            for p in (d_best_codes, d_best_E, d_cur_codes, d_cur_E, d_rng_states, d_tabu_mem):
                runner.free(p)

    gpu_ms = gpu_ns_total / 1e6
    wall_ms = (time.perf_counter_ns() - t0_ns) / 1e6
    out: Dict[str, Any] = {
        "name": name, "n": n, "d": d, "w": w, "target_m": target_m,
        "standing_lb": standing_lb, "standing_ub": standing_ub,
        "lib_min_raw": lr, "lib_min_pen": lp,
        "best_raw_E": best_raw, "resets_done": resets_done,
        "gpu_ms": round(gpu_ms, 1), "wall_ms": round(wall_ms, 1),
        "status": "WORLD_RECORD_HIT" if (best_raw == 0 and target_m > standing_lb) else f"NEAR_MISS_E{best_raw}",
        "code": best_code if best_raw == 0 else [],
    }

    if best_raw == 0 and target_m > standing_lb:
        REC_DIR.mkdir(parents=True, exist_ok=True)
        txt_path = REC_DIR.joinpath(f"a{n}.{d}.{w}.{target_m}.txt")
        txt_path.write_text("\n".join(_cw_to_str(cw, n) for cw in best_code) + "\n", encoding="ascii")
        prog_code = assemble_code_lb_checker()
        inp = [0x434F444556333031, n, d, w, target_m] + best_code
        gas = max(2_000_000, target_m * target_m * 60 + target_m * 500)
        slab_fp = REC_DIR.joinpath(f"WORLD_RECORD_A_{n}_{d}_{w}_M{target_m}.slab")
        cert = _build_and_dual_verify(prog_code, inp, 4, gas, f"world_record_A_{n}_{d}_{w}_ge_{target_m}", slab_fp)
        out["slab_path"] = str(slab_fp)
        out["cert"] = cert
        out["txt_path"] = str(txt_path)
        print(
            f"\n  *** CERTIFIED LIVE NOV-25-2026 2K WORLD RECORD!! A({n},{d},{w}) >= {target_m} "
            f"(BEATS {standing_lb}..{standing_ub} by +{target_m - standing_lb}!) | C99==Rust: {cert['verify_line']} ***\n",
            flush=True,
        )
    else:
        print(
            f"  [2K {name:17s}] lib={lr:2d} -> raw_E={best_raw:2d} (standing {standing_lb:4d}..{standing_ub:<5d}) "
            f"| {gpu_ms:5.0f}ms gpu / {wall_ms:5.0f}ms wall",
            flush=True,
        )
    return out


def main() -> int:
    targets = [
        # KISSING NUMBER TARGETS FIRST!
        (32, 8,  8,  1713, 99999, "cwc/d8/a32.8.8.1713H"),   # Direct tau_32 kissing number!
        (31, 8,  8,  1353, 99999, "cwc/d8/a31.8.8.1353H"),   # Kissing-number table row!
        # ALL 7 giant-gap M=1525..2040 live Brouwer targets!
        (31, 10, 15, 1922, 15031, "cwc/d10/a31.10.15.1922H"),
        (32, 10, 13, 1984, 16755, "cwc/d10/i32.13"),
        (27, 8,  10, 1741,  4986, "cwc/d8/a27.8.10.1741H"),
        (22, 6,  9,  1827,  3736, "cwc/d6/a22.6.9.1827H"),
        (31, 10, 14, 1539, 13519, "cwc/d10/a31.10.14.1539H"),
        (24, 6,  8,  1915,  4554, "cwc/d6/a24.6.8.1915H"),
        (25, 8,  11, 1722,  3422, "cwc/d8/a25.8.11.1722H"),
    ]

    print(f"=== Step 1: Decoding {len(targets)} Kissing-Number & 2K Live Brouwer Seeds ===", flush=True)
    jobs = []
    for n, d, w, lb, ub, href in targets:
        sc = fetch_brouwer_seed_complete(href, n, d, w, lb)
        if sc and len(sc) == lb:
            jobs.append({"n": n, "d": d, "w": w, "lb": lb, "ub": ub, "seed_code": sc})

    results: List[Dict[str, Any]] = []
    records: List[Dict[str, Any]] = []

    print(f"\n=== Step 2: Unleashing 2K KISSING-NUMBER STRIKE on RX 7900 XTX ({len(jobs)} targets) ===", flush=True)
    with GR.GpuSlotLease(
        who="nt-brouwer-kissing-2k",
        what=f"Pass-4 Kissing-Number A(32,8,8), A(31,8,8) & 2K Live Brouwer Strike ({len(jobs)} targets)",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        print(f"GPU: {runner.device_name} | kernel=nt_brouwer_rosin_2k_step | MAX_M={MAX_M}", flush=True)
        try:
            for idx, j in enumerate(jobs):
                n, d, w, lb, ub = j["n"], j["d"], j["w"], j["lb"], j["ub"]
                cur_m = lb + 1
                cur_seed = j["seed_code"]
                resets = 6 if (d == 8 and w == 8) else 4
                iters = 12_000 if cur_m <= 1600 else 8_000
                while cur_m < ub and cur_m <= MAX_M:
                    res = run_2k_target(
                        runner,
                        name=f"A_{n}_{d}_{w}_M{cur_m}",
                        n=n, d=d, w=w,
                        target_m=cur_m, standing_lb=lb, standing_ub=ub,
                        seed_code=cur_seed,
                        num_warps=1024, resets=resets, iters_per_reset=iters,
                        seed=2026116001 + idx * 1039 + cur_m * 71,
                    )
                    results.append(res)
                    OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                    if res["status"] == "WORLD_RECORD_HIT":
                        records.append(res)
                        OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                        cur_seed = res["code"]
                        cur_m += 1
                    else:
                        break
        finally:
            runner.close()

    print(f"\n2K KISSING-NUMBER STRIKE COMPLETE! World Records Certified: {len(records)} -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
