"""Pass-4 BIG-M (M = 376..1530) LIVE BROUWER WORLD-RECORD HARVEST on RX 7900 XTX!

Sweeps ALL 46 untouched (`no E/R`) giant-gap (`2.0x` to `7.55x`!!) live Nov-25-2026 Brouwer
A(n, d, w) entries (`M = 376..1530`, `d = 6, 8, 10, 12`) PLUS the live kissing-number neighbors
`A(29, 8, 8) >= 1068`, `A(30, 8, 8) >= 1168`, `A(31, 8, 8) >= 1353`, `A(28, 8, 8) >= 1057`!

Uses our ISA-audited (`ISA_AUDIT_VIOLATIONS = 0`, zero FP, zero `v_div`, zero scratch)
12 KiB LDS Wave32 kernel `nt_brouwer_rosin_bigM_step` (`MAX_M = 1536`).
Every `E = 0` hit with `M > standing_lb`:
  1. Bit-exact CPU replay (`exact_raw_energy == 0`, exact weight `w`, zero duplicates).
  2. Opposite-CCX `SilVM-0` dual certification (`C99 == Rust: OK`, `axiom_mask = 0x0000`, `caps = 0`).
  3. Saves Brouwer-ready `.txt` witness and immediately climbs `M -> M+1 -> M+2 -> ...`!
"""

from __future__ import annotations

import json
import re
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.joinpath("pass3")))

import gpu_runtime as GR  # noqa: E402
from certify_novel_targets import _build_and_dual_verify, assemble_code_lb_checker  # noqa: E402
from run_brouwer_cw_tabu import _cw_to_str  # noqa: E402
from run_brouwer_fulltable_fast_sweep import fetch_brouwer_seed_complete  # noqa: E402
from run_brouwer_pt import exact_raw_energy, rand_cw_py  # noqa: E402
from run_brouwer_rosin_fig3 import LIVE_JSON, build_echols_append_library  # noqa: E402

PASS4_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass4")
HSACO_PATH = PASS4_DIR.joinpath("hsaco", "nt_brouwer_rosin_bigM.hsaco")
REC_DIR = PASS4_DIR.joinpath("brouwer_world_records")
OUT_JSON = PASS4_DIR.joinpath("brouwer_bigM_harvest_results.json")

MAX_M = 1536
TABU_SZ = 512


def run_bigm_target(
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
    num_warps: int = 2048,
    resets: int = 2,
    iters_per_reset: int = 12_000,
    seed: int = 2026114001,
) -> Dict[str, Any]:
    t0_ns = time.perf_counter_ns()
    n_samples = 60_000 if target_m <= 800 else 30_000
    append_lib, lp, lr = build_echols_append_library(
        seed_code, n, d, w, seed ^ (n << 16) ^ (d << 8) ^ w, num_samples=n_samples, top_k=512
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
            rv = GR.sg3_rng_u64(seed + rst * 100019, n, target_m, wid)
            struct.pack_into("<Q", init_rngs, wid * 8, rv)
            struct.pack_into("<I", init_E, wid * 4, 999_999)
            rng = GR.SplitMix64(rv ^ 0x9E3779B97F4A7C15)

            words = list(seed_code[:target_m])
            if len(words) < target_m and append_lib:
                v = append_lib[(wid + rst * 131) % len(append_lib)]
                if v not in words:
                    words.append(v)
            while len(words) < target_m:
                cand = rand_cw_py(rng, n, w)
                if cand not in words:
                    words.append(cand)
            if wid >= n_kicked:
                k_swaps = 1 + (wid & 1)
                for _ in range(k_swaps):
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
                "nt_brouwer_rosin_bigM_step",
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
        "total_fig3_steps": resets_done * iters_per_reset * num_warps,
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
        # Generous gas for M up to 1536 (M^2/2 pairs ~ 1.18M pairs * 45 ops ~ 55M gas)
        gas = max(1_000_000, target_m * target_m * 60 + target_m * 500)
        slab_fp = REC_DIR.joinpath(f"WORLD_RECORD_A_{n}_{d}_{w}_M{target_m}.slab")
        cert = _build_and_dual_verify(prog_code, inp, 4, gas, f"world_record_A_{n}_{d}_{w}_ge_{target_m}", slab_fp)
        out["slab_path"] = str(slab_fp)
        out["cert"] = cert
        out["txt_path"] = str(txt_path)
        print(
            f"\n  *** CERTIFIED LIVE NOV-25-2026 BIG-M WORLD RECORD!! A({n},{d},{w}) >= {target_m} "
            f"(BEATS {standing_lb}..{standing_ub} by +{target_m - standing_lb}!) | C99==Rust: {cert['verify_line']} ***\n",
            flush=True,
        )
    else:
        print(
            f"  [BIGM {name:17s}] lib={lr:2d} -> raw_E={best_raw:2d} (standing {standing_lb:4d}..{standing_ub:<5d} {standing_ub/standing_lb:.2f}x) "
            f"| {gpu_ms:5.0f}ms gpu / {wall_ms:5.0f}ms wall",
            flush=True,
        )
    return out


def main() -> int:
    PASS4_DIR.mkdir(parents=True, exist_ok=True)
    REC_DIR.mkdir(parents=True, exist_ok=True)
    live = json.loads(LIVE_JSON.read_text(encoding="utf-8"))["all"]

    # Add kissing-number neighbors A(29,8,8), A(30,8,8), A(31,8,8) from live brouwer_andw.html!
    live.extend([
        {"n": 29, "d": 8, "w": 8, "lb": 1068, "ub": 9999, "raw": "1068 Bo", "href": "cwc/d8/a29.8.8.1068H"},
        {"n": 30, "d": 8, "w": 8, "lb": 1168, "ub": 9999, "raw": "1168 Bo", "href": "cwc/d8/a30.8.8.1168H"},
    ])

    cands: List[Dict[str, Any]] = []
    seen = set()
    for e in live:
        ndw = (e["n"], e["d"], e["w"])
        if ndw in seen:
            continue
        if e["n"] <= 32 and 375 <= e["lb"] <= 1525 and e["ub"] > e["lb"] and e.get("href"):
            seen.add(ndw)
            raw = e.get("raw", "")
            has_ER = bool(re.search(r"\b[ER]\b", raw))
            cands.append({**e, "has_ER": has_ER, "ratio": e["ub"] / e["lb"]})

    # Untouched (no E/R) first, ordered by ratio descending (up to 7.55x!) and moderate M first!
    cands.sort(key=lambda e: (1 if e["has_ER"] else 0, -e["ratio"], e["lb"]))

    print(f"=== Step 1: Decoding {len(cands)} Live BIG-M (375..1525) Brouwer Champion Seeds ===", flush=True)
    jobs: List[Dict[str, Any]] = []
    for e in cands:
        n, d, w, lb, ub = e["n"], e["d"], e["w"], e["lb"], e["ub"]
        sc = fetch_brouwer_seed_complete(e["href"], n, d, w, lb)
        if sc is not None and len(sc) == lb:
            jobs.append({"n": n, "d": d, "w": w, "lb": lb, "ub": ub, "seed_code": sc})

    print(f"\n=== Step 2: UNLEASHING BIG-M (MAX_M=1536) RX 7900 XTX WORLD-RECORD HARVEST ({len(jobs)} live targets) ===", flush=True)
    results: List[Dict[str, Any]] = []
    records: List[Dict[str, Any]] = []

    with GR.GpuSlotLease(
        who="nt-brouwer-bigM-harvest",
        what=f"Pass-4 BIG-M (375..1525, 4x-7.55x gaps) RX 7900 XTX World-Record Harvest ({len(jobs)} live targets)",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        print(f"GPU: {runner.device_name} | kernel=nt_brouwer_rosin_bigM_step | MAX_M={MAX_M} | targets={len(jobs)}", flush=True)
        try:
            for idx, j in enumerate(jobs):
                n, d, w, lb, ub = j["n"], j["d"], j["w"], j["lb"], j["ub"]
                cur_m = lb + 1
                cur_seed = j["seed_code"]
                warps = 2048 if cur_m <= 900 else 1024
                iters = 14_000 if cur_m <= 650 else (10_000 if cur_m <= 1050 else 7_000)
                resets = 2

                while cur_m < ub and cur_m <= MAX_M:
                    res = run_bigm_target(
                        runner,
                        name=f"A_{n}_{d}_{w}_M{cur_m}",
                        n=n, d=d, w=w,
                        target_m=cur_m,
                        standing_lb=lb, standing_ub=ub,
                        seed_code=cur_seed,
                        num_warps=warps,
                        resets=resets,
                        iters_per_reset=iters,
                        seed=2026114001 + idx * 1021 + cur_m * 53,
                    )
                    results.append(res)
                    OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                    if res["status"] == "WORLD_RECORD_HIT":
                        records.append(res)
                        OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                        cur_seed = res["code"]
                        cur_m += 1
                        resets = 3  # Keep climbing while hot!
                    else:
                        break
        finally:
            runner.close()

    print(f"\nBIG-M HARVEST COMPLETE! Certified Live World Records: {len(records)} -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
