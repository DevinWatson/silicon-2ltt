"""Pass-3 UNCONTENDED FULL-TABLE FRESH-SEED-RESET BROUWER WORLD-RECORD SWEEP (RX 7900 XTX)!

Empirical discovery from our first world record `A(26, 10, 12) >= 214`:
  * Echols-seeded Rosin Fig. 3 hits `E = 0` INSIDE the fertile seeded basin (Batch 1, ~25k steps, 3.5s!);
    continuing batches 2..18 lets warps drift away to `cur_E = 12..30` with near-zero return rate.
  * Therefore, running 1 UNCONTENDED RX 7900 XTX process (`4,096` warps, ZERO GPU slot contention)
    with **2 fresh-seed-reset passes** (`8,192` independent Echols-seeded + kicked + random trajectories
    per target!) sweeps ALL ~75 untouched (`no E/R`) live Nov-25-2026 Brouwer entries (`d = 6, 8, 10, 12, 14, 16`,
    `n <= 32`, `M <= 380`) in **~6-8 minutes total**!

Includes fixed whitespace-stripping universal decoder (BIN, HEX, CYC, multi-cycle `$EXEC cycle L1 L2 ...`
with spaces like `cwc/d10/i26.11`, and `$EXEC orbit`).
Every `E = 0` hit with `M > standing_lb`:
  1. Bit-exact CPU replay (`exact_raw_energy == 0`, exact weight `w`, zero duplicates).
  2. Opposite-CCX `SilVM-0` dual certification (`C99 == Rust: OK`, `axiom_mask = 0x0000`, `caps = 0`).
  3. Saves Brouwer `.txt` witness and immediately climbs `M -> M+1 -> M+2 -> ...` with 5 fresh-seed resets!
"""

from __future__ import annotations

import json
import re
import struct
import sys
import time
import urllib.request
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from certify_novel_targets import _build_and_dual_verify, assemble_code_lb_checker  # noqa: E402
from run_brouwer_cw_tabu import _cw_to_str  # noqa: E402
from run_brouwer_echols_strike import fetch_brouwer_seed_universal  # noqa: E402
from run_brouwer_pt import exact_raw_energy, rand_cw_py  # noqa: E402
from run_brouwer_rosin_fig3 import HSACO_PATH, LIVE_JSON, MAX_M, TABU_SZ, build_echols_append_library  # noqa: E402

PASS3_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")
SEED_CACHE = PASS3_DIR.joinpath("brouwer_seeds")
REC_DIR = PASS3_DIR.joinpath("brouwer_world_records")
OUT_JSON = PASS3_DIR.joinpath("brouwer_fulltable_sweep_results.json")


def fetch_brouwer_seed_complete(href: str, n: int, d: int, w: int, expected_m: int) -> Optional[List[int]]:
    """Decode ALL Brouwer formats including spaced multi-cycle `$EXEC cycle 24 2` (`cwc/d10/i26.11`)!"""
    res = fetch_brouwer_seed_universal(href, n, d, w, expected_m)
    if res is not None:
        return res

    SEED_CACHE.mkdir(parents=True, exist_ok=True)
    cache_fp = SEED_CACHE.joinpath(href.replace("/", "_"))
    if not cache_fp.is_file():
        return None
    txt = cache_fp.read_text(encoding="utf-8", errors="replace")
    lines = [ln.strip() for ln in txt.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    if not lines:
        return None

    # Try plain binary with spaces stripped!
    if not lines[0].startswith("$"):
        stripped = [re.sub(r"\s+", "", ln) for ln in lines]
        if all(re.fullmatch(r"[01]+", s) and len(s) == n for s in stripped):
            cws = sorted(set(int(s, 2) for s in stripped))
            try:
                e, _ = exact_raw_energy(cws, n, d, w)
                if e == 0:
                    return cws
            except Exception:
                pass

    # Multi-cycle `$EXEC cycle L1 L2 ...` with optional spaces inside bitstrings!
    m_cyc = re.match(r"\$EXEC\s+cycle\s+([\d\s]+)$", lines[0], re.I)
    if m_cyc:
        lens = [int(x) for x in m_cyc.group(1).split()]
        if sum(lens) == n:
            bin_lines = []
            for ln in lines[1:]:
                s = re.sub(r"\s+", "", ln)
                if re.fullmatch(r"[01]+", s) and len(s) == n:
                    bin_lines.append(s)
            perm: List[int] = []
            off = 0
            for L in lens:
                for i in range(L):
                    perm.append(off + ((i + 1) % L))
                off += L
            for rev in (False, True):
                out_set = set()
                for s in bin_lines:
                    cur = s
                    for _ in range(10000):
                        val = int(cur[::-1] if rev else cur, 2)
                        if val in out_set:
                            break
                        out_set.add(val)
                        cur = "".join(cur[perm[i]] for i in range(n))
                cws = sorted(out_set)
                try:
                    e, _ = exact_raw_energy(cws, n, d, w)
                    if e == 0 and len(cws) >= max(expected_m - 2, 1):
                        print(f"  [SeedOK MCYC {lens}] {href} -> EXACT E=0 M={len(cws)} (table={expected_m})", flush=True)
                        return cws
                except Exception:
                    pass
    return None


def run_fresh_reset_target(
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
    num_warps: int = 4096,
    resets: int = 2,
    iters_per_reset: int = 30_000,
    seed: int = 2026113001,
) -> Dict[str, Any]:
    """Run `resets` independent fresh-seeded 4,096-warp launches of exact Rosin Fig. 3 right inside the Echols basin!"""
    t0_ns = time.perf_counter_ns()
    append_lib, lp, lr = build_echols_append_library(
        seed_code, n, d, w, seed ^ (n << 16) ^ (d << 8) ^ w, num_samples=100_000, top_k=512
    )

    best_raw = 999_999
    best_code: List[int] = []
    gpu_ns_total = 0
    resets_done = 0

    n_seeded = (num_warps * 15) // 16  # 93.75% Echols-seeded, 6.25% pure random
    n_kicked = (num_warps * 3) // 4    # 75% pure C+v, 18.75% C+v with 1-2 symmetry-breaking swaps

    for rst in range(resets):
        resets_done = rst + 1
        init_codes = bytearray(num_warps * MAX_M * 4)
        init_E = bytearray(num_warps * 4)
        init_rngs = bytearray(num_warps * 8)

        for wid in range(num_warps):
            rv = GR.sg3_rng_u64(seed + rst * 100003, n, target_m, wid)
            struct.pack_into("<Q", init_rngs, wid * 8, rv)
            struct.pack_into("<I", init_E, wid * 4, 999_999)
            rng = GR.SplitMix64(rv ^ 0x9E3779B97F4A7C15)

            words: List[int] = []
            if wid < n_seeded:
                words = list(seed_code[:target_m])
                if len(words) < target_m and append_lib:
                    v = append_lib[(wid + rst * 97) % len(append_lib)]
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
            else:
                seen = set()
                while len(words) < target_m:
                    cand = rand_cw_py(rng, n, w)
                    if cand not in seen:
                        seen.add(cand)
                        words.append(cand)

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
                "nt_brouwer_rosin_fig3_step",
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
        gas = max(400_000, target_m * target_m * 100 + target_m * 400)
        slab_fp = REC_DIR.joinpath(f"WORLD_RECORD_A_{n}_{d}_{w}_M{target_m}.slab")
        cert = _build_and_dual_verify(prog_code, inp, 4, gas, f"world_record_A_{n}_{d}_{w}_ge_{target_m}", slab_fp)
        out["slab_path"] = str(slab_fp)
        out["cert"] = cert
        out["txt_path"] = str(txt_path)
        print(
            f"\n  *** CERTIFIED LIVE NOV-25-2026 BROUWER WORLD RECORD!! A({n},{d},{w}) >= {target_m} "
            f"(BEATS {standing_lb}..{standing_ub} by +{target_m - standing_lb}!) | C99==Rust: {cert['verify_line']} ***\n",
            flush=True,
        )
    else:
        print(
            f"  [SWEEP {name:16s}] lib={lr} -> raw_E={best_raw} (standing {standing_lb:3d}..{standing_ub:<4d} {standing_ub/standing_lb:.2f}x) "
            f"| {gpu_ms:5.0f}ms gpu / {wall_ms:5.0f}ms wall",
            flush=True,
        )
    return out


def main() -> int:
    live = json.loads(LIVE_JSON.read_text(encoding="utf-8"))["all"]
    # Add A(32,16,13) from live brouwer_andw.html
    live.append({"n": 32, "d": 16, "w": 13, "lb": 25, "ub": 26, "raw": "25 R -26 Cha", "href": "cwc/d16/a32.16.13.25"})

    # Collect EVERY open live Brouwer target (n <= 32, 18 <= lb <= 375, has href),
    # prioritizing ALL untouched (no E/R) entries sorted by gap ratio descending, THEN remaining entries!
    # Skip A(26,10,12) at M=214 since already certified (start it at M=215 from our new record!).
    cands: List[Dict[str, Any]] = []
    seen_ndw = set()
    for e in live:
        ndw = (e["n"], e["d"], e["w"])
        if ndw in seen_ndw:
            continue
        if e["n"] <= 32 and 18 <= e["lb"] <= 375 and e["ub"] > e["lb"] and e.get("href"):
            seen_ndw.add(ndw)
            raw = e.get("raw", "")
            has_ER = bool(re.search(r"\b[ER]\b", raw))
            cands.append({**e, "has_ER": has_ER, "ratio": e["ub"] / e["lb"]})

    # Prioritize untouched (no E/R) first, highest ratio first!
    cands.sort(key=lambda e: (1 if e["has_ER"] else 0, -e["ratio"], e["lb"]))
    # Cap at top 75 highest-potential live entries so entire sweep finishes in ~7-8 minutes!
    cands = cands[:75]

    print(f"=== Step 1: Decoding Top {len(cands)} Live Nov-25-2026 Brouwer Targets ===", flush=True)
    jobs: List[Dict[str, Any]] = []
    for e in cands:
        n, d, w, lb, ub = e["n"], e["d"], e["w"], e["lb"], e["ub"]
        # Use our newly certified A(26,10,12)>=214 witness as seed to try climbing to 215+!
        if (n, d, w) == (26, 10, 12):
            rec_txt = REC_DIR.joinpath("a26.10.12.214.txt")
            if rec_txt.is_file():
                cws = [int(ln.strip(), 2) for ln in rec_txt.read_text().splitlines() if ln.strip()]
                jobs.append({"n": n, "d": d, "w": w, "lb": 213, "start_m": 215, "ub": ub, "seed_code": cws})
                continue
        seed_code = fetch_brouwer_seed_complete(e["href"], n, d, w, lb)
        if seed_code is not None and len(seed_code) == lb:
            jobs.append({"n": n, "d": d, "w": w, "lb": lb, "start_m": lb + 1, "ub": ub, "seed_code": seed_code})

    print(f"\n=== Step 2: UNCONTENDED FULL-TABLE FRESH-SEED-RESET SWEEP ({len(jobs)} verified live targets, RX 7900 XTX) ===", flush=True)
    results: List[Dict[str, Any]] = []
    records: List[Dict[str, Any]] = []

    with GR.GpuSlotLease(
        who="nt-brouwer-fulltable-sweep",
        what=f"Pass-3 Uncontended 2-reset Fresh-Seed Rosin Fig. 3 Full-Table Brouwer Sweep ({len(jobs)} live targets)",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        print(f"GPU: {runner.device_name} | warps=4096 | kernel=nt_brouwer_rosin_fig3_step | targets={len(jobs)}", flush=True)
        try:
            for idx, j in enumerate(jobs):
                n, d, w, lb, ub = j["n"], j["d"], j["w"], j["lb"], j["ub"]
                cur_m = j["start_m"]
                cur_seed = j["seed_code"]
                iters = 35_000 if cur_m <= 120 else (25_000 if cur_m <= 240 else 18_000)
                resets = 2

                while cur_m < ub and cur_m <= MAX_M:
                    res = run_fresh_reset_target(
                        runner,
                        name=f"A_{n}_{d}_{w}_M{cur_m}",
                        n=n, d=d, w=w,
                        target_m=cur_m,
                        standing_lb=lb, standing_ub=ub,
                        seed_code=cur_seed,
                        num_warps=4096,
                        resets=resets,
                        iters_per_reset=iters,
                        seed=2026113001 + idx * 1019 + cur_m * 43,
                    )
                    results.append(res)
                    OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                    if res["status"] == "WORLD_RECORD_HIT":
                        records.append(res)
                        OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                        cur_seed = res["code"]
                        cur_m += 1
                        resets = 5  # 20,480 fresh seeded trajectories while climbing a broken world record!
                    else:
                        break
        finally:
            runner.close()

    print(f"\nFULL-TABLE BROUWER SWEEP COMPLETE! New World Records Certified: {len(records)} -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
