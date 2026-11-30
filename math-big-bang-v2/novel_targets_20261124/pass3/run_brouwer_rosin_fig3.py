"""Pass-3 EXACT ROSIN (arXiv:2603.00174 Fig. 3) + ECHOLS (arXiv:2608.13906) RX 7900 XTX World-Record Engine!

Runs our ISA-audited (`ISA_AUDIT_VIOLATIONS = 0`, zero FP, zero `v_div`, zero scratch) Wave32 kernel
`nt_brouwer_rosin_fig3_step` on 4,096 parallel trajectories per live Nov-25-2026 Brouwer `A(n, d, w)` entry:
  * 75.0% warps: Echols Algorithm 1 minimal-deficit library (`C + v` from 80k-sample exact uint32 LUT scan)
  * 12.5% warps: Echols Algorithm 1 + 2-swap symmetry-breaking kick
  * 12.5% warps: Pure Rosin Fig. 3 random weight-w initialization (fresh non-cyclic basin)

Every `raw_E == 0` hit with `M > standing_lb`:
  1. Bit-exact CPU replay (`exact_raw_energy == 0`, exact weight `w`, zero duplicates).
  2. Opposite-CCX Dual-Verification in `SilVM-0` (`C99 == Rust: OK`, `axiom_mask = 0x0000`, `caps = 0`).
  3. Saves Brouwer-ready binary witness `.txt` AND immediately climbs `M -> M+1 -> M+2 -> ...`!
"""

from __future__ import annotations

import json
import struct
import sys
import time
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

PASS3_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")
HSACO_PATH = PASS3_DIR.joinpath("hsaco", "nt_brouwer_rosin_fig3.hsaco")
LIVE_JSON = PASS3_DIR.joinpath("brouwer_andw_live.json")
REC_DIR = PASS3_DIR.joinpath("brouwer_world_records")
OUT_JSON = PASS3_DIR.joinpath("brouwer_rosin_fig3_results.json")

MAX_M = 384
TABU_SZ = 512

# Precomputed 16-bit popcount lookup table (pure integer uint8)
_POP16 = np.array([bin(i).count("1") for i in range(65536)], dtype=np.uint8)


def _popcount_u32_arr(arr: np.ndarray) -> np.ndarray:
    lo = arr & np.uint32(0xFFFF)
    hi = arr >> np.uint32(16)
    return _POP16[lo].astype(np.uint16) + _POP16[hi].astype(np.uint16)


def build_echols_append_library(
    seed_code: List[int],
    n: int,
    d: int,
    w: int,
    rng_seed: int,
    *,
    num_samples: int = 80_000,
    top_k: int = 256,
) -> Tuple[List[int], int, int]:
    """Vectorized pure-integer Echols Algorithm 1 minimal-deficit append library!
    Returns (top_words, best_penalty, best_raw_conflicts).
    """
    existing = set(seed_code)
    np_rng = np.random.default_rng(rng_seed & 0xFFFFFFFFFFFFFFFF)
    # Generate random weight-w n-bit words fast via argpartition of random uint32 keys
    keys = np_rng.integers(0, 0xFFFFFFFF, size=(num_samples, n), dtype=np.uint32)
    idx = np.argpartition(keys, w, axis=1)[:, :w]
    bit_vals = (np.uint32(1) << idx.astype(np.uint32))
    cands = np.bitwise_or.reduce(bit_vals, axis=1)
    cands = np.unique(cands)
    if existing:
        mask_new = np.array([int(x) not in existing for x in cands], dtype=bool)
        cands = cands[mask_new]
    if len(cands) == 0:
        return [], 999999, 999999

    code_arr = np.array(seed_code, dtype=np.uint32)
    # Score in chunks of 4096 to keep L2/L3 cache hot!
    penalties = np.zeros(len(cands), dtype=np.int32)
    raws = np.zeros(len(cands), dtype=np.int32)
    chunk = 4096
    for s in range(0, len(cands), chunk):
        sub = cands[s : s + chunk]
        xr = sub[:, None] ^ code_arr[None, :]
        dist = _popcount_u32_arr(xr)
        conf = dist < d
        raws[s : s + chunk] = conf.sum(axis=1)
        deficits = np.where(conf, d - dist, 0)
        penalties[s : s + chunk] = deficits.sum(axis=1)

    order = np.lexsort((raws, penalties))
    best_pen = int(penalties[order[0]])
    best_raw = int(raws[order[0]])
    # Prefer all words achieving best_pen (or best_pen + 2 if fewer than top_k)
    chosen = [int(cands[i]) for i in order[:top_k]]
    return chosen, best_pen, best_raw


def run_rosin_fig3_target(
    runner: GR.HipModuleRunner,
    *,
    name: str,
    n: int,
    d: int,
    w: int,
    target_m: int,
    standing_lb: int,
    standing_ub: int,
    seed_code: Optional[List[int]],
    num_warps: int = 4096,
    batches: int = 20,
    iters_per_batch: int = 40_000,
    seed: int = 2026112599,
) -> Dict[str, Any]:
    """Run EXACT Rosin Fig. 3 + Echols Alg. 1/2 bit-swap tabu on RX 7900 XTX."""
    t0_ns = time.perf_counter_ns()
    init_codes = bytearray(num_warps * MAX_M * 4)
    init_E = bytearray(num_warps * 4)
    init_rngs = bytearray(num_warps * 8)

    append_lib: List[int] = []
    lib_pen = -1
    lib_raw = -1
    if seed_code and len(seed_code) < target_m:
        append_lib, lib_pen, lib_raw = build_echols_append_library(
            seed_code, n, d, w, seed ^ (n << 16) ^ (d << 8) ^ w, num_samples=80_000, top_k=256
        )
        print(
            f"  [EcholsLib {name}] scanned 80k words -> min_pen={lib_pen} (min_raw={lib_raw}) top={len(append_lib)}",
            flush=True,
        )

    n_seeded = (num_warps * 7) // 8 if seed_code else 0
    n_kicked_start = (num_warps * 3) // 4 if seed_code else 0

    for wid in range(num_warps):
        rv = GR.sg3_rng_u64(seed, 0, 1409, wid)
        struct.pack_into("<Q", init_rngs, wid * 8, rv)
        struct.pack_into("<I", init_E, wid * 4, 999_999)
        rng = GR.SplitMix64(rv ^ 0xA5A5A5A55A5A5A5A)

        words: List[int] = []
        if seed_code and wid < n_seeded:
            words = list(seed_code[:target_m])
            if len(words) < target_m and append_lib:
                v = append_lib[wid % len(append_lib)]
                if v not in words:
                    words.append(v)
            while len(words) < target_m:
                cand = rand_cw_py(rng, n, w)
                if cand not in words:
                    words.append(cand)
            if wid >= n_kicked_start:
                # Apply 2 random bit-swaps to break rigid cyclic symmetry!
                for _ in range(2):
                    idx_k = rng.next_u64() % len(words)
                    cw = words[idx_k]
                    ones = [b for b in range(n) if (cw >> b) & 1]
                    zeros = [b for b in range(n) if not ((cw >> b) & 1)]
                    b1 = ones[rng.next_u64() % len(ones)]
                    b0 = zeros[rng.next_u64() % len(zeros)]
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

    best_raw = 999_999
    best_code: List[int] = []
    gpu_ns_total = 0
    batches_done = 0

    try:
        for b in range(batches):
            batches_done = b + 1
            dec = runner.launch(
                "nt_brouwer_rosin_fig3_step",
                total_threads=num_warps * 32,
                args=[
                    d_best_codes,
                    d_best_E,
                    d_cur_codes,
                    d_cur_E,
                    d_rng_states,
                    d_tabu_mem,
                    GR.u32(target_m),
                    GR.u32(n),
                    GR.u32(d),
                    GR.u32(w),
                    GR.u32(iters_per_batch),
                    GR.u32(b),
                ],
                block_x=32,
            )
            gpu_ns_total += dec.elapsed_ns

            be_bytes = runner.download_bytes(d_best_E, num_warps * 4)
            bes = struct.unpack(f"<{num_warps}I", be_bytes)
            min_e = min(bes)
            if min_e < best_raw:
                win_wid = bes.index(min_e)
                raw_cw = runner.download_bytes(d_best_codes, num_warps * MAX_M * 4)
                cand_cws = list(struct.unpack_from(f"<{target_m}I", raw_cw, win_wid * MAX_M * 4))
                cpu_e, msg = exact_raw_energy(cand_cws, n, d, w)
                if cpu_e != min_e:
                    raise RuntimeError(
                        f"EXACT REPLAY MISMATCH on {name}: gpu_min_E={min_e} != cpu_E={cpu_e} (wid={win_wid}, {msg})"
                    )
                best_raw = cpu_e
                best_code = cand_cws
                src_tag = "seeded" if win_wid < n_kicked_start else ("kicked" if win_wid < n_seeded else "random")
                print(
                    f"  [FIG3 {name} M={target_m}] batch {b+1}/{batches}: NEW_GPU_BEST raw_E={best_raw} "
                    f"(wid={win_wid} {src_tag}, standing {standing_lb}..{standing_ub}, gpu_ms={gpu_ns_total // 1_000_000})",
                    flush=True,
                )
                if best_raw == 0:
                    break
    finally:
        for p in (d_best_codes, d_best_E, d_cur_codes, d_cur_E, d_rng_states, d_tabu_mem):
            runner.free(p)

    gpu_ms_total = gpu_ns_total / 1e6
    wall_ms = (time.perf_counter_ns() - t0_ns) / 1e6
    out: Dict[str, Any] = {
        "name": name,
        "n": n,
        "d": d,
        "w": w,
        "target_m": target_m,
        "standing_lb": standing_lb,
        "standing_ub": standing_ub,
        "best_raw_E": best_raw,
        "batches_done": batches_done,
        "iters_per_warp": batches_done * iters_per_batch,
        "total_fig3_steps": batches_done * iters_per_batch * num_warps,
        "gpu_ms": round(gpu_ms_total, 1),
        "wall_ms": round(wall_ms, 1),
        "status": "WORLD_RECORD_HIT" if (best_raw == 0 and target_m > standing_lb) else f"NEAR_MISS_E{best_raw}",
        "code": best_code if best_raw <= 3 else [],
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
            f"[DONE FIG3 {name} M={target_m}] raw_E={best_raw} (standing={standing_lb}..{standing_ub}) "
            f"-> {out['status']} | steps={out['total_fig3_steps']/1e9:.2f}B | gpu_ms={gpu_ms_total:.0f}",
            flush=True,
        )
    return out


def main() -> int:
    if not HSACO_PATH.is_file():
        raise FileNotFoundError(f"Missing {HSACO_PATH}")

    live = json.loads(LIVE_JSON.read_text(encoding="utf-8"))["all"]
    by_ndw = {(e["n"], e["d"], e["w"]): e for e in live}

    # Priority target list:
    #   Group A: ALL 4 raw_E=1 + 3 raw_E=2 live targets (proven 1-2 conflicts from breaking Brouwer!)
    #   Group B: Highest-ratio small-M (lb=36..95) open Brouwer entries where 4096 warps x 800k steps = 3.28B Rosin steps!
    target_ndws: List[Tuple[int, int, int]] = [
        # Group A: Hot raw_E=1..2 near-misses!
        (23, 10, 10),  # 54..116 (raw_E=1!)
        (24, 10, 9),   # 56..116 (raw_E=1!)
        (29, 12, 11),  # 87..197 (raw_E=1!)
        (29, 12, 14),  # 174..492 (raw_E=1!)
        (29, 12, 12),  # 120..298 (raw_E=2!)
        (30, 10, 9),   # 203..657 (raw_E=2!)
        (26, 10, 12),  # 213..691 (raw_E=2!)
        # Group B: Top small/medium-M highest-ratio live open Brouwer entries!
        (32, 14, 13),  # 70..183 (2.61x!)
        (31, 14, 15),  # 72..183 (2.54x!)
        (31, 14, 14),  # 66..167 (2.53x!)
        (24, 10, 10),  # 72..170 (2.36x!)
        (26, 10, 9),   # 91..213 (2.34x!)
        (24, 10, 11),  # 95..222 (2.34x!)
        (28, 12, 11),  # 65..147 (2.26x!)
        (31, 14, 13),  # 60..129 (2.15x!)
        (32, 14, 12),  # 55..118 (2.15x!)
        (25, 10, 9),   # 75..157 (2.09x!)
        (23, 10, 11),  # 65..135 (2.08x!)
        (28, 10, 8),   # 85..168 (1.98x!)
        (30, 14, 12),  # 36..62  (M=37!)
        (31, 14, 12),  # 45..77  (M=46!)
        (30, 14, 13),  # 46..78  (M=47!)
        (32, 14, 11),  # 40..68  (M=41!)
        (30, 12, 9),   # 44..74  (M=45!)
    ]

    print(f"=== Step 1: Decoding Live Nov-25-2026 Brouwer Champion Seeds ({len(target_ndws)} targets) ===", flush=True)
    jobs: List[Dict[str, Any]] = []
    for n, d, w in target_ndws:
        e = by_ndw.get((n, d, w))
        if not e or e["ub"] <= e["lb"]:
            continue
        href = e.get("href")
        seed_code = fetch_brouwer_seed_universal(href, n, d, w, e["lb"]) if href else None
        jobs.append({
            "n": n, "d": d, "w": w,
            "lb": e["lb"], "ub": e["ub"],
            "seed_code": seed_code,
        })

    results: List[Dict[str, Any]] = []
    records: List[Dict[str, Any]] = []

    print(f"\n=== Step 2: Unleashing EXACT ROSIN FIG. 3 + ECHOLS on RX 7900 XTX (Slot 0, {len(jobs)} targets) ===", flush=True)
    with GR.GpuSlotLease(
        who="nt-brouwer-rosin-fig3-s0",
        what=f"Pass-3 Exact Rosin Fig. 3 + Echols Alg. 1 RX 7900 XTX world-record strike ({len(jobs)} live targets)",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        print(f"GPU: {runner.device_name} | warps=4096 | kernel=nt_brouwer_rosin_fig3_step", flush=True)
        try:
            for idx, j in enumerate(jobs):
                n, d, w, lb, ub = j["n"], j["d"], j["w"], j["lb"], j["ub"]
                cur_m = lb + 1
                cur_seed = j["seed_code"]
                # Adjust iters_per_batch by M so each batch takes ~0.5..1.5s on RX 7900 XTX!
                iters = 50_000 if cur_m <= 80 else (35_000 if cur_m <= 140 else 25_000)
                batches = 18 if idx < 7 else 14

                while cur_m < ub and cur_m <= MAX_M:
                    res = run_rosin_fig3_target(
                        runner,
                        name=f"A_{n}_{d}_{w}_M{cur_m}",
                        n=n, d=d, w=w,
                        target_m=cur_m,
                        standing_lb=lb,
                        standing_ub=ub,
                        seed_code=cur_seed,
                        num_warps=4096,
                        batches=batches,
                        iters_per_batch=iters,
                        seed=2026112599 + idx * 1009 + cur_m * 17,
                    )
                    results.append(res)
                    # Incremental save so zero progress can ever be lost!
                    OUT_JSON.write_text(
                        json.dumps({"results": results, "records": records}, indent=2),
                        encoding="utf-8",
                    )
                    if res["status"] == "WORLD_RECORD_HIT":
                        records.append(res)
                        OUT_JSON.write_text(
                            json.dumps({"results": results, "records": records}, indent=2),
                            encoding="utf-8",
                        )
                        cur_seed = res["code"]
                        cur_m += 1
                    else:
                        break
        finally:
            runner.close()

    print(f"\nROSIN FIG. 3 STRIKE COMPLETE! World records certified: {len(records)} -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
