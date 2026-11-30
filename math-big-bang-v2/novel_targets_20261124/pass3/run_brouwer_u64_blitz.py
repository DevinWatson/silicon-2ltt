"""Pass-3 64-BIT ROSIN FIG. 3 + MULTI-CYCLE BLITZ on RX 7900 XTX (Slot 1)!

Targets the 29 highest-yield live Nov-25-2026 Brouwer A(n,d,w) entries NOT covered by Slot 0:
  * ALL remaining `$BASE=16` hex huge-gap `d=10, 12` siblings of our newly broken `A(26,10,12) >= 214`!
  * ALL 15 UNTOUCHED (`no E tag`) `d=14` multi-cycle (`$EXEC cycle L1 L2 ...`) + `d=16` (`A(32,16,13)=25..26`) entries!
  * Runs our ISA-audited (`ISA_AUDIT_VIOLATIONS = 0`) 64-bit Wave32 kernel `nt_brouwer_rosin_fig3_u64_step`
    with 50% exact Rosin Fig. 3 reverse-pair tabu + 50% dual per-bit tabu warps!
  * Every `E = 0` hit with `M > standing_lb`: exact CPU replay -> Opposite-CCX `SilVM-0` certification
    (`C99 == Rust: OK`) -> Brouwer `.txt` witness -> automatic climb `M -> M+1 -> M+2 -> ...`!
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

PASS3_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")
HSACO_PATH = PASS3_DIR.joinpath("hsaco", "nt_brouwer_rosin_fig3_u64.hsaco")
LIVE_JSON = PASS3_DIR.joinpath("brouwer_andw_live.json")
SEED_CACHE = PASS3_DIR.joinpath("brouwer_seeds")
REC_DIR = PASS3_DIR.joinpath("brouwer_world_records")
OUT_JSON = PASS3_DIR.joinpath("brouwer_u64_blitz_results.json")

MAX_M = 256
TABU_SZ = 512

_POP16 = np.array([bin(i).count("1") for i in range(65536)], dtype=np.uint8)


def _popcount_u64_arr(arr: np.ndarray) -> np.ndarray:
    c = _POP16[arr & np.uint64(0xFFFF)].astype(np.uint16)
    c += _POP16[(arr >> np.uint64(16)) & np.uint64(0xFFFF)].astype(np.uint16)
    c += _POP16[(arr >> np.uint64(32)) & np.uint64(0xFFFF)].astype(np.uint16)
    c += _POP16[(arr >> np.uint64(48)) & np.uint64(0xFFFF)].astype(np.uint16)
    return c


def fetch_brouwer_seed_u64(href: str, n: int, d: int, w: int, expected_m: int) -> Optional[List[int]]:
    """Extended universal Brouwer decoder adding multi-cycle `$EXEC cycle L1 L2 ...` & `$EXEC group` support."""
    # First try existing universal decoder (BIN, HEX, single cycle, orbit)
    res = fetch_brouwer_seed_universal(href, n, d, w, expected_m)
    if res is not None:
        return res

    # Otherwise check cached file for multi-cycle `$EXEC cycle L1 L2 ...`
    safe_name = href.replace("/", "_")
    cache_fp = SEED_CACHE.joinpath(safe_name)
    if not cache_fp.is_file():
        return None
    txt = cache_fp.read_text(encoding="utf-8", errors="replace")
    lines = [ln.strip() for ln in txt.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    if not lines or not lines[0].startswith("$EXEC"):
        return None

    cmd = lines[0]
    m_cyc = re.match(r"\$EXEC\s+cycle\s+([\d\s]+)$", cmd, re.I)
    if m_cyc:
        lens = [int(x) for x in m_cyc.group(1).split()]
        if sum(lens) == n:
            bin_lines = [ln for ln in lines[1:] if re.fullmatch(r"[01]+", ln) and len(ln) == n]
            # Build block-cyclic permutation on string positions 0..n-1
            perm: List[int] = []
            off = 0
            for L in lens:
                for i in range(L):
                    perm.append(off + ((i + 1) % L))
                off += L

            def _orbit_expand(rev_bits: bool) -> Optional[List[int]]:
                out_set = set()
                for s in bin_lines:
                    cur = s
                    for _ in range(10000):
                        val = int(cur[::-1] if rev_bits else cur, 2)
                        if val in out_set:
                            break
                        out_set.add(val)
                        cur = "".join(cur[perm[i]] for i in range(n))
                cws = sorted(out_set)
                try:
                    e, _ = exact_raw_energy(cws, n, d, w)
                    if e == 0:
                        return cws
                except Exception:
                    pass
                return None

            for rev in (False, True):
                v = _orbit_expand(rev)
                if v is not None and len(v) >= max(expected_m - 2, 1):
                    print(f"  [SeedOK MCYC {lens}] {href} -> EXACT E=0 M={len(v)} (table={expected_m})", flush=True)
                    return v
    return None


def build_echols_lib_u64(
    seed_code: List[int], n: int, d: int, w: int, rng_seed: int, *, num_samples: int = 80_000, top_k: int = 256
) -> Tuple[List[int], int, int]:
    existing = set(seed_code)
    np_rng = np.random.default_rng(rng_seed & 0xFFFFFFFFFFFFFFFF)
    keys = np_rng.integers(0, 0xFFFFFFFF, size=(num_samples, n), dtype=np.uint32)
    idx = np.argpartition(keys, w, axis=1)[:, :w]
    bit_vals = np.uint64(1) << idx.astype(np.uint64)
    cands = np.bitwise_or.reduce(bit_vals, axis=1)
    cands = np.unique(cands)
    if existing:
        mask_new = np.array([int(x) not in existing for x in cands], dtype=bool)
        cands = cands[mask_new]
    if len(cands) == 0:
        return [], 999999, 999999

    code_arr = np.array(seed_code, dtype=np.uint64)
    penalties = np.zeros(len(cands), dtype=np.int32)
    raws = np.zeros(len(cands), dtype=np.int32)
    chunk = 4096
    for s in range(0, len(cands), chunk):
        sub = cands[s : s + chunk]
        xr = sub[:, None] ^ code_arr[None, :]
        dist = _popcount_u64_arr(xr)
        conf = dist < d
        raws[s : s + chunk] = conf.sum(axis=1)
        penalties[s : s + chunk] = np.where(conf, d - dist, 0).sum(axis=1)

    order = np.lexsort((raws, penalties))
    return [int(cands[i]) for i in order[:top_k]], int(penalties[order[0]]), int(raws[order[0]])


def run_u64_target(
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
    batches: int = 8,
    iters_per_batch: int = 35_000,
    seed: int = 2026112701,
) -> Dict[str, Any]:
    t0_ns = time.perf_counter_ns()
    init_codes = bytearray(num_warps * MAX_M * 8)
    init_E = bytearray(num_warps * 4)
    init_rngs = bytearray(num_warps * 8)

    append_lib: List[int] = []
    if seed_code and len(seed_code) < target_m:
        append_lib, lp, lr = build_echols_lib_u64(
            seed_code, n, d, w, seed ^ (n << 16) ^ (d << 8) ^ w, num_samples=80_000, top_k=256
        )
        print(f"  [EcholsU64 {name}] 80k scan -> min_pen={lp} (min_raw={lr}) top={len(append_lib)}", flush=True)

    n_seeded = (num_warps * 7) // 8 if seed_code else 0
    n_kicked = (num_warps * 3) // 4 if seed_code else 0

    for wid in range(num_warps):
        rv = GR.sg3_rng_u64(seed, 1, 1607, wid)
        struct.pack_into("<Q", init_rngs, wid * 8, rv)
        struct.pack_into("<I", init_E, wid * 4, 999_999)
        rng = GR.SplitMix64(rv ^ 0x3C3C3C3CC3C3C3C3)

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
            if wid >= n_kicked:
                for _ in range(2):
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

        base = wid * MAX_M * 8
        for i, cw in enumerate(words):
            struct.pack_into("<Q", init_codes, base + i * 8, cw)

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
                "nt_brouwer_rosin_fig3_u64_step",
                total_threads=num_warps * 32,
                args=[
                    d_best_codes, d_best_E, d_cur_codes, d_cur_E, d_rng_states, d_tabu_mem,
                    GR.u32(target_m), GR.u32(n), GR.u32(d), GR.u32(w),
                    GR.u32(iters_per_batch), GR.u32(b),
                ],
                block_x=32,
            )
            gpu_ns_total += dec.elapsed_ns

            bes = struct.unpack(f"<{num_warps}I", runner.download_bytes(d_best_E, num_warps * 4))
            min_e = min(bes)
            if min_e < best_raw:
                win_wid = bes.index(min_e)
                raw_cw = runner.download_bytes(d_best_codes, num_warps * MAX_M * 8)
                cand_cws = list(struct.unpack_from(f"<{target_m}Q", raw_cw, win_wid * MAX_M * 8))
                cpu_e, msg = exact_raw_energy(cand_cws, n, d, w)
                if cpu_e != min_e:
                    raise RuntimeError(f"EXACT REPLAY MISMATCH {name}: gpu={min_e} != cpu={cpu_e} ({msg})")
                best_raw = cpu_e
                best_code = cand_cws
                tabu_tag = "dualbit" if (win_wid & 1) else "rosinpair"
                src_tag = "seeded" if win_wid < n_kicked else ("kicked" if win_wid < n_seeded else "random")
                print(
                    f"  [U64 {name} M={target_m}] batch {b+1}/{batches}: NEW_GPU_BEST raw_E={best_raw} "
                    f"(wid={win_wid} {src_tag}/{tabu_tag}, standing {standing_lb}..{standing_ub}, gpu_ms={gpu_ns_total//1_000_000})",
                    flush=True,
                )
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
        "best_raw_E": best_raw, "batches_done": batches_done,
        "total_fig3_steps": batches_done * iters_per_batch * num_warps,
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
            f"[DONE U64 {name} M={target_m}] raw_E={best_raw} (standing={standing_lb}..{standing_ub}) "
            f"-> {out['status']} | steps={out['total_fig3_steps']/1e9:.2f}B | gpu_ms={gpu_ms:.0f}",
            flush=True,
        )
    return out


def main() -> int:
    live = json.loads(LIVE_JSON.read_text(encoding="utf-8"))["all"]
    by_ndw = {(e["n"], e["d"], e["w"]): e for e in live}

    # Add A(32,16,13) manually from verified live brouwer_andw.html row (`25 R -26 Cha`, href=cwc/d16/a32.16.13.25)
    by_ndw[(32, 16, 13)] = {"n": 32, "d": 16, "w": 13, "lb": 25, "ub": 26, "href": "cwc/d16/a32.16.13.25"}

    # 28 highest-yield live targets NOT in Slot 0's first wave:
    #   Wave 1: ALL sibling $BASE=16 hex huge-gap d=10,12 codes (like A(26,10,12) which just fell in 3.5s!)
    #   Wave 2: ALL untouched d=14 multi-cycle & d=16 entries!
    target_ndws: List[Tuple[int, int, int]] = [
        # Wave 1: Huge-gap $BASE=16 hex & d=10/12 siblings (M <= 250!)
        (26, 10, 13),  # 234..754 (3.22x, HEX!)
        (25, 10, 12),  # 141..433 (3.07x, HEX, raw_E=1!)
        (28, 10, 10),  # 225..785 (3.49x, HEX!)
        (32, 10, 8),   # 145..402 (2.77x, HEX!)
        (30, 12, 13),  # 239..642 (2.69x, HEX!)
        (29, 12, 13),  # 153..441 (2.88x!)
        (24, 10, 12),  # 123..246 (2.00x!)
        (25, 10, 11),  # 125..379 (3.03x!)
        (26, 10, 10),  # 130..397 (3.05x!)
        (27, 10, 10),  # 162..555 (3.43x!)
        (27, 12, 12),  # 82..139
        (25, 10, 8),   # 51..75
        (26, 10, 8),   # 68..112
        # Wave 2: ALL UNTOUCHED d=14 multi-cycle + d=16 live entries!
        (32, 16, 13),  # 25..26 (1 word from exact closure!)
        (32, 14, 13),  # 70..183 (2.61x, MCYC UNTOUCHED!)
        (31, 14, 15),  # 72..183 (2.54x, MCYC UNTOUCHED!)
        (31, 14, 14),  # 66..167 (2.53x, MCYC UNTOUCHED!)
        (31, 14, 13),  # 60..129 (2.15x, MCYC UNTOUCHED!)
        (32, 14, 12),  # 55..118 (2.15x, MCYC UNTOUCHED!)
        (32, 14, 14),  # 96..233 (2.43x, UNTOUCHED!)
        (32, 14, 15),  # 96..277 (2.89x, UNTOUCHED!)
        (32, 14, 16),  # 122..295 (2.42x, UNTOUCHED!)
        (30, 14, 12),  # 36..62  (1.72x, MCYC UNTOUCHED!)
        (31, 14, 12),  # 45..77  (1.71x, MCYC UNTOUCHED!)
        (30, 14, 15),  # 62..104 (1.68x, UNTOUCHED!)
        (29, 14, 12),  # 29..47  (1.62x, UNTOUCHED!)
        (31, 14, 11),  # 35..46  (UNTOUCHED!)
        (29, 14, 11),  # 28..29  (1 word from exact closure!)
        (27, 14, 12),  # 19..20  (1 word from exact closure!)
    ]

    print(f"=== Step 1: Decoding Live Nov-25-2026 Seeds (HEX + Multi-Cycle + Orbit, {len(target_ndws)} targets) ===", flush=True)
    jobs: List[Dict[str, Any]] = []
    for n, d, w in target_ndws:
        e = by_ndw.get((n, d, w))
        if not e or e["ub"] <= e["lb"] or e["lb"] + 1 > MAX_M:
            continue
        href = e.get("href")
        seed_code = fetch_brouwer_seed_u64(href, n, d, w, e["lb"]) if href else None
        jobs.append({"n": n, "d": d, "w": w, "lb": e["lb"], "ub": e["ub"], "seed_code": seed_code})

    results: List[Dict[str, Any]] = []
    records: List[Dict[str, Any]] = []

    print(f"\n=== Step 2: Unleashing 64-bit Dual-Tabu ROSIN FIG. 3 BLITZ on RX 7900 XTX (Slot 1, {len(jobs)} targets) ===", flush=True)
    with GR.GpuSlotLease(
        who="nt-brouwer-u64-blitz-s1",
        what=f"Pass-3 64-bit Dual-Tabu Rosin Fig. 3 Blitz ({len(jobs)} live HEX + d=14/16 Brouwer targets)",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        print(f"GPU: {runner.device_name} | warps=4096 | kernel=nt_brouwer_rosin_fig3_u64_step", flush=True)
        try:
            for idx, j in enumerate(jobs):
                n, d, w, lb, ub = j["n"], j["d"], j["w"], j["lb"], j["ub"]
                cur_m = lb + 1
                cur_seed = j["seed_code"]
                iters = 45_000 if cur_m <= 80 else (30_000 if cur_m <= 160 else 20_000)
                batches = 8

                while cur_m < ub and cur_m <= MAX_M:
                    res = run_u64_target(
                        runner,
                        name=f"A_{n}_{d}_{w}_M{cur_m}",
                        n=n, d=d, w=w,
                        target_m=cur_m,
                        standing_lb=lb, standing_ub=ub,
                        seed_code=cur_seed,
                        num_warps=4096,
                        batches=batches,
                        iters_per_batch=iters,
                        seed=2026112701 + idx * 1009 + cur_m * 31,
                    )
                    results.append(res)
                    OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                    if res["status"] == "WORLD_RECORD_HIT":
                        records.append(res)
                        OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                        cur_seed = res["code"]
                        cur_m += 1
                        batches = 12  # Extra juice while actively climbing a world record!
                    else:
                        break
        finally:
            runner.close()

    print(f"\nU64 BLITZ COMPLETE! World records certified: {len(records)} -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
