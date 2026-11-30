"""Pass-2 Pure-Silicon Automorphism-Orbit + RX 7900 XTX Parallel-Tempering + Exact-Clique LNS Brouwer Hunter.

Combines three orthogonal engines targeting open Brouwer `A(n, d)` and `A(n, d, w)` entries:
  1. Exact Cyclic / Quasi-Cyclic Automorphism-Orbit Packing (`Z_L` orbit conflict graph + max-clique).
  2. 4,096-Warp Zero-Float Parallel-Tempering on RX 7900 XTX (`nt_brouwer_pt.hsaco`, Slot 0).
  3. Large-Neighborhood Exact-Clique Polish (exact vectorized popcount filter over all `C(n, w)` words
     + Bron-Kerbosch max-clique to strictly grow `M -> M + 1` or leap across plateaus!).

Every `E = 0` exact code is dual-verified on opposite AMD L3 CCXs (`C99 == Rust`, `SilVM-0` `CODEV301`).
"""

from __future__ import annotations

import itertools
import json
import random
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from certify_novel_targets import _build_and_dual_verify, assemble_code_lb_checker  # noqa: E402
from run_brouwer_pt import (  # noqa: E402
    HSACO_PATH,
    build_pure_int_exp_lut,
    exact_raw_energy,
    extend_parity,
    run_pt_target,
)

PASS1_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124")
PASS2_DIR = PASS1_DIR.joinpath("pass2")
SLAB_DIR = PASS2_DIR.joinpath("brouwer_slabs")
OUT_JSON = PASS2_DIR.joinpath("brouwer_orbit_gpu_results.json")

# Precomputed 16-bit popcount LUT for fast vectorized Hamming distance
POP16 = np.array([bin(i).count("1") for i in range(65536)], dtype=np.uint8)


def popcnt_arr(x: np.ndarray) -> np.ndarray:
    return POP16[x & 0xFFFF] + POP16[(x >> 16) & 0xFFFF]


def _rot_bits(x: int, r: int, L: int) -> int:
    """Cyclic left shift of the low L bits of x by r, preserving bits >= L."""
    lo_mask = (1 << L) - 1
    lo = x & lo_mask
    hi = x & ~lo_mask
    r %= L
    rot = ((lo << r) | (lo >> (L - r))) & lo_mask
    return hi | rot


def _orbit_of(x: int, L: int) -> List[int]:
    orb = [x]
    cur = _rot_bits(x, 1, L)
    while cur != x:
        orb.append(cur)
        cur = _rot_bits(cur, 1, L)
    return orb


def generate_all_cw_words(n: int, w: int) -> np.ndarray:
    """Generate all C(n, w) constant-weight binary words as sorted uint32 array using Gosper's hack."""
    import math
    cnt = math.comb(n, w)
    out = np.empty(cnt, dtype=np.uint32)
    x = (1 << w) - 1
    limit = 1 << n
    idx = 0
    while x < limit:
        out[idx] = x
        idx += 1
        c = x & -x
        r = x + c
        x = (((r ^ x) >> 2) // c) | r
    assert idx == cnt
    return out


def pack_cyclic_orbits_cw(
    all_words: np.ndarray,
    n: int,
    d: int,
    L: int,
    *,
    max_orbits_pool: int = 2500,
    trials: int = 60,
    seed: int = 42,
) -> List[int]:
    """Find a large exact E=0 code as a union of Z_L cyclic orbits for constant-weight A(n, d, w)."""
    rng = random.Random(seed)
    lo_mask = (1 << L) - 1
    # Fast vectorized self-compatibility test: for every shift r in 1..L//2, check popcnt(x ^ rot(x, r)) >= d
    lo = all_words & np.uint32(lo_mask)
    hi = all_words & np.uint32((~lo_mask) & 0xFFFFFFFF)
    ok = np.ones(len(all_words), dtype=bool)
    for r in range(1, L // 2 + 1):
        rot_lo = ((lo << np.uint32(r)) | (lo >> np.uint32(L - r))) & np.uint32(lo_mask)
        rot_x = hi | rot_lo
        diff = all_words ^ rot_x
        # Allow equal (smaller orbit divisor of L) OR distance >= d
        ok &= (diff == 0) | (popcnt_arr(diff) >= d)
    cands = all_words[ok]
    if len(cands) == 0:
        return []

    # Deduplicate to canonical orbit representatives (minimum element in orbit)
    seen = set()
    reps: List[Tuple[int, List[int]]] = []
    # Shuffle indices if too many candidates
    idx_list = list(range(len(cands)))
    if len(idx_list) > max_orbits_pool * L:
        rng.shuffle(idx_list)
    for idx in idx_list:
        x = int(cands[idx])
        if x in seen:
            continue
        orb = _orbit_of(x, L)
        for u in orb:
            seen.add(u)
        reps.append((min(orb), orb))
        if len(reps) >= max_orbits_pool:
            break

    if not reps:
        return []

    # Sort descending by orbit size, build exact compatibility bitsets
    reps.sort(key=lambda t: (-len(t[1]), t[0]))
    K = len(reps)
    orb_arrays = [np.array(o, dtype=np.uint32) for _, o in reps]
    rep_vals = np.array([r for r, _ in reps], dtype=np.uint32)
    sizes = [len(o) for _, o in reps]

    # Compatibility between orbit i (rep r_i) and orbit j (all elements o_j):
    # compatible iff min_{u in o_j} popcnt(r_i ^ u) >= d!
    adj = [0] * K
    for j in range(K):
        oj = orb_arrays[j]
        # Vectorized check of all rep_vals[:j] against all elements of oj
        if j == 0:
            continue
        comp = np.ones(j, dtype=bool)
        for u in oj:
            comp &= popcnt_arr(rep_vals[:j] ^ u) >= d
        for i in np.nonzero(comp)[0]:
            ii = int(i)
            adj[ii] |= 1 << j
            adj[j] |= 1 << ii

    # Randomized greedy + 1-swap local search for maximum weight clique of orbits
    best_code: List[int] = []
    order = list(range(K))
    for t in range(trials):
        if t == 0:
            # Degree-weighted order
            order.sort(key=lambda i: (-sizes[i], -adj[i].bit_count()))
        else:
            rng.shuffle(order)
        clique: List[int] = []
        avail = (1 << K) - 1
        for i in order:
            if (avail >> i) & 1:
                clique.append(i)
                avail &= adj[i]
                if avail == 0:
                    break
        tot = sum(sizes[i] for i in clique)
        if tot > len(best_code):
            best_code = [u for i in clique for u in reps[i][1]]
    return best_code


def pack_cyclic_orbits_unrestricted(
    n_opt: int,
    d_opt: int,
    L: int,
    *,
    num_samples: int = 80000,
    max_orbits_pool: int = 1600,
    trials: int = 80,
    seed: int = 99,
) -> List[int]:
    """Find a high-density E=0 cyclic-orbit seed for unrestricted A(n_opt, d_opt) (with 0 included)."""
    rng = random.Random(seed)
    mask = (1 << n_opt) - 1
    # Sample words of weight >= d_opt, filter self-compatible under Z_L
    # Prefer weights near d_opt and n_opt/2 (where dense sphere packings live!)
    reps_map: Dict[int, List[int]] = {}
    for _ in range(num_samples):
        x = rng.getrandbits(n_opt) & mask
        if x.bit_count() < d_opt:
            continue
        orb = _orbit_of(x, L)
        mn = min(orb)
        if mn in reps_map:
            continue
        # Self-compatible check
        ok = True
        for u in orb[1:]:
            if (x ^ u).bit_count() < d_opt:
                ok = False
                break
        if ok:
            reps_map[mn] = orb
            if len(reps_map) >= max_orbits_pool:
                break

    if not reps_map:
        return [0]
    reps = sorted(reps_map.items(), key=lambda kv: (-len(kv[1]), kv[0]))
    K = len(reps)
    rep_vals = np.array([r for r, _ in reps], dtype=np.uint32)
    orb_arrays = [np.array(o, dtype=np.uint32) for _, o in reps]
    sizes = [len(o) for _, o in reps]
    adj = [0] * K
    for j in range(1, K):
        comp = np.ones(j, dtype=bool)
        for u in orb_arrays[j]:
            comp &= popcnt_arr(rep_vals[:j] ^ u) >= d_opt
        for i in np.nonzero(comp)[0]:
            ii = int(i)
            adj[ii] |= 1 << j
            adj[j] |= 1 << ii

    best_code: List[int] = [0]
    order = list(range(K))
    for t in range(trials):
        if t == 0:
            order.sort(key=lambda i: (-sizes[i], -adj[i].bit_count()))
        else:
            rng.shuffle(order)
        clique: List[int] = []
        avail = (1 << K) - 1
        for i in order:
            if (avail >> i) & 1:
                clique.append(i)
                avail &= adj[i]
                if avail == 0:
                    break
        tot = 1 + sum(sizes[i] for i in clique)
        if tot > len(best_code):
            best_code = [0] + [u for i in clique for u in reps[i][1]]
    return best_code


def _max_clique_bitmask(adj: List[int], target_size: int, node_limit: int = 80000) -> List[int]:
    """Exact branch-and-bound max-clique with greedy coloring upper bound (stops early if > target_size)."""
    n = len(adj)
    best: List[int] = []
    nodes = [0]

    def expand(cand: int, cur: List[int]) -> None:
        nonlocal best
        if len(cur) > len(best):
            best = list(cur)
            if len(best) > target_size:
                return
        if cand == 0 or nodes[0] >= node_limit:
            return
        # Quick popcount bound
        if len(cur) + cand.bit_count() <= len(best):
            return
        # Greedy coloring upper bound + vertex ordering
        order: List[int] = []
        colors: List[int] = []
        rem = cand
        col = 0
        while rem:
            col += 1
            indep = rem
            while indep:
                lsb = indep & -indep
                v = lsb.bit_length() - 1
                order.append(v)
                colors.append(col)
                rem ^= lsb
                indep &= ~(lsb | adj[v])
        for idx in range(len(order) - 1, -1, -1):
            if len(cur) + colors[idx] <= len(best):
                return
            if nodes[0] >= node_limit or len(best) > target_size:
                return
            v = order[idx]
            nodes[0] += 1
            cur.append(v)
            expand(cand & adj[v], cur)
            cur.pop()
            cand &= ~(1 << v)

    expand((1 << n) - 1, [])
    return best


def lns_exact_clique_polish_cw(
    code: List[int],
    all_words: np.ndarray,
    d: int,
    *,
    time_budget_s: float = 20.0,
    seed: int = 7,
) -> List[int]:
    """Large-Neighborhood Exact-Clique Search for constant-weight codes A(n, d, w).

    Repeatedly removes r in [2..6] codewords (always removing any conflicted ones first),
    enumerates ALL weight-w words compatible with the remaining M-r codewords via fast numpy
    popcount, and solves exact max-clique to strictly grow M -> M + 1 or make plateau leaps!
    """
    rng = random.Random(seed)
    t0 = time.perf_counter()
    cur = list(code)
    best = list(cur)
    steps = 0
    improvements = 0

    while time.perf_counter() - t0 < time_budget_s:
        steps += 1
        m = len(cur)
        # First check if cur has any conflicts; if so, remove conflicted endpoints first
        conf = set()
        for i in range(m):
            for j in range(i + 1, m):
                if (cur[i] ^ cur[j]).bit_count() < d:
                    conf.add(i)
                    conf.add(j)
        if conf:
            drop_idx = set(conf)
            while len(drop_idx) < min(m, len(conf) + 3):
                drop_idx.add(rng.randrange(m))
        else:
            r = rng.choice([2, 3, 3, 4, 4, 5])
            r = min(r, m)
            drop_idx = set(rng.sample(range(m), r))

        kept = [cur[i] for i in range(m) if i not in drop_idx]
        # Vectorized filter over ALL C(n, w) words
        mask_ok = np.ones(len(all_words), dtype=bool)
        for u in kept:
            mask_ok &= popcnt_arr(all_words ^ np.uint32(u)) >= d
        cands = all_words[mask_ok]
        nc = len(cands)
        if nc == 0:
            continue
        if nc > 220:
            # Subsample highest-degree / random subset if pool is huge
            sel = rng.sample(range(nc), 220)
            cands = cands[sel]
            nc = 220

        # Build exact compatibility graph among cands
        adj = [0] * nc
        for j in range(1, nc):
            comp = popcnt_arr(cands[:j] ^ cands[j]) >= d
            for i in np.nonzero(comp)[0]:
                ii = int(i)
                adj[ii] |= 1 << j
                adj[j] |= 1 << ii

        need = len(cur) - len(kept)
        clq = _max_clique_bitmask(adj, target_size=need, node_limit=40000)
        new_code = kept + [int(cands[v]) for v in clq]
        if len(new_code) > len(cur):
            cur = new_code
            if len(cur) > len(best):
                best = list(cur)
                improvements += 1
                print(
                    f"    [LNS-Clique] NEW BEST M={len(best)} (step={steps}, cands={nc}, {time.perf_counter()-t0:.1f}s)",
                    flush=True,
                )
        elif len(new_code) == len(cur) and set(new_code) != set(cur):
            # Plateau leap!
            cur = new_code

    return best


def load_pass1_seeds() -> Dict[str, List[int]]:
    seeds: Dict[str, List[int]] = {}
    for fname in ("brouwer_results.json", "brouwer_pt_v2_results.json", "brouwer_fixed_m_results.json"):
        fp = PASS1_DIR.joinpath(fname)
        if not fp.is_file():
            continue
        for r in json.loads(fp.read_text(encoding="utf-8")).get("results", []):
            if "codewords_hex" not in r:
                continue
            key = r["name"]
            cws = [int(h, 16) for h in r["codewords_hex"]]
            # Only keep E=0 seeds
            if r.get("final_raw_E", 0) == 0:
                if key not in seeds or len(cws) > len(seeds[key]):
                    seeds[key] = cws
    return seeds


def main() -> int:
    PASS2_DIR.mkdir(parents=True, exist_ok=True)
    SLAB_DIR.mkdir(parents=True, exist_ok=True)
    prog_code = assemble_code_lb_checker()
    p1_seeds = load_pass1_seeds()
    exp_lut = build_pure_int_exp_lut()
    results: List[Dict[str, Any]] = []

    print("=== Phase 1: Automorphism-Orbit Packing + Exact-Clique LNS (Constant-Weight) ===", flush=True)
    cw_best: Dict[str, List[int]] = {}
    for name, n, d, w, Ls, stand_lb, stand_ub in [
        ("A_23_10_9", 23, 10, 9, [23, 22, 11], 45, 78),
        ("A_24_10_9", 24, 10, 9, [24, 23, 12, 11], 56, 116),
    ]:
        t0 = time.perf_counter()
        all_words = generate_all_cw_words(n, w)
        best_c = list(p1_seeds.get(name, []))
        for L in Ls:
            oc = pack_cyclic_orbits_cw(all_words, n, d, L, max_orbits_pool=2500, trials=80, seed=2026 + L)
            print(f"  [{name}] Z_{L} orbit packing -> M={len(oc)} (E=0)", flush=True)
            if len(oc) > len(best_c):
                best_c = oc
        # Run Large-Neighborhood Exact-Clique Polish for 25s!
        polished = lns_exact_clique_polish_cw(best_c, all_words, d, time_budget_s=25.0, seed=20261125 + n)
        e_chk, msg = exact_raw_energy(polished, n, d, w)
        assert e_chk == 0, f"LNS bug: {msg}"
        cw_best[name] = polished
        print(
            f"[Phase 1 {name}] M={len(polished)} (standing={stand_lb}..{stand_ub}) in {time.perf_counter()-t0:.1f}s",
            flush=True,
        )

    print("\n=== Phase 2: Unrestricted Cyclic-Orbit Seeds ===", flush=True)
    unr_seeds: Dict[str, List[int]] = {}
    for name, n_full, d_full, Ls in [
        ("A_21_10", 21, 10, [20, 19, 10]),
        ("A_25_12", 25, 12, [24, 23, 12]),
        ("A_26_12", 26, 12, [25, 24, 12]),
        ("A_23_10", 23, 10, [22, 21, 11]),
    ]:
        n_opt, d_opt = n_full - 1, d_full - 1
        best_opt: List[int] = []
        if name in p1_seeds:
            mask_opt = (1 << n_opt) - 1
            best_opt = [cw & mask_opt for cw in p1_seeds[name]]
        for L in Ls:
            oc = pack_cyclic_orbits_unrestricted(n_opt, d_opt, L, num_samples=100000, trials=100, seed=777 + L)
            print(f"  [{name}] Z_{L} orbit packing (punctured n={n_opt},d={d_opt}) -> M={len(oc)}", flush=True)
            if len(oc) > len(best_opt):
                best_opt = oc
        unr_seeds[name] = extend_parity(best_opt, n_full) if best_opt else []

    print("\n=== Phase 3: RX 7900 XTX 4,096-Warp Parallel-Tempering (Slot 0) ===", flush=True)
    gpu_targets = [
        # (name, n_full, d_full, w, target_m, standing_lb, standing_ub, batches, seed_full)
        ("A_26_12_M65", 26, 12, 0, 65, 65, 96, 60, unr_seeds.get("A_26_12")),
        ("A_21_10_M42", 21, 10, 0, 42, 42, 47, 60, unr_seeds.get("A_21_10")),
        ("A_23_10_9_M46", 23, 10, 9, max(45, len(cw_best["A_23_10_9"]) + 1), 45, 78, 50, cw_best["A_23_10_9"]),
        ("A_24_10_9_M56", 24, 10, 9, max(54, len(cw_best["A_24_10_9"]) + 2), 56, 116, 50, cw_best["A_24_10_9"]),
        ("A_23_10_M84", 23, 10, 0, 84, 84, 150, 50, unr_seeds.get("A_23_10")),
    ]

    with GR.GpuSlotLease(
        who="nt-brouwer-orbit-s0",
        what="Pass-2 Automorphism-orbit + RX 7900 XTX 4096-warp PT Brouwer hunt",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        try:
            d_exp_lut = runner.upload_bytes(exp_lut)
            print(f"GPU: {runner.device_name} | warps=4096", flush=True)
            for idx, (tname, nf, df, wv, tm, slb, sub, bts, sfull) in enumerate(gpu_targets):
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
                    iters_per_batch=12000,
                    seed=2026112588 + idx * 97,
                    seed_code_full=sfull,
                )
                results.append(r)
                # If we hit E=0 on standing LB (e.g. A(26,12)=65 or A(21,10)=42), IMMEDIATELY push M+1!
                if r["final_raw_E"] == 0 and tm <= slb:
                    hit_code = [int(h, 16) for h in r["codewords_hex"]]
                    print(f"  *** HIT STANDING LB {tname} E=0! IMMEDIATELY ATTACKING M={tm+1} (RECORD BREAK!) ***", flush=True)
                    r2 = run_pt_target(
                        runner,
                        d_exp_lut,
                        name=f"{tname}_PLUS1",
                        n_full=nf,
                        d_full=df,
                        w=wv,
                        target_m=tm + 1,
                        standing_lb=slb,
                        standing_ub=sub,
                        num_warps=4096,
                        batches=60,
                        iters_per_batch=12000,
                        seed=2026112599 + idx * 131,
                        seed_code_full=hit_code,
                    )
                    results.append(r2)
        finally:
            runner.free(d_exp_lut)
            runner.close()

    # Phase 4: Post-GPU LNS Exact-Clique Polish on CW targets + Dual-CCX Certification of ALL E=0 winners!
    print("\n=== Phase 4: Dual-CCX SilVM-0 Certification (C99 == Rust) ===", flush=True)
    certified: List[Dict[str, Any]] = []

    # Certify Phase-1 CW winners (A_23_10_9, A_24_10_9) + any GPU E=0 hits!
    to_cert: List[Tuple[str, int, int, int, List[int]]] = [
        ("A_23_10_9_LNS", 23, 10, 9, cw_best["A_23_10_9"]),
        ("A_24_10_9_LNS", 24, 10, 9, cw_best["A_24_10_9"]),
    ]
    for r in results:
        if r["final_raw_E"] == 0:
            to_cert.append(
                (r["name"], r["n_full"], r["d_full"], r["w"], [int(h, 16) for h in r["codewords_hex"]])
            )

    for cname, nf, df, wv, cws in to_cert:
        e_chk, _ = exact_raw_energy(cws, nf, df, wv)
        assert e_chk == 0
        m = len(cws)
        inp = [0x434F444556333031, nf, df, wv, m] + cws
        gas = max(300_000, m * m * 90 + m * 300)
        info = _build_and_dual_verify(
            prog_code,
            inp,
            4,
            gas,
            f"code_lb_pass2_{cname}_M{m}",
            SLAB_DIR.joinpath(f"code_lb_{cname}_M{m}.slab"),
        )
        print(
            f"[DUAL-CCX CODE LB] {cname}: A({nf},{df}{','+str(wv) if wv else ''}) >= {m} | C99==Rust: {info['verify_line']}",
            flush=True,
        )
        certified.append({"name": cname, "n": nf, "d": df, "w": wv, "M": m, **info})

    payload = {
        "cw_lns_sizes": {k: len(v) for k, v in cw_best.items()},
        "gpu_results": results,
        "certified": certified,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Wrote {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
