"""Pass-3 Echols-Algorithm-2 Huge-Gap Strike: `$BASE=16` + Fixed `$EXEC orbit` + Neighbor Shortening/Lengthening!

Targets the softest, widest-gap (`x2.5` to `x4.1`!) live Nov-25-2026 Brouwer `A(n, d, w)` entries
(`n = 25..32`, `M = 65..320 <= MAX_M=384`) using ALL THREE Echols (Aug 2026 `arXiv:2608.13906`)
seeding modes simultaneously across our 4,096-warp RX 7900 XTX Cage-Expansion Rosin-V2 kernel:
  1. Direct champion seed from Brouwer (supporting raw binary, `$BASE=16` hex, `$EXEC cycle`,
     AND `$EXEC orbit` auto-detecting bit-0 orientation!).
  2. Direct shortening seed from `(n + 1, d, w)` (coordinate `j` maximizing `x_j == 0`) — breaks rigid
     cyclic cages by dropping into an entirely fresh basin!
  3. Zero-slice lengthening seed from `(n - 1, d, w)` (`0x` union greedy `1y` with `d_H(x, y) >= d - 1`).

Every single `E = 0` hit with `M > standing_lb` is:
  * Bit-exact CPU replay verified (`exact_raw_energy == 0`, exact weight `w`, zero duplicates),
  * Opposite-CCX Dual-Verified in `SilVM-0` (`C99 == Rust: OK`, `axiom_mask = 0x0000`, `caps = 0`),
  * Saved as a Brouwer-ready binary `.txt` file AND immediately climbed `M -> M+1 -> M+2 -> ...`!
"""

from __future__ import annotations

import json
import re
import struct
import sys
import time
import urllib.request
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from certify_novel_targets import _build_and_dual_verify, assemble_code_lb_checker  # noqa: E402
from run_brouwer_cw_tabu import _apply_perm, _cw_to_str, _parse_cycle_perm, _str_to_cw, pick_best_append_cw  # noqa: E402
from run_brouwer_pt import exact_raw_energy, rand_cw_py  # noqa: E402
from run_brouwer_rosin_v2 import MAX_M, TABU_SZ, run_rosin_v2_target  # noqa: E402

PASS3_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")
HSACO_PATH = PASS3_DIR.joinpath("hsaco", "nt_brouwer_rosin_v2.hsaco")
SEED_CACHE = PASS3_DIR.joinpath("brouwer_seeds")
REC_DIR = PASS3_DIR.joinpath("brouwer_world_records")
OUT_JSON = PASS3_DIR.joinpath("brouwer_echols_strike_results.json")


def fetch_brouwer_seed_universal(href: str, n: int, d: int, w: int, expected_m: int) -> Optional[List[int]]:
    """Decode ALL Brouwer code formats: raw binary, `$BASE=16` hex, `$EXEC cycle`, `$EXEC orbit` (both bit orders!)."""
    SEED_CACHE.mkdir(parents=True, exist_ok=True)
    safe_name = href.replace("/", "_")
    cache_fp = SEED_CACHE.joinpath(safe_name)
    if cache_fp.is_file():
        txt = cache_fp.read_text(encoding="utf-8", errors="replace")
    else:
        url = "https://www.win.tue.nl/~aeb/codes/" + href.lstrip("/")
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            txt = urllib.request.urlopen(req, timeout=12).read().decode("utf-8", errors="replace")
            cache_fp.write_text(txt, encoding="utf-8")
        except Exception as e:
            print(f"  [SeedFetch] {href} ERR: {e}", flush=True)
            return None

    lines = [ln.strip() for ln in txt.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    if not lines:
        return None

    def _try_verify(cws: List[int]) -> Optional[List[int]]:
        if not cws:
            return None
        try:
            e, _ = exact_raw_energy(cws, n, d, w)
            if e == 0:
                return sorted(set(cws))
        except Exception:
            pass
        return None

    # 1) $BASE=16 hexadecimal format!
    if lines[0].upper().startswith("$BASE=16"):
        hex_lines = [ln for ln in lines[1:] if re.fullmatch(r"[0-9A-Fa-f]+", ln)]
        cws = [int(h, 16) for h in hex_lines]
        v = _try_verify(cws)
        if v is not None:
            print(f"  [SeedOK HEX] {href} -> EXACT E=0 M={len(v)} (table={expected_m})", flush=True)
            return v
        return None

    # 2) $EXEC cycle / orbit
    if lines[0].startswith("$EXEC"):
        cmd = lines[0].lower()
        # Separate permutation lines (before '..') from binary generator lines (after '..')
        bin_lines = [ln for ln in lines[1:] if re.fullmatch(r"[01]+", ln) and len(ln) == n]
        perm_lines = [ln for ln in lines[1:] if "(" in ln and ")" in ln]
        if "cycle" in cmd:
            L = n
            m_l = re.search(r"cycle\s+(\d+)", cmd)
            if m_l:
                L = int(m_l.group(1))
            perm = [(i + 1) % L if i < L else i for i in range(n)]
            for bit_rev in (False, True):
                seen = set()
                for bl in bin_lines:
                    cur = int(bl, 2) if bit_rev else _str_to_cw(bl)
                    while cur not in seen:
                        seen.add(cur)
                        cur = _apply_perm(cur, perm, n)
                v = _try_verify(list(seen))
                if v is not None and len(v) >= expected_m // 2:
                    print(f"  [SeedOK CYC] {href} -> EXACT E=0 M={len(v)} (table={expected_m})", flush=True)
                    return v
            return None
        if "orbit" in cmd:
            # Try BOTH bit orientations (MSB-0 vs LSB-0) AND both cycle directions (forward vs inverse)!
            perms_fwd = [_parse_cycle_perm(pl, n) for pl in perm_lines]
            # Wait: also note in some Brouwer files (like i32.15), there are TWO groups or only the generators
            # listed before '..' apply, AND the permutation might be 1-based if max index == n!
            max_idx = max((int(x) for pl in perm_lines for x in re.findall(r"\d+", pl)), default=0)
            if max_idx == n:
                # 1-based cycle indices! Shift down by 1
                perms_fwd = []
                for pl in perm_lines:
                    p = list(range(n))
                    for cyc in re.findall(r"\(([^)]+)\)", pl):
                        nums = [int(x) - 1 for x in re.findall(r"\d+", cyc)]
                        if len(nums) >= 2:
                            for idx in range(len(nums)):
                                p[nums[idx]] = nums[(idx + 1) % len(nums)]
                    perms_fwd.append(p)
            for bit_rev in (False, True):
                seen = set()
                q = [int(bl, 2) if bit_rev else _str_to_cw(bl) for bl in bin_lines]
                for x in q:
                    seen.add(x)
                while q and len(seen) <= expected_m * 4 + 64:
                    u = q.pop()
                    for p in perms_fwd:
                        v = _apply_perm(u, p, n)
                        if v not in seen:
                            seen.add(v)
                            q.append(v)
                v_ok = _try_verify(list(seen))
                if v_ok is not None:
                    print(f"  [SeedOK ORB rev={bit_rev}] {href} -> EXACT E=0 M={len(v_ok)} (table={expected_m})", flush=True)
                    return v_ok
            return None

    # 3) Raw binary strings
    bin_lines = [ln for ln in lines if re.fullmatch(r"[01]+", ln) and len(ln) == n]
    if bin_lines:
        v = _try_verify([_str_to_cw(bl) for bl in bin_lines])
        if v is not None:
            print(f"  [SeedOK BIN] {href} -> EXACT E=0 M={len(v)} (table={expected_m})", flush=True)
            return v
    return None


def echols_shorten_seed(code_n1: Sequence[int], n_plus_1: int) -> List[int]:
    """Echols Algorithm 2: shorten (n+1, d, w) -> (n, d, w) picking coordinate j maximizing |{x : x_j == 0}|."""
    best: List[int] = []
    for j in range(n_plus_1):
        lo_mask = (1 << j) - 1
        sub = []
        for x in code_n1:
            if not ((x >> j) & 1):
                sub.append((x & lo_mask) | ((x >> (j + 1)) << j))
        if len(sub) > len(best):
            best = sub
    return best


def echols_lengthen_seed(code_nm1: Sequence[int], n: int, d: int, w: int, target_m: int, seed: int) -> List[int]:
    """Echols Algorithm 2: lengthen (n-1, d, w) -> (n, d, w) by placing 0x + greedy 1y (weight w-1, dist >= d-1)."""
    c0 = list(code_nm1)  # bit n-1 is 0!
    rng = GR.SplitMix64(seed)
    c1: List[int] = []
    hi_bit = 1 << (n - 1)
    # Sample compatible weight-(w-1) words in n-1 bits!
    for _ in range(12000):
        if len(c0) + len(c1) >= target_m:
            break
        y = rand_cw_py(rng, n - 1, w - 1)
        ok = True
        for x in c0:
            if (x ^ y).bit_count() < d - 1:
                ok = False
                break
        if not ok:
            continue
        for z in c1:
            if (z ^ y).bit_count() < d:
                ok = False
                break
        if ok:
            c1.append(y)
    return c0 + [hi_bit | y for y in c1]


def main() -> int:
    REC_DIR.mkdir(parents=True, exist_ok=True)
    prog_code = assemble_code_lb_checker()
    live = json.loads(PASS3_DIR.joinpath("brouwer_andw_live.json").read_text(encoding="utf-8"))
    by_ndw = {(e["n"], e["d"], e["w"]): e for e in live["all"]}

    # Highest-ratio HUGE-GAP (`x2.5..x4.1`) live Nov-25-2026 targets (`M <= 340 <= MAX_M=384`)!
    # Includes `$BASE=16` hex champions, old greedy (`g`), old cyclic (`c`), and neighbor shortening/lengthening!
    hit_list = [
        (30, 10, 9),   # 203 - 657 (OLD! x3.24 gap, $BASE=16!)
        (32, 10, 8),   # 145 - 402 (OLD! x2.77 gap, $BASE=16!)
        (28, 10, 10),  # 225 Smi - 785 (OLD! x3.49 gap, $BASE=16!)
        (26, 10, 12),  # 213 Bol - 691 (OLD! x3.24 gap, $BASE=16!)
        (26, 10, 13),  # 234 E - 754 (x3.22 gap, $BASE=16!)
        (25, 10, 12),  # 141 E - 433 (x3.07 gap, $BASE=16!)
        (29, 12, 12),  # 120 Bo - 298 (OLD! x2.48 gap!)
        (29, 12, 13),  # 153 E - 441 (x2.88 gap!)
        (29, 12, 14),  # 174 E - 492 (x2.83 gap!)
        (30, 12, 13),  # 239 E - 642 (x2.69 gap, $BASE=16!)
        (32, 12, 11),  # 215 Cha - 573 (OLD! x2.67 gap!)
        (32, 10, 9),   # 307 Ol - 1143 (OLD! x3.72 gap, $BASE=16!)
        (30, 12, 15),  # 302 sb - 894 (OLD! x2.96 gap, $BASE=16!)
        (24, 10, 12),  # 123 - 246 (x2.00 gap!)
        (30, 12, 9),   # 44 - 74 (x1.68 gap!)
        (25, 10, 8),   # 51 - 75 (x1.47 gap!)
        (32, 14, 11),  # 40 - 68 (x1.70 gap!)
    ]

    print("=== Step 1: Fetching & Verifying ALL Direct + Neighbor Live Nov-25-2026 Brouwer Seeds ===", flush=True)
    seed_bank: Dict[Tuple[int, int, int], List[int]] = {}
    # Fetch target seeds AND their (n-1, d, w) and (n+1, d, w) neighbors for Echols Algorithm 2!
    to_fetch = set()
    for n, d, w in hit_list:
        for nn in (n - 1, n, n + 1):
            if (nn, d, w) in by_ndw and by_ndw[(nn, d, w)].get("href"):
                to_fetch.add((nn, d, w))
    for key in sorted(to_fetch):
        e = by_ndw[key]
        sc = fetch_brouwer_seed_universal(e["href"], e["n"], e["d"], e["w"], e["lb"])
        if sc is not None:
            seed_bank[key] = sc

    records: List[Dict[str, Any]] = []
    results: List[Dict[str, Any]] = []

    print(f"\n=== Step 2: Unleashing Echols-Seeded Cage-Expansion Rosin-V2 on RX 7900 XTX (Slot 1) ===", flush=True)
    with GR.GpuSlotLease(
        who="nt-brouwer-echols-s1",
        what="Pass-3 Echols-Alg2 + $BASE=16 Huge-Gap Live Nov-2026 Brouwer World-Record Hunt (Rosin-V2)",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        try:
            print(f"GPU: {runner.device_name} | warps=4096 | verified_seeds={len(seed_bank)}", flush=True)
            for idx, (n, d, w) in enumerate(hit_list):
                e = by_ndw.get((n, d, w))
                if not e:
                    continue
                lb, ub = e["lb"], e["ub"]
                # Build candidate seeds: (1) Direct champion, (2) Shortened (n+1,d,w), (3) Lengthened (n-1,d,w)
                seed_variants: List[Tuple[str, List[int]]] = []
                if (n, d, w) in seed_bank:
                    seed_variants.append(("direct", seed_bank[(n, d, w)]))
                if (n + 1, d, w) in seed_bank:
                    sh = echols_shorten_seed(seed_bank[(n + 1, d, w)], n + 1)
                    if len(sh) >= int(lb * 0.72):
                        e_sh, _ = exact_raw_energy(sh, n, d, w)
                        if e_sh == 0:
                            seed_variants.append((f"short_{len(sh)}", sh))
                if (n - 1, d, w) in seed_bank:
                    lg = echols_lengthen_seed(seed_bank[(n - 1, d, w)], n, d, w, lb + 1, seed=9000 + idx)
                    if len(lg) >= int(lb * 0.85):
                        e_lg, _ = exact_raw_energy(lg, n, d, w)
                        if e_lg == 0:
                            seed_variants.append((f"len_{len(lg)}", lg))

                if not seed_variants:
                    continue

                cur_m = lb + 1
                iters = 10000 if cur_m <= 100 else (5000 if cur_m <= 180 else (3000 if cur_m <= 260 else 2000))
                bts = 20

                # Try each seed variant (direct first, then neighbor seeds!)
                broken = False
                for stag, sv in seed_variants:
                    if len(sv) > lb:
                        # Neighbor shortening/lengthening ALREADY BEAT STANDING LB AT E = 0!!
                        cur_m = len(sv)
                        print(f"  *** INSTANT NEIGHBOR RECORD?! {stag} gives M={cur_m} > {lb} E=0! ***", flush=True)
                    while cur_m <= ub and cur_m <= MAX_M:
                        res = run_rosin_v2_target(
                            runner,
                            name=f"A_{n}_{d}_{w}_{stag}_M{cur_m}",
                            n=n, d=d, w=w,
                            target_m=cur_m,
                            standing_lb=lb, standing_ub=ub,
                            seed_code=sv,
                            num_warps=4096,
                            batches=bts,
                            iters_per_batch=iters,
                            seed=2026112700 + idx * 1009 + cur_m * 71,
                        )
                        results.append(res)
                        OUT_JSON.write_text(json.dumps({"records": records, "results": results}, indent=2), encoding="utf-8")
                        if res["final_raw_E"] == 0:
                            hit_cws = [int(h, 16) for h in res["codewords_hex"]]
                            e_chk, msg = exact_raw_energy(hit_cws, n, d, w)
                            assert e_chk == 0 and len(set(hit_cws)) == cur_m, f"Verify fail: {msg}"
                            inp = [0x434F444556333031, n, d, w, cur_m] + hit_cws
                            gas = max(500_000, cur_m * cur_m * 100 + cur_m * 400)
                            slab_fp = REC_DIR.joinpath(f"WORLD_RECORD_A_{n}_{d}_{w}_M{cur_m}.slab")
                            cert = _build_and_dual_verify(
                                prog_code, inp, 4, gas, f"world_record_A_{n}_{d}_{w}_ge_{cur_m}", slab_fp
                            )
                            txt_fp = REC_DIR.joinpath(f"a{n}.{d}.{w}.{cur_m}.txt")
                            txt_fp.write_text("\n".join(_cw_to_str(cw, n) for cw in hit_cws) + "\n", encoding="ascii")
                            rec = {
                                "n": n, "d": d, "w": w, "old_standing_lb": lb, "standing_ub": ub,
                                "new_certified_lb": cur_m, "gain": cur_m - lb, "seed_mode": stag,
                                "txt_path": str(txt_fp), "cert": cert,
                            }
                            records.append(rec)
                            print(
                                f"\n  *** [LIVE NOV-25-2026 WORLD RECORD CERTIFIED!] A({n},{d},{w}) >= {cur_m} "
                                f"(BEATS BROUWER LB {lb} by +{cur_m - lb}, seed={stag}!) | C99==Rust: {cert['verify_line']} ***\n",
                                flush=True,
                            )
                            OUT_JSON.write_text(json.dumps({"records": records, "results": results}, indent=2), encoding="utf-8")
                            sv = hit_cws
                            cur_m += 1
                            broken = True
                        else:
                            break
                    if broken:
                        break
        finally:
            runner.close()

    print(f"\nECHOLS HUGE-GAP STRIKE COMPLETE! Live World Records Certified: {len(records)} -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
