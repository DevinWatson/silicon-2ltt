"""Pass-3 Track 2: Live Nov-25-2026 Brouwer Seeded RX 7900 XTX 4,096-Warp Steepest-Descent Bit-Swap Tabu Hunter.

Directly downloads Brouwer's live standing champion codes (`https://www.win.tue.nl/~aeb/codes/cwc/...`,
supporting raw binary strings, `$EXEC cycle`, and `$EXEC orbit` permutation-group BFS!), verifies
exact `E = 0` at `M = standing_lb`, appends +1 smart low-conflict codeword -> `M = standing_lb + 1`,
and unleashes 4,096 simultaneous Wave32 steepest-descent bit-swap tabu warps (`nt_brouwer_cw_tabu.hsaco`,
`ISA_AUDIT_VIOLATIONS = 0`, zero floats, zero `v_div`, zero scratch) on AMD RX 7900 XTX!

Whenever ANY target hits `E = 0` at `M > standing_lb` (a genuine live Nov-2026 Brouwer record!):
  1. Bit-exact CPU replay verifies `exact_raw_energy == 0`, exact weight `w`, zero duplicates, exact `n`.
  2. Dual-CCX Ring-2 certifies the new record in `SilVM-0` (`C99 == Rust: OK`, `axiom_mask=0x0000`, `caps=0`)!
  3. Saves the exact Brouwer-format binary `.txt` witness AND immediately climbs `M + 1 -> M + 2 -> ...`!
"""

from __future__ import annotations

import json
import random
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

import gpu_runtime as GR  # noqa: E402
from certify_novel_targets import _build_and_dual_verify, assemble_code_lb_checker  # noqa: E402
from run_brouwer_pt import exact_raw_energy, rand_cw_py  # noqa: E402

PASS3_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")
HSACO_PATH = PASS3_DIR.joinpath("hsaco", "nt_brouwer_cw_tabu.hsaco")
SEED_CACHE = PASS3_DIR.joinpath("brouwer_seeds")
REC_DIR = PASS3_DIR.joinpath("brouwer_world_records")
OUT_JSON = PASS3_DIR.joinpath("brouwer_cw_tabu_results.json")

MAX_M = 384


def _apply_perm(cw: int, perm: Sequence[int], n: int) -> int:
    """Apply coordinate permutation `perm` (bit i moves to bit perm[i]) to n-bit integer cw."""
    out = 0
    for i in range(n):
        if (cw >> i) & 1:
            out |= 1 << perm[i]
    return out


def _parse_cycle_perm(line: str, n: int) -> List[int]:
    """Parse permutation in disjoint cycle notation like '(0,1,3)(4,15,11)' -> perm array of length n."""
    perm = list(range(n))
    for cyc in re.findall(r"\(([^)]+)\)", line):
        nums = [int(x) for x in re.findall(r"\d+", cyc)]
        if len(nums) >= 2:
            for idx in range(len(nums)):
                perm[nums[idx]] = nums[(idx + 1) % len(nums)]
    return perm


def _str_to_cw(s: str) -> int:
    # Bit 0 = leftmost or rightmost? In Brouwer codes, bit-order doesn't change Hamming distance,
    # EXCEPT when applying cycle notation (0..n-1)! In Brouwer's `$EXEC orbit`, position 0 is
    # the LEFTMOST character of the binary string!
    cw = 0
    for idx, ch in enumerate(s):
        if ch == "1":
            cw |= 1 << idx
    return cw


def _cw_to_str(cw: int, n: int) -> str:
    return "".join("1" if ((cw >> i) & 1) else "0" for i in range(n))


def fetch_and_expand_brouwer_seed(href: str, n: int, d: int, w: int, expected_m: int) -> Optional[List[int]]:
    """Download Brouwer's live champion code and expand `$EXEC cycle` / `$EXEC orbit` / raw strings."""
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
            print(f"  [SeedFetch] {href} failed: {e}", flush=True)
            return None

    lines = [ln.strip() for ln in txt.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    if not lines:
        return None

    cws: List[int] = []
    if lines[0].startswith("$EXEC"):
        cmd = lines[0].lower()
        bin_lines = [ln for ln in lines[1:] if re.fullmatch(r"[01]+", ln) and len(ln) == n]
        perm_lines = [ln for ln in lines[1:] if "(" in ln and ")" in ln]
        if "cycle" in cmd:
            # Cyclic shift on all n coordinates (or n-1 if specified)
            L = n
            m_l = re.search(r"cycle\s+(\d+)", cmd)
            if m_l:
                L = int(m_l.group(1))
            perm = [(i + 1) % L if i < L else i for i in range(n)]
            seen = set()
            for bl in bin_lines:
                cur = _str_to_cw(bl)
                while cur not in seen:
                    seen.add(cur)
                    cur = _apply_perm(cur, perm, n)
            cws = sorted(seen)
        elif "orbit" in cmd:
            perms = [_parse_cycle_perm(pl, n) for pl in perm_lines]
            seen = set()
            queue = [_str_to_cw(bl) for bl in bin_lines]
            for x in queue:
                seen.add(x)
            while queue:
                u = queue.pop()
                for p in perms:
                    v = _apply_perm(u, p, n)
                    if v not in seen:
                        seen.add(v)
                        queue.append(v)
            cws = sorted(seen)
        else:
            print(f"  [SeedFetch] Unsupported $EXEC '{lines[0]}' in {href}", flush=True)
            return None
    else:
        # Raw binary strings (possibly hex/H-compressed? Check!)
        bin_lines = [ln for ln in lines if re.fullmatch(r"[01]+", ln) and len(ln) == n]
        if bin_lines:
            cws = sorted({_str_to_cw(bl) for bl in bin_lines})
        else:
            # Some files list 1-based/0-based support indices or hex; try support-index lines
            print(f"  [SeedFetch] Non-binary format in {href}: {lines[0][:50]}", flush=True)
            return None

    # Exact verification of expanded Brouwer seed!
    try:
        e_chk, msg = exact_raw_energy(cws, n, d, w)
    except Exception as ex:
        print(f"  [SeedVerify] {href} invalid ({ex})", flush=True)
        return None
    if e_chk != 0:
        print(f"  [SeedVerify] {href} has E={e_chk} ({msg}), skipping", flush=True)
        return None
    print(f"  [SeedOK] {href} -> verified EXACT E=0 seed M={len(cws)} (table={expected_m})", flush=True)
    return cws


def pick_best_append_cw(seed_code: Sequence[int], n: int, d: int, w: int, rng: GR.SplitMix64, trials: int = 2000) -> int:
    """Pick a weight-w word not in seed_code minimizing conflicts with seed_code."""
    s_set = set(seed_code)
    best_cw = 0
    best_score = 999999
    for _ in range(trials):
        cand = rand_cw_py(rng, n, w)
        if cand in s_set:
            continue
        sc = 0
        for u in seed_code:
            dist = (cand ^ u).bit_count()
            if dist < d:
                sc += 16 + (d - dist)
        if sc < best_score:
            best_score = sc
            best_cw = cand
            if sc == 0:
                break
    return best_cw


def run_tabu_cw_target(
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
    batches: int = 60,
    iters_per_batch: int = 4000,
    seed: int = 2026112501,
) -> Dict[str, Any]:
    """Run 4,096-warp Steepest-Descent Bit-Swap Tabu on RX 7900 XTX for A(n, d, w) >= target_m!"""
    assert target_m <= MAX_M
    t0_ns = time.perf_counter_ns()
    init_codes = bytearray(num_warps * MAX_M * 4)
    init_E = bytearray(num_warps * 4)
    init_rngs = bytearray(num_warps * 8)

    # Pre-find a handful of smart low-conflict appended words so seeded warps start at tiny E = 1..5!
    base_rng = GR.SplitMix64(seed ^ 0xA5A5A5A55A5A5A5A)
    smart_appends: List[int] = []
    if seed_code is not None and len(seed_code) < target_m:
        for _ in range(32):
            smart_appends.append(pick_best_append_cw(seed_code, n, d, w, base_rng, trials=800))

    for wid in range(num_warps):
        rv = GR.sg3_rng_u64(seed, 0, 909, wid)
        struct.pack_into("<Q", init_rngs, wid * 8, rv)
        struct.pack_into("<I", init_E, wid * 4, 999_999)
        rng = GR.SplitMix64(rv ^ 0x1122334455667788)

        # 80% seeded (if available) with diverse kicks 0..8, 20% completely fresh random!
        if seed_code is not None and (wid % 5) != 4:
            words = list(seed_code[:target_m])
            if len(words) < target_m and smart_appends:
                words.append(smart_appends[wid % len(smart_appends)])
            while len(words) < target_m:
                cand = rand_cw_py(rng, n, w)
                if cand not in words:
                    words.append(cand)
            # Apply 0..8 random bit-swap kicks to break symmetry of the seed!
            n_kicks = (wid >> 2) % 9
            for _ in range(n_kicks):
                ki = int(rng.next_u64() % target_m)
                cw = words[ki]
                ones = [b for b in range(n) if (cw >> b) & 1]
                zeros = [b for b in range(n) if not ((cw >> b) & 1)]
                b1 = ones[int(rng.next_u64() % len(ones))]
                b0 = zeros[int(rng.next_u64() % len(zeros))]
                words[ki] = cw ^ (1 << b1) ^ (1 << b0)
        else:
            words = []
            seen_w = set()
            while len(words) < target_m:
                cand = rand_cw_py(rng, n, w)
                if cand not in seen_w:
                    seen_w.add(cand)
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
    global_best_code: List[int] = []
    total_gpu_ns = 0

    try:
        for b in range(batches):
            dec = runner.launch(
                "nt_brouwer_cw_tabu_step",
                total_threads=num_warps * 32,
                args=[
                    d_best_codes,
                    d_best_E,
                    d_cur_codes,
                    d_cur_E,
                    d_rng_states,
                    d_stalls,
                    d_elite,
                    GR.u32(global_best_E),
                    GR.u32(target_m),
                    GR.u32(n),
                    GR.u32(d),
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
            for wi, ev in enumerate(es):
                if ev < top_e:
                    top_e = ev
                    top_wid = wi

            if top_e < global_best_E:
                all_raw = runner.download_bytes(d_best_codes, num_warps * MAX_M * 4)
                off = top_wid * MAX_M * 4
                cand = list(struct.unpack_from(f"<{target_m}I", all_raw, off))
                cpu_e, msg = exact_raw_energy(cand, n, d, w)
                if cpu_e != top_e:
                    raise RuntimeError(f"EXACT_REPLAY_MISMATCH {name} b={b}: gpu={top_e} != cpu={cpu_e} ({msg})")
                global_best_E = cpu_e
                global_best_code = cand
                elite_buf = bytearray(MAX_M * 4)
                for j, cw in enumerate(cand):
                    struct.pack_into("<I", elite_buf, j * 4, cw)
                runner.free(d_elite)
                d_elite = runner.upload_bytes(bytes(elite_buf))
                print(
                    f"  [TABU {name} M={target_m}] batch {b+1}/{batches}: NEW_GPU_BEST raw_E={cpu_e} "
                    f"(standing {standing_lb}..{standing_ub}, gpu_ms={total_gpu_ns // 1_000_000})",
                    flush=True,
                )
                if cpu_e == 0:
                    break
    finally:
        for ptr in (d_best_codes, d_best_E, d_cur_codes, d_cur_E, d_rng_states, d_stalls, d_elite):
            runner.free(ptr)

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    status = "WORLD_RECORD_E0" if (global_best_E == 0 and target_m > standing_lb) else (
        "EXACT_E0" if global_best_E == 0 else f"NEAR_MISS_E{global_best_E}"
    )
    print(
        f"[DONE TABU {name} M={target_m}] raw_E={global_best_E} (standing={standing_lb}..{standing_ub}) -> {status} "
        f"| gpu_ms={total_gpu_ns // 1_000_000} | wall_ms={wall_ms}",
        flush=True,
    )
    return {
        "name": name,
        "n": n,
        "d": d,
        "w": w,
        "target_m": target_m,
        "standing_lb": standing_lb,
        "standing_ub": standing_ub,
        "final_raw_E": global_best_E,
        "status": status,
        "gpu_ms": total_gpu_ns // 1_000_000,
        "wall_ms": wall_ms,
        "codewords_hex": [f"0x{cw:08x}" for cw in global_best_code],
    }


def main() -> int:
    PASS3_DIR.mkdir(parents=True, exist_ok=True)
    REC_DIR.mkdir(parents=True, exist_ok=True)
    prog_code = assemble_code_lb_checker()

    # Load live Nov-25-2026 parsed Brouwer targets!
    live = json.loads(PASS3_DIR.joinpath("brouwer_andw_live.json").read_text(encoding="utf-8"))
    by_ndw = {(e["n"], e["d"], e["w"]): e for e in live["all"]}

    # Priority live Nov-25-2026 hit list: OLD greedy (`g`), OLD cyclic (`c`), OLD Nurmela (`Nu`), huge gaps!
    hit_list = [
        (32, 14, 15),  # 96 g - 277 (OLD GREEDY!! x2.88 gap!)
        (29, 10, 9),   # 168 g - 523 (OLD GREEDY!! x3.11 gap!)
        (23, 10, 10),  # 54 - 116 (OLD, x2.15)
        (24, 10, 10),  # 72 c - 170 (OLD cyclic, x2.36)
        (25, 10, 10),  # 100 c - 262 (OLD cyclic, x2.62)
        (26, 10, 10),  # 130 c - 397 (OLD cyclic, x3.05)
        (25, 10, 11),  # 125 c - 379 (OLD cyclic, x3.03)
        (26, 10, 11),  # 168 c - 565 (OLD cyclic, x3.36)
        (28, 12, 11),  # 65 Nu - 147 (1995 Nurmela, x2.26)
        (29, 12, 11),  # 87 c - 197 (OLD cyclic, x2.26)
        (31, 14, 14),  # 66 c - 167 (OLD cyclic, x2.53)
        (31, 14, 15),  # 72 c - 183 (OLD cyclic, x2.54)
        (32, 14, 13),  # 70 c - 183 (OLD cyclic, x2.61)
        (27, 12, 12),  # 82 - 139 (OLD, x1.70)
        (23, 10, 9),   # 45 c - 78 (OLD cyclic, x1.73)
        (24, 10, 9),   # 56 c - 116 (OLD cyclic, x2.07)
        (31, 12, 9),   # 50 c - 94 (OLD cyclic, x1.88)
        (32, 12, 9),   # 60 c - 110 (OLD cyclic, x1.83)
        (26, 10, 9),   # 91 Nu - 213 (1995 Nurmela, x2.34)
        (27, 10, 10),  # 162 Nu - 555 (1995 Nurmela, x3.43)
    ]

    print("=== Step 1: Fetching & Verifying Live Nov-25-2026 Brouwer Champion Seeds ===", flush=True)
    prepared: List[Tuple[Dict[str, Any], Optional[List[int]]]] = []
    for key in hit_list:
        e = by_ndw.get(key)
        if not e:
            print(f"  [Skip] {key} not in live open table", flush=True)
            continue
        seed_c = fetch_and_expand_brouwer_seed(e["href"], e["n"], e["d"], e["w"], e["lb"]) if e.get("href") else None
        # Only attack if seed verified OR we try cold+seed
        prepared.append((e, seed_c))

    results: List[Dict[str, Any]] = []
    records: List[Dict[str, Any]] = []

    print("\n=== Step 2: Unleashing 4,096-Warp RX 7900 XTX Steepest-Descent Bit-Swap Tabu (Slot 0) ===", flush=True)
    with GR.GpuSlotLease(
        who="nt-brouwer-cw-tabu-s0",
        what="Pass-3 Live Nov-2026 Brouwer A(n,d,w) World-Record Hunt (4096-warp Steepest-Descent Tabu)",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        try:
            print(f"GPU: {runner.device_name} | warps=4096 | kernel=nt_brouwer_cw_tabu_step", flush=True)
            for idx, (e, seed_c) in enumerate(prepared):
                n, d, w, lb, ub = e["n"], e["d"], e["w"], e["lb"], e["ub"]
                # Adjust iters_per_batch so each target runs ~10-18s (~40 batches x 3000 iters = 120K sweeps x 4096 warps!)
                iters = 3500 if lb <= 100 else (2200 if lb <= 150 else 1500)
                cur_seed = seed_c
                cur_m = lb + 1
                while cur_m <= ub and cur_m <= MAX_M:
                    tname = f"A_{n}_{d}_{w}_M{cur_m}"
                    r = run_tabu_cw_target(
                        runner,
                        name=tname,
                        n=n,
                        d=d,
                        w=w,
                        target_m=cur_m,
                        standing_lb=lb,
                        standing_ub=ub,
                        seed_code=cur_seed,
                        num_warps=4096,
                        batches=35,
                        iters_per_batch=iters,
                        seed=2026112500 + idx * 1009 + cur_m * 37,
                    )
                    results.append(r)
                    if r["final_raw_E"] == 0:
                        # GENUINE LIVE WORLD RECORD HIT!! Dual-CCX certify IMMEDIATELY!
                        hit_cws = [int(h, 16) for h in r["codewords_hex"]]
                        e_chk, msg = exact_raw_energy(hit_cws, n, d, w)
                        assert e_chk == 0, f"CRITICAL REPLAY ERROR: {msg}"
                        assert len(set(hit_cws)) == cur_m
                        inp = [0x434F444556333031, n, d, w, cur_m] + hit_cws
                        gas = max(400_000, cur_m * cur_m * 100 + cur_m * 400)
                        slab_fp = REC_DIR.joinpath(f"WORLD_RECORD_A_{n}_{d}_{w}_M{cur_m}.slab")
                        cert = _build_and_dual_verify(
                            prog_code, inp, 4, gas, f"world_record_A_{n}_{d}_{w}_ge_{cur_m}", slab_fp
                        )
                        txt_fp = REC_DIR.joinpath(f"a{n}.{d}.{w}.{cur_m}.txt")
                        txt_fp.write_text("\n".join(_cw_to_str(cw, n) for cw in hit_cws) + "\n", encoding="ascii")
                        rec = {
                            "n": n, "d": d, "w": w,
                            "old_standing_lb": lb, "standing_ub": ub,
                            "new_certified_lb": cur_m, "gain": cur_m - lb,
                            "txt_path": str(txt_fp), "cert": cert,
                        }
                        records.append(rec)
                        print(
                            f"\n  *** [DUAL-CCX WORLD RECORD CERTIFIED!] A({n},{d},{w}) >= {cur_m} "
                            f"(BEATS LIVE NOV-25-2026 BROUWER LB {lb} by +{cur_m - lb}!) | "
                            f"C99==Rust: {cert['verify_line']} ***\n",
                            flush=True,
                        )
                        OUT_JSON.write_text(json.dumps({"records": records, "results": results}, indent=2), encoding="utf-8")
                        # Keep climbing M+1 from our new record!
                        cur_seed = hit_cws
                        cur_m += 1
                    else:
                        break
                OUT_JSON.write_text(json.dumps({"records": records, "results": results}, indent=2), encoding="utf-8")
        finally:
            runner.close()

    print(f"\nDONE! Total live Brouwer world records certified: {len(records)} -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
