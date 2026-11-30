"""Pure-Silicon Zero-Float Brouwer Code Hunter (`nt_brouwer_codes.hsaco` + CaDiCaL MIS Polish).

Targets live-verified open Brouwer A(n, d) and A(n, d, w) entries on RX 7900 XTX (gfx1100),
holds a shared slot via `gpu_runtime.GpuSlotLease`, logs to `ai-council/GPU-BOARD.md`,
and independently verifies every champion code in pure integers on CPU.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402

HSACO_PATH = Path(r"E:\math-big-bang-v2\novel_targets_20261124\hsaco\nt_brouwer_codes.hsaco")
OUT_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124")
CADICAL_BIN = Path(r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.36.0\bin\cadical.exe")

MAX_M = 512
MASK64 = 0xFFFFFFFFFFFFFFFF


def exact_verify_code(code: Sequence[int], n: int, d: int, w: int) -> Tuple[bool, str]:
    """Independent pure-integer verifier for binary code A(n, d) or A(n, d, w)."""
    mask_n = (1 << n) - 1
    seen: Set[int] = set()
    for idx, cw in enumerate(code):
        if cw < 0 or (cw & ~mask_n) != 0:
            return (False, f"codeword[{idx}]={cw} out of {n}-bit range")
        if w > 0 and cw.bit_count() != w:
            return (False, f"codeword[{idx}]={cw:#x} weight {cw.bit_count()} != {w}")
        if cw in seen:
            return (False, f"duplicate codeword {cw:#x} at idx={idx}")
        seen.add(cw)
    m = len(code)
    for i in range(m):
        ci = code[i]
        for j in range(i + 1, m):
            dist = (ci ^ code[j]).bit_count()
            if dist < d:
                return (False, f"pair ({i},{j}) dist={dist} < {d}")
    return (True, f"VERIFIED_EXACT(n={n},d={d},w={w},M={m})")


def _rotl_n(x: int, r: int, n: int, mask_n: int) -> int:
    r = r % n
    if r == 0:
        return x & mask_n
    return ((x << r) | (x >> (n - r))) & mask_n


def build_cyclic_orbit_seed(n: int, d: int, w: int, seed: int, max_trials: int = 8000) -> List[int]:
    """Pack compatible full Z_n cyclic orbits on CPU to produce a structured high-density seed."""
    mask_n = (1 << n) - 1
    rng = GR.SplitMix64(seed)
    code: List[int] = []
    if w == 0:
        code.append(0)
    orbits_tried = 0
    while orbits_tried < max_trials and len(code) < MAX_M:
        orbits_tried += 1
        if w > 0:
            # Uniform exact weight-w word
            x = 0
            avail = list(range(n))
            for _ in range(w):
                idx = rng.next_u64() % len(avail)
                b = avail.pop(idx)
                x |= 1 << b
        else:
            r = rng.next_u64()
            x = int(r & mask_n)
            if x.bit_count() & 1:
                x ^= 1 << (int((r >> 32) % n))
            if x.bit_count() < d:
                continue
        # Generate full Z_n cyclic orbit of x
        orb: List[int] = []
        seen_o: Set[int] = set()
        for sh in range(n):
            rx = _rotl_n(x, sh, n, mask_n)
            if rx not in seen_o:
                seen_o.add(rx)
                orb.append(rx)
        if len(code) + len(orb) > MAX_M:
            continue
        # Check internal orbit distance
        ok = True
        for i in range(len(orb)):
            oi = orb[i]
            for j in range(i + 1, len(orb)):
                if (oi ^ orb[j]).bit_count() < d:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        # Check distance against existing code
        for oi in orb:
            for cj in code:
                if (oi ^ cj).bit_count() < d:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            code.extend(orb)
    return code


def build_greedy_lex_seed(n: int, d: int, w: int, seed: int, trials: int = 4000) -> List[int]:
    """Fast randomized greedy packing seed."""
    mask_n = (1 << n) - 1
    rng = GR.SplitMix64(seed)
    code: List[int] = [0] if w == 0 else []
    for _ in range(trials):
        if len(code) >= MAX_M:
            break
        if w > 0:
            x = 0
            avail = list(range(n))
            for _ in range(w):
                idx = rng.next_u64() % len(avail)
                x |= 1 << avail.pop(idx)
        else:
            r = rng.next_u64()
            x = int(r & mask_n)
            if x.bit_count() & 1:
                x ^= 1 << (int((r >> 32) % n))
        ok = True
        for cj in code:
            if (x ^ cj).bit_count() < d:
                ok = False
                break
        if ok:
            code.append(x)
    return code


def _seq_counter_at_least_k(
    vars_list: Sequence[int],
    k: int,
    next_var: int,
    clauses: List[List[int]],
) -> int:
    """Sinz sequential counter encoding `sum(vars_list) >= k` (via `sum(~v) <= n - k`)."""
    n_v = len(vars_list)
    max_false = n_v - k
    if max_false < 0:
        clauses.append([])
        return next_var
    if max_false == 0:
        for v in vars_list:
            clauses.append([v])
        return next_var
    if k <= 0:
        return next_var
    # Encode at-most-max_false on literals `l_i = -vars_list[i]`
    lits = [-v for v in vars_list]
    r = max_false
    # s[i][j] for i in 0..n_v-2, j in 0..r-1
    s: List[List[int]] = []
    for _ in range(n_v - 1):
        row = list(range(next_var, next_var + r))
        next_var += r
        s.append(row)
    # Base: l_0 -> s[0][0]
    clauses.append([-lits[0], s[0][0]])
    for j in range(1, r):
        clauses.append([-s[0][j]])
    for i in range(1, n_v - 1):
        clauses.append([-lits[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, r):
            clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-lits[i], -s[i - 1][r - 1]])
    clauses.append([-lits[n_v - 1], -s[n_v - 2][r - 1]])
    return next_var


def cadical_local_mis_polish(
    code: List[int],
    n: int,
    d: int,
    w: int,
    *,
    rounds: int = 12,
    sample_cands: int = 80000,
    timeout_s: int = 15,
    seed: int = 20261124,
) -> Tuple[List[int], int]:
    """Use CaDiCaL 2.1.2 to search for exact k-out / (k+1)-in improvements on a valid code."""
    if not CADICAL_BIN.is_file():
        return (list(code), 0)
    cur = list(code)
    mask_n = (1 << n) - 1
    rng = GR.SplitMix64(seed)
    gains = 0

    for rd in range(rounds):
        m = len(cur)
        cur_set = set(cur)
        # Collect external words having <= 2 conflicts against `cur`
        # For each external word, track which indices of `cur` it conflicts with
        ext_by_conf: Dict[int, List[int]] = {}
        # Generate structured + random neighbors of cur
        for t in range(sample_cands):
            r = rng.next_u64()
            src = cur[int(r % m)]
            if w > 0:
                swaps = 1 + int((r >> 32) & 1)
                x = src
                for _ in range(swaps):
                    ones = [b for b in range(n) if (x >> b) & 1]
                    zeros = [b for b in range(n) if not ((x >> b) & 1)]
                    rr = rng.next_u64()
                    b1 = ones[int(rr % len(ones))]
                    b0 = zeros[int((rr >> 32) % len(zeros))]
                    x ^= (1 << b1) | (1 << b0)
            else:
                mode = t & 3
                if mode == 0:
                    b1 = int(rng.next_u64() % n)
                    b2 = int(rng.next_u64() % (n - 1))
                    if b2 >= b1:
                        b2 += 1
                    x = src ^ (1 << b1) ^ (1 << b2)
                elif mode == 1:
                    ia = int(rng.next_u64() % m)
                    ib = int(rng.next_u64() % m)
                    ic = int(rng.next_u64() % m)
                    x = (cur[ia] ^ cur[ib] ^ cur[ic]) & mask_n
                elif mode == 2:
                    x = _rotl_n(src, 1 + int(rng.next_u64() % (n - 1)), n, mask_n)
                else:
                    rr = rng.next_u64()
                    x = int(rr & mask_n)
                    if x.bit_count() & 1:
                        x ^= 1 << int((rr >> 32) % n)
            if x in cur_set or x in ext_by_conf:
                continue
            hits: List[int] = []
            for j, cj in enumerate(cur):
                if (x ^ cj).bit_count() < d:
                    hits.append(j)
                    if len(hits) > 2:
                        break
            if len(hits) == 0:
                cur.append(x)
                cur_set.add(x)
                gains += 1
                break
            if len(hits) <= 2:
                ext_by_conf[x] = hits
        if len(cur) > m:
            continue
        if not ext_by_conf:
            continue

        # Score each existing codeword by how many <=2-conflict externals hit it
        deg = [0] * m
        for hits in ext_by_conf.values():
            for h in hits:
                deg[h] += 1
        # Pick top-K hottest existing codewords as active free set F
        k_free = min(14, m)
        ranked = sorted(range(m), key=lambda idx: deg[idx], reverse=True)
        # Rotate window slightly across rounds
        shift = (rd * 3) % max(1, m - k_free + 1)
        active_idx = set(ranked[: max(4, k_free // 2)])
        for idx in ranked[shift:]:
            if len(active_idx) >= k_free:
                break
            active_idx.add(idx)
        active_list = sorted(active_idx)
        frozen = [cur[j] for j in range(m) if j not in active_idx]

        # External candidates compatible with ALL frozen codewords
        compat_ext = [
            x for x, hits in ext_by_conf.items()
            if all(h in active_idx for h in hits)
        ]
        # Limit external pool size for fast SAT solve
        if len(compat_ext) > 120:
            compat_ext = compat_ext[:120]
        if len(compat_ext) < 2:
            continue

        pool = [cur[j] for j in active_list] + compat_ext
        p_len = len(pool)
        target_k = len(active_list) + 1

        clauses: List[List[int]] = []
        # Pairwise conflict clauses
        for i in range(p_len):
            pi = pool[i]
            for j in range(i + 1, p_len):
                if (pi ^ pool[j]).bit_count() < d:
                    clauses.append([-(i + 1), -(j + 1)])
        next_var = _seq_counter_at_least_k(list(range(1, p_len + 1)), target_k, p_len + 1, clauses)

        with tempfile.TemporaryDirectory(prefix="nt_code_sat_") as td:
            cnf_path = Path(td).joinpath("mis.cnf")
            lines = [f"p cnf {next_var - 1} {len(clauses)}\n"]
            for cl in clauses:
                lines.append(" ".join(str(lit) for lit in cl) + " 0\n")
            cnf_path.write_text("".join(lines), encoding="ascii")
            res = subprocess.run(
                [str(CADICAL_BIN), "-q", str(cnf_path)],
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
            if res.returncode == 10:  # SAT!
                chosen: List[int] = []
                for line in res.stdout.splitlines():
                    if line.startswith("v "):
                        for tok in line.split()[1:]:
                            v = int(tok)
                            if 1 <= v <= p_len:
                                chosen.append(pool[v - 1])
                new_code = frozen + chosen
                ok, _ = exact_verify_code(new_code, n, d, w)
                if ok and len(new_code) > len(cur):
                    gains += len(new_code) - len(cur)
                    cur = new_code
    return (cur, gains)


def run_single_target(
    runner: GR.HipModuleRunner,
    *,
    name: str,
    n: int,
    d: int,
    w: int,
    standing_lb: int,
    standing_ub: int,
    num_warps: int,
    batches: int,
    iters_per_batch: int,
    seed: int,
    do_sat_polish: bool = True,
) -> Dict[str, Any]:
    """Run GPU multi-warp search + exact CPU verification + CaDiCaL polish on one target."""
    t0_ns = time.perf_counter_ns()

    # Prepare initial states: 25% cyclic-orbit seeds, 25% greedy seeds, 50% fresh
    init_codes = bytearray(num_warps * MAX_M * 4)
    init_sizes = bytearray(num_warps * 4)
    init_rngs = bytearray(num_warps * 8)

    # Prebuild 8 diverse cyclic seeds + 8 greedy seeds
    cyc_seeds = [build_cyclic_orbit_seed(n, d, w, seed + 1000 + k, max_trials=4000) for k in range(8)]
    grd_seeds = [build_greedy_lex_seed(n, d, w, seed + 2000 + k, trials=2500) for k in range(8)]
    best_seed_code: List[int] = max(cyc_seeds + grd_seeds, key=len)
    seed_best_m = len(best_seed_code)

    for wid in range(num_warps):
        rng_val = GR.sg3_rng_u64(seed, 0, 101, wid)
        struct.pack_into("<Q", init_rngs, wid * 8, rng_val)
        if (wid & 3) == 0:
            sc = cyc_seeds[(wid >> 2) & 7]
        elif (wid & 3) == 1:
            sc = grd_seeds[(wid >> 2) & 7]
        else:
            sc = []
        struct.pack_into("<I", init_sizes, wid * 4, len(sc))
        off = wid * MAX_M * 4
        for j, cw in enumerate(sc):
            struct.pack_into("<I", init_codes, off + j * 4, cw)

    elite_buf = bytearray(MAX_M * 4)
    for j, cw in enumerate(best_seed_code):
        struct.pack_into("<I", elite_buf, j * 4, cw)

    d_best_codes = runner.upload_bytes(bytes(init_codes))
    d_best_sizes = runner.upload_bytes(bytes(init_sizes))
    d_cur_codes = runner.upload_bytes(bytes(init_codes))
    d_cur_sizes = runner.upload_bytes(bytes(init_sizes))
    d_rng_states = runner.upload_bytes(bytes(init_rngs))
    d_stalls = runner.zeros(num_warps * 4)
    d_elite_code = runner.upload_bytes(bytes(elite_buf))

    global_best_code: List[int] = list(best_seed_code)
    global_best_m = len(global_best_code)
    total_gpu_ns = 0

    try:
        for b in range(batches):
            dec = runner.launch(
                "nt_brouwer_step",
                total_threads=num_warps * 32,
                args=[
                    d_best_codes,
                    d_best_sizes,
                    d_cur_codes,
                    d_cur_sizes,
                    d_rng_states,
                    d_stalls,
                    d_elite_code,
                    GR.u32(global_best_m),
                    GR.u32(n),
                    GR.u32(d),
                    GR.u32(w),
                    GR.u32(iters_per_batch),
                    GR.u32(b),
                ],
                block_x=32,
            )
            total_gpu_ns += dec.elapsed_ns

            # Read warp best sizes and update global elite
            sz_raw = runner.download_bytes(d_best_sizes, num_warps * 4)
            sizes = struct.unpack(f"<{num_warps}I", sz_raw)
            top_wid = 0
            top_m = sizes[0]
            for wid_i, m_val in enumerate(sizes):
                if m_val > top_m:
                    top_m = m_val
                    top_wid = wid_i

            if top_m > global_best_m:
                # Download winning warp's code and immediately exact-verify on CPU
                all_raw = runner.download_bytes(d_best_codes, num_warps * MAX_M * 4)
                off = top_wid * MAX_M * 4
                cand_code = list(struct.unpack_from(f"<{top_m}I", all_raw, off))
                ok, msg = exact_verify_code(cand_code, n, d, w)
                if not ok:
                    raise RuntimeError(f"EXACT_REPLAY_MISMATCH on {name} batch {b}: {msg}")
                global_best_code = cand_code
                global_best_m = top_m
                # Upload new elite to GPU
                eb = bytearray(MAX_M * 4)
                for j, cw in enumerate(global_best_code):
                    struct.pack_into("<I", eb, j * 4, cw)
                runner.free(d_elite_code)
                d_elite_code = runner.upload_bytes(bytes(eb))
                print(
                    f"  [{name}] batch {b+1}/{batches}: NEW_GPU_BEST M={global_best_m} "
                    f"(standing {standing_lb}..{standing_ub}, seed={seed_best_m}, "
                    f"gpu_ms={total_gpu_ns // 1_000_000})",
                    flush=True,
                )
    finally:
        runner.free_all()

    gpu_best_m = global_best_m
    sat_gains = 0
    if do_sat_polish and global_best_m > 0:
        polished, sat_gains = cadical_local_mis_polish(
            global_best_code, n, d, w, rounds=10, sample_cands=60000, timeout_s=10, seed=seed + 99
        )
        if len(polished) > global_best_m:
            global_best_code = polished
            global_best_m = len(polished)

    ok_final, msg_final = exact_verify_code(global_best_code, n, d, w)
    if not ok_final:
        raise RuntimeError(f"FINAL_VERIFY_FAIL on {name}: {msg_final}")

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    beats_record = global_best_m > standing_lb
    matches_record = global_best_m == standing_lb
    status = "NEW_WORLD_RECORD" if beats_record else ("MATCHED_RECORD" if matches_record else "BELOW_RECORD")
    print(
        f"[DONE {name}] M={global_best_m} (gpu={gpu_best_m}, sat=+{sat_gains}, "
        f"standing={standing_lb}..{standing_ub}) -> {status} | {msg_final} | {elapsed_ms} ms",
        flush=True,
    )
    return {
        "name": name,
        "n": n,
        "d": d,
        "w": w,
        "standing_lb": standing_lb,
        "standing_ub": standing_ub,
        "seed_best_m": seed_best_m,
        "gpu_best_m": gpu_best_m,
        "sat_gains": sat_gains,
        "final_m": global_best_m,
        "status": status,
        "verify_msg": msg_final,
        "total_gpu_ms": total_gpu_ns // 1_000_000,
        "wall_ms": elapsed_ms,
        "codewords_hex": [f"0x{cw:07x}" for cw in sorted(global_best_code)],
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--warps", type=int, default=2048)
    ap.add_argument("--batches", type=int, default=12)
    ap.add_argument("--iters", type=int, default=6000)
    ap.add_argument("--seed", type=int, default=2026112401)
    ap.add_argument("--out", type=Path, default=OUT_DIR.joinpath("brouwer_results.json"))
    args = ap.parse_args()

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    results: List[Dict[str, Any]] = []

    # Calibration targets (exact theorems) + live-verified Nov 2026 open Brouwer targets
    targets = [
        # Calibration (fast)
        ("CAL_A_12_6",    12,  6, 0,  24,  24, 512,  2, 2000, False),
        ("CAL_A_16_8",    16,  8, 0,  32,  32, 512,  2, 2000, False),
        # Live-verified open Brouwer A(n, d) & A(n, d, w) targets
        ("A_21_10",       21, 10, 0,  42,  47, args.warps, args.batches, args.iters, True),
        ("A_22_10",       22, 10, 0,  64,  84, args.warps, args.batches, args.iters, True),
        ("A_23_10",       23, 10, 0,  84, 150, args.warps, args.batches, args.iters, True),
        ("A_24_10",       24, 10, 0, 136, 268, args.warps, args.batches, args.iters, True),
        ("A_25_12",       25, 12, 0,  52,  55, args.warps, args.batches, args.iters, True),
        ("A_26_12",       26, 12, 0,  65,  96, args.warps, args.batches, args.iters, True),
        ("A_23_10_9",     23, 10, 9,  45,  78, args.warps, args.batches, args.iters, True),
        ("A_24_10_9",     24, 10, 9,  56, 116, args.warps, args.batches, args.iters, True),
        ("A_22_8_9",      22,  8, 9, 292, 440, args.warps, args.batches, args.iters, True),
    ]

    with GR.GpuSlotLease(
        who="nt-brouwer-codes-s0",
        what="Novel-target Brouwer A(n,d) & A(n,d,w) zero-FP GPU + CaDiCaL MIS hunt",
        evidence=str(args.out),
    ):
        runner = GR.HipModuleRunner(
            hsaco_path=HSACO_PATH,
            sync_hard_stop_ns=60_000_000_000,  # AGENTS.md 2026-10-31 16:28: 200ms cap removed
        )
        try:
            print(f"GPU: {runner.device_name} (HIP runtime {runner.runtime_ver})", flush=True)
            for idx, (name, n, d, w, lb, ub, nw, nb, ni, do_sat) in enumerate(targets):
                r = run_single_target(
                    runner,
                    name=name,
                    n=n,
                    d=d,
                    w=w,
                    standing_lb=lb,
                    standing_ub=ub,
                    num_warps=nw,
                    batches=nb,
                    iters_per_batch=ni,
                    seed=args.seed + idx * 10007,
                    do_sat_polish=do_sat,
                )
                results.append(r)
        finally:
            runner.close()

    summary = {
        "schema": "nt_brouwer_codes_v1",
        "hsaco_path": str(HSACO_PATH),
        "results": results,
    }
    args.out.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"Wrote {args.out}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
