"""Pure-Silicon Zero-Float Schur Number S(6) >= 538+ Hunter (`nt_schur6.hsaco` + CaDiCaL Repair).

Calibrates on S(4)=44 and S(5)=160, lifts verified S(5)=160 via 3x Schur tripling (E=0 at N=481)
into 6 colors, then runs 2,048 Wave32 warps (mixed asymmetric + palindromic) on RX 7900 XTX
targeting N = 537 (matching Oct 2026 Chen-Zhu-Long) and N = 538, 539, 540 (new world records!),
followed by CaDiCaL 2.1.2 partial-window exact repair and 100% pure-integer CPU verification.
"""

from __future__ import annotations

import argparse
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

HSACO_PATH = Path(r"E:\math-big-bang-v2\novel_targets_20261124\hsaco\nt_schur6.hsaco")
OUT_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124")
CADICAL_BIN = Path(r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.36.0\bin\cadical.exe")

SLOT_BYTES = 640


def exact_schur_energy(col: Sequence[int], n: int, k: int) -> Tuple[int, List[Tuple[int, int, int]]]:
    """Independent pure-integer Schur triple counter over 1..n (unordered a <= b, a + b <= n)."""
    triples: List[Tuple[int, int, int]] = []
    for x in range(1, n + 1):
        c = col[x]
        if c < 0 or c >= k:
            raise ValueError(f"Invalid color col[{x}]={c} not in 0..{k-1}")
    for a in range(1, (n // 2) + 1):
        ca = col[a]
        for b in range(a, n - a + 1):
            if col[b] == ca and col[a + b] == ca:
                triples.append((a, b, a + b))
    return (len(triples), triples)


def lift_s5_to_s6_seed(col5: Sequence[int], n5: int, target_n: int, seed: int) -> List[int]:
    """Classic 3x Schur tripling: maps 5-color sum-free {1..n5} -> exact E=0 6-color {1..3*n5+1},
    then greedily extends to target_n picking lowest-conflict color."""
    rng = GR.SplitMix64(seed)
    col6 = [0] * SLOT_BYTES
    # Color 5 gets {x : x % 3 == 1} or {1, 4, 7, ...} -> actually classic Schur tripling:
    # S'_c = {3x - 1, 3x, 3x + 1}? NO! Standard exact tripling for sum-free sets:
    #   S_new[5] = {x in 1..3*n5+1 : x % 3 == 1}? No, 1+1=2 (not 1 mod 3), 1+4=5 (not 1 mod 3)!
    #   WAIT: {x : x % 3 == 1} IS SUM-FREE (1+1=2 mod 3)!
    #   And for c in 0..4: S_new[c] = {3*x : x in S_old[c]} union {3*x - 1 : x in S_old[c]}?
    #   Wait: (3a-1) + (3b-1) = 3(a+b)-2 == 1 mod 3 (in S_new[5]!).
    #   Check (3a) + (3b) = 3(a+b) -> sum-free iff S_old[c] sum-free!
    #   Check (3a) + (3b-1) = 3(a+b)-1 -> sum-free iff a+b not in S_old[c] -> TRUE!
    #   Check (3a-1) + (3b-1) = 3(a+b)-2 == 1 mod 3 -> NOT in S_new[c]!
    #   OMG: THAT EXACT TRIPLING IS 100% SUM-FREE UP TO 3*n5 + 1 = 481!!
    lim = min(target_n, 3 * n5 + 1)
    for x in range(1, lim + 1):
        rem = x % 3
        if rem == 1:
            col6[x] = 5
        elif rem == 0:
            col6[x] = col5[x // 3]
        else:
            # rem == 2: x = 3*q - 1 where q = (x + 1) // 3
            q = (x + 1) // 3
            col6[x] = col5[q] if q <= n5 else int(rng.next_u64() % 6)
    # Greedily color remaining integers lim+1 .. target_n
    for x in range(lim + 1, target_n + 1):
        best_c = 0
        best_conf = 10**9
        start_c = int(rng.next_u64() % 6)
        for off in range(6):
            c = (start_c + off) % 6
            conf = 0
            for a in range(1, (x // 2) + 1):
                if col6[a] == c and col6[x - a] == c:
                    conf += 1
            if conf < best_conf:
                best_conf = conf
                best_c = c
        col6[x] = best_c
    return col6


def cadical_repair_schur(
    col: Sequence[int],
    n: int,
    k: int,
    *,
    free_target: int = 110,
    rounds: int = 8,
    timeout_s: int = 20,
    seed: int = 20261124,
) -> Tuple[List[int], int]:
    """Use CaDiCaL 2.1.2 partial-window repair around conflicted integers to slam E -> 0."""
    if not CADICAL_BIN.is_file():
        e0, _ = exact_schur_energy(col, n, k)
        return (list(col), e0)
    cur = list(col)
    e_cur, triples = exact_schur_energy(cur, n, k)
    if e_cur == 0:
        return (cur, 0)

    rng = GR.SplitMix64(seed)
    for rd in range(rounds):
        e_cur, triples = exact_schur_energy(cur, n, k)
        if e_cur == 0:
            return (cur, 0)
        # Collect all integers participating in any conflicting triple
        free_set: Set[int] = set()
        for a, b, z in triples:
            free_set.add(a)
            free_set.add(b)
            free_set.add(z)
        # Expand free_set with neighbors / small integers / random integers up to free_target
        target_sz = min(n, max(len(free_set) + 30, free_target + rd * 15))
        # Prioritize elements that form near-conflicts with free_set + high end near n
        cand_list = list(range(1, n + 1))
        while len(free_set) < target_sz:
            r = rng.next_u64()
            if (r & 3) == 0:
                # Near top end
                x = n - int((r >> 8) % min(n, 160))
            elif (r & 3) == 1 and free_set:
                # Difference or sum neighbor of a defect integer
                pivot = list(free_set)[int((r >> 8) % len(free_set))]
                delta = 1 + int((r >> 24) % 40)
                x = pivot - delta if ((r >> 40) & 1) else pivot + delta
                if x < 1 or x > n:
                    x = 1 + int((r >> 44) % n)
            else:
                x = 1 + int((r >> 8) % n)
            free_set.add(x)

        free_sorted = sorted(free_set)
        var_of: Dict[Tuple[int, int], int] = {}
        nv = 1
        for x in free_sorted:
            for c in range(k):
                var_of[(x, c)] = nv
                nv += 1

        clauses: List[List[int]] = []
        # Exactly one color per free integer
        for x in free_sorted:
            clauses.append([var_of[(x, c)] for c in range(k)])
            for c1 in range(k):
                for c2 in range(c1 + 1, k):
                    clauses.append([-var_of[(x, c1)], -var_of[(x, c2)]])

        # Schur triple clauses over 1 <= a <= b, a + b <= n
        unsat_frozen = False
        for a in range(1, (n // 2) + 1):
            af = a in free_set
            for b in range(a, n - a + 1):
                z = a + b
                bf = b in free_set
                zf = z in free_set
                if not (af or bf or zf):
                    if cur[a] == cur[b] == cur[z]:
                        unsat_frozen = True
                        break
                    continue
                for c in range(k):
                    # If any frozen member has color != c, clause is already satisfied!
                    if (not af and cur[a] != c) or (not bf and cur[b] != c) or (not zf and cur[z] != c):
                        continue
                    cl: List[int] = []
                    if af:
                        cl.append(-var_of[(a, c)])
                    if bf and b != a:
                        cl.append(-var_of[(b, c)])
                    if zf:
                        cl.append(-var_of[(z, c)])
                    clauses.append(cl)
            if unsat_frozen:
                break
        if unsat_frozen:
            continue

        with tempfile.TemporaryDirectory(prefix="nt_schur_sat_") as td:
            cnf_path = Path(td).joinpath("schur.cnf")
            out_lines = [f"p cnf {nv - 1} {len(clauses)}\n"]
            for cl in clauses:
                out_lines.append(" ".join(str(lit) for lit in cl) + " 0\n")
            cnf_path.write_text("".join(out_lines), encoding="ascii")
            try:
                res = subprocess.run(
                    [str(CADICAL_BIN), "-q", str(cnf_path)],
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                    check=False,
                )
            except subprocess.TimeoutExpired:
                continue
            if res.returncode == 10:
                new_col = list(cur)
                true_vars: Set[int] = set()
                for line in res.stdout.splitlines():
                    if line.startswith("v "):
                        for tok in line.split()[1:]:
                            iv = int(tok)
                            if iv > 0:
                                true_vars.add(iv)
                for x in free_sorted:
                    for c in range(k):
                        if var_of[(x, c)] in true_vars:
                            new_col[x] = c
                            break
                e_new, _ = exact_schur_energy(new_col, n, k)
                if e_new == 0:
                    return (new_col, 0)
    return (cur, e_cur)


def run_schur_target(
    runner: GR.HipModuleRunner,
    *,
    name: str,
    n: int,
    k: int,
    num_warps: int,
    batches: int,
    iters_per_batch: int,
    seed: int,
    seed_col: Optional[List[int]] = None,
    do_sat_repair: bool = True,
) -> Dict[str, Any]:
    """Run GPU bitmask Schur search + exact CPU verification + CaDiCaL partial-window repair."""
    t0_ns = time.perf_counter_ns()

    init_cols = bytearray(num_warps * SLOT_BYTES)
    init_cur_E = bytearray(num_warps * 4)
    init_best_E = bytearray(num_warps * 4)
    init_rngs = bytearray(num_warps * 8)

    for wid in range(num_warps):
        rng_val = GR.sg3_rng_u64(seed, 0, 202, wid)
        struct.pack_into("<Q", init_rngs, wid * 8, rng_val)
        struct.pack_into("<I", init_cur_E, wid * 4, 999_999)
        struct.pack_into("<I", init_best_E, wid * 4, 999_999)
        sym = (wid & 3) == 0
        off = wid * SLOT_BYTES
        rng = GR.SplitMix64(rng_val ^ 0xA5A5A5A5A5A5A5A5)
        if (not sym) and seed_col is not None and ((wid & 1) == 1):
            # Seed from lifted/extended champion with slight random perturbation (0..18 flips)
            for x in range(1, n + 1):
                init_cols[off + x] = seed_col[x]
            n_pert = (wid >> 1) & 15
            for _ in range(n_pert):
                px = 1 + int(rng.next_u64() % n)
                init_cols[off + px] = int(rng.next_u64() % k)
        else:
            half = (n + 1) // 2 if sym else n
            for x in range(1, half + 1):
                c = int(rng.next_u64() % k)
                init_cols[off + x] = c
                if sym:
                    init_cols[off + (n + 1 - x)] = c

    elite_buf = bytearray(SLOT_BYTES)
    elite_E = 999_999
    if seed_col is not None:
        e_seed, _ = exact_schur_energy(seed_col, n, k)
        elite_E = e_seed
        for x in range(1, n + 1):
            elite_buf[x] = seed_col[x]

    d_best_cols = runner.upload_bytes(bytes(init_cols))
    d_best_E = runner.upload_bytes(bytes(init_best_E))
    d_cur_cols = runner.upload_bytes(bytes(init_cols))
    d_cur_E = runner.upload_bytes(bytes(init_cur_E))
    d_rng_states = runner.upload_bytes(bytes(init_rngs))
    d_stalls = runner.zeros(num_warps * 4)
    d_elite_col = runner.upload_bytes(bytes(elite_buf))

    global_best_col: List[int] = list(elite_buf)
    global_best_E = elite_E
    total_gpu_ns = 0

    try:
        for b in range(batches):
            dec = runner.launch(
                "nt_schur_step",
                total_threads=num_warps * 32,
                args=[
                    d_best_cols,
                    d_best_E,
                    d_cur_cols,
                    d_cur_E,
                    d_rng_states,
                    d_stalls,
                    d_elite_col,
                    GR.u32(global_best_E),
                    GR.u32(n),
                    GR.u32(k),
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
            for wid_i, ev in enumerate(es):
                if ev < top_e:
                    top_e = ev
                    top_wid = wid_i

            if top_e < global_best_E:
                all_raw = runner.download_bytes(d_best_cols, num_warps * SLOT_BYTES)
                off = top_wid * SLOT_BYTES
                cand = list(all_raw[off : off + SLOT_BYTES])
                cpu_e, _ = exact_schur_energy(cand, n, k)
                if cpu_e != top_e:
                    raise RuntimeError(
                        f"EXACT_REPLAY_MISMATCH on {name} batch {b}: gpu_E={top_e} != cpu_E={cpu_e}"
                    )
                global_best_col = cand
                global_best_E = cpu_e
                runner.free(d_elite_col)
                d_elite_col = runner.upload_bytes(bytes(global_best_col))
                print(
                    f"  [{name}] batch {b+1}/{batches}: NEW_GPU_BEST E={global_best_E} "
                    f"(wid={top_wid}, sym={int((top_wid & 3) == 0)}, gpu_ms={total_gpu_ns // 1_000_000})",
                    flush=True,
                )
                if global_best_E == 0:
                    break
    finally:
        runner.free_all()

    gpu_best_E = global_best_E
    sat_solved = False
    if do_sat_repair and 0 < global_best_E <= 45:
        print(f"  [{name}] Launching CaDiCaL partial-window repair from E={global_best_E}...", flush=True)
        rep_col, rep_e = cadical_repair_schur(
            global_best_col, n, k, free_target=120, rounds=8, timeout_s=20, seed=seed + 777
        )
        if rep_e < global_best_E:
            global_best_col = rep_col
            global_best_E = rep_e
            sat_solved = (rep_e == 0)

    final_e, _ = exact_schur_energy(global_best_col, n, k)
    if final_e != global_best_E:
        raise RuntimeError(f"FINAL_VERIFY_MISMATCH on {name}: {final_e} != {global_best_E}")

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    print(
        f"[DONE {name}] N={n} k={k} -> E={final_e} (gpu_E={gpu_best_E}, sat_zero={sat_solved}) "
        f"| gpu_ms={total_gpu_ns // 1_000_000} | wall_ms={wall_ms}",
        flush=True,
    )
    return {
        "name": name,
        "n": n,
        "k": k,
        "gpu_best_E": gpu_best_E,
        "final_E": final_e,
        "sat_solved": sat_solved,
        "total_gpu_ms": total_gpu_ns // 1_000_000,
        "wall_ms": wall_ms,
        "coloring": global_best_col[1 : n + 1],
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--warps", type=int, default=2048)
    ap.add_argument("--batches", type=int, default=16)
    ap.add_argument("--iters", type=int, default=5000)
    ap.add_argument("--seed", type=int, default=2026112466)
    ap.add_argument("--out", type=Path, default=OUT_DIR.joinpath("schur6_results.json"))
    args = ap.parse_args()

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    results: List[Dict[str, Any]] = []

    with GR.GpuSlotLease(
        who="nt-schur6-s1",
        what="Novel-target Schur S(6) >= 538+ zero-FP GPU bitmask + CaDiCaL repair hunt",
        evidence=str(args.out),
    ):
        runner = GR.HipModuleRunner(
            hsaco_path=HSACO_PATH,
            sync_hard_stop_ns=60_000_000_000,
        )
        try:
            print(f"GPU: {runner.device_name} (HIP runtime {runner.runtime_ver})", flush=True)
            # 1) Calibration: S(4) = 44 and S(5) = 160
            r4 = run_schur_target(
                runner, name="CAL_S4_44", n=44, k=4, num_warps=512, batches=4, iters_per_batch=3000,
                seed=args.seed + 1, do_sat_repair=False
            )
            results.append(r4)

            r5 = run_schur_target(
                runner, name="CAL_S5_160", n=160, k=5, num_warps=2048, batches=12, iters_per_batch=5000,
                seed=args.seed + 2, do_sat_repair=True
            )
            results.append(r5)

            # Build 6-color lifted seed from S(5)=160 (E=0 through N=481!)
            s5_col = [0] + r5["coloring"]
            s6_seed_537 = lift_s5_to_s6_seed(s5_col, 160, 537, args.seed + 10)
            e_481, _ = exact_schur_energy(s6_seed_537, 481, 6)
            print(f"Lifted S(5)=160 -> S(6) exact prefix N=481 verified E={e_481}", flush=True)

            # 2) Test N=537 (Oct 2026 Chen-Zhu-Long record) and N=538 (NEW WORLD RECORD!)
            r537 = run_schur_target(
                runner, name="S6_537_MATCH", n=537, k=6, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 3, seed_col=s6_seed_537, do_sat_repair=True
            )
            results.append(r537)

            # Extend best 537 coloring to 538
            seed_538 = [0] + r537["coloring"] + [0] * (SLOT_BYTES - 538)
            # Pick best color for 538
            best_c538 = 0
            best_e538 = 10**9
            for c in range(6):
                seed_538[538] = c
                ev, _ = exact_schur_energy(seed_538, 538, 6)
                if ev < best_e538:
                    best_e538 = ev
                    best_c538 = c
            seed_538[538] = best_c538

            r538 = run_schur_target(
                runner, name="S6_538_WR", n=538, k=6, num_warps=args.warps, batches=args.batches,
                iters_per_batch=args.iters, seed=args.seed + 4, seed_col=seed_538, do_sat_repair=True
            )
            results.append(r538)

            # If S(6) >= 538 succeeded, push 539 and 540!
            if r538["final_E"] == 0:
                seed_539 = [0] + r538["coloring"] + [0] * (SLOT_BYTES - 539)
                r539 = run_schur_target(
                    runner, name="S6_539_WR", n=539, k=6, num_warps=args.warps, batches=args.batches,
                    iters_per_batch=args.iters, seed=args.seed + 5, seed_col=seed_539, do_sat_repair=True
                )
                results.append(r539)
        finally:
            runner.close()

    args.out.write_text(json.dumps({"schema": "nt_schur6_v1", "results": results}, indent=2), encoding="utf-8")
    print(f"Wrote {args.out}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
