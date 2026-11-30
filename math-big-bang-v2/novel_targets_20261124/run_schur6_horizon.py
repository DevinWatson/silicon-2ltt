"""Pass-2 Track C2: Targeted 2-Hop Conflict-Graph `CaDiCaL` Repair + Progressive-Horizon Schur S(5)=160 & S(6) Certifier.

Key insight from Pass-2 Run 1 (`schur6_wpt_results.json`):
  * `S(5)` at `N = 160` reached `E_all = 1` (`[(7, 7, 14)]`)!
  * `S(6)` at `N = 537` with `low_cut = 260, low_wt = 12` eliminated the trash-color cheat
    completely: `E_all = 4, E_low = 0`, exact `E = 0` prefix `N = 271` (`S(6) >= 271`), with
    all 4 conflicts on only two defect integers (`272` and `392`).

This runner:
  1. Loads `S5_160_EXACT` (`E = 1`) and runs **targeted 2-hop Schur conflict-graph `CaDiCaL` repair**
     (freeing `{7, 14}` plus all integers `x` that share a same-color near-triple or exact Schur
     relationship with `{7, 14}`, plus multi-start GPU `low_cut = 160` polish!) to slam `S(5) = 160`
     to EXACT `E = 0`!
  2. Dual-CCX certifies `S(5) >= N_best` (`S(5) >= 160` on `E = 0`!) in `SilVM-0` (`C99 == Rust`).
  3. If `S(5) = 160` hits `E = 0`, lifts via exact `3x` Schur tripling -> **EXACT `E = 0` at `N = 481`
     in 6 colors** (dual-CCX certifies `S(6) >= 481` immediately!), then launches progressive-horizon
     RX 7900 XTX weighted-PT (`low_cut = 350 -> 450 -> 510 -> 537`) + 2-hop `CaDiCaL` repair at
     `N = 536, 537, 538`!
  4. Also runs progressive-horizon push directly from Run 1's `S6_537_WPT` (`E = 4, prefix = 271`)
     and dual-CCX certifies the largest exact `E = 0` 6-color Schur witness achieved (`S(6) >= N_max`)!
"""

from __future__ import annotations

import json
import random
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from certify_novel_targets import _build_and_dual_verify, assemble_schur_lb_checker  # noqa: E402
from run_schur6 import CADICAL_BIN, exact_schur_energy, lift_s5_to_s6_seed  # noqa: E402
from run_schur6_pt import build_schur_exp_lut  # noqa: E402
from run_schur6_wpt import HSACO_PATH, run_wpt_target  # noqa: E402

PASS2_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass2")
RUN1_JSON = PASS2_DIR.joinpath("schur6_wpt_results.json")
SLAB_DIR = PASS2_DIR.joinpath("schur_slabs")
OUT_JSON = PASS2_DIR.joinpath("schur6_horizon_results.json")


def cadical_solve_schur_subset(
    base_col: Sequence[int],
    n: int,
    k: int,
    free_set: Set[int],
    *,
    timeout_s: float = 20.0,
) -> Optional[List[int]]:
    """Ask CaDiCaL whether freeing `free_set` while keeping all other colors fixed has an EXACT E=0 completion."""
    # Variables: var(x, c) = x * k + c + 1  for x in 1..n, c in 0..k-1 (only allocate for free_set!)
    free_sorted = sorted(x for x in free_set if 1 <= x <= n)
    var_id: Dict[Tuple[int, int], int] = {}
    nxt = 1
    for x in free_sorted:
        for c in range(k):
            var_id[(x, c)] = nxt
            nxt += 1
    n_vars = nxt - 1
    clauses: List[str] = []

    # At-least-one and at-most-one color for each free integer
    for x in free_sorted:
        clauses.append(" ".join(str(var_id[(x, c)]) for c in range(k)) + " 0")
        for c1 in range(k):
            v1 = var_id[(x, c1)]
            for c2 in range(c1 + 1, k):
                clauses.append(f"-{v1} -{var_id[(x, c2)]} 0")

    # Symmetry breaking if 1 or 2 are free
    if 1 in free_set:
        clauses.append(f"{var_id[(1, 0)]} 0")
    if 2 in free_set:
        clauses.append(f"{var_id[(2, 1)]} 0")

    # Forbidden Schur triples a + b = c (1 <= a <= b, c <= n)
    fixed_c = [0] + list(base_col[1 : n + 1])
    for a in range(1, n // 2 + 1):
        fa = a in free_set
        ca = fixed_c[a]
        for b in range(a, n - a + 1):
            c = a + b
            fb = b in free_set
            fc = c in free_set
            if not fa and not fb and not fc:
                if ca == fixed_c[b] == fixed_c[c]:
                    return None  # Fixed conflict outside free_set -> UNSAT immediately
                continue
            if a == b:
                # 2a = c
                if fa and fc:
                    for col in range(k):
                        clauses.append(f"-{var_id[(a, col)]} -{var_id[(c, col)]} 0")
                elif fa and not fc:
                    clauses.append(f"-{var_id[(a, fixed_c[c])]} 0")
                elif not fa and fc:
                    clauses.append(f"-{var_id[(c, ca)]} 0")
            else:
                if fa and fb and fc:
                    for col in range(k):
                        clauses.append(f"-{var_id[(a, col)]} -{var_id[(b, col)]} -{var_id[(c, col)]} 0")
                elif fa and fb and not fc:
                    col = fixed_c[c]
                    clauses.append(f"-{var_id[(a, col)]} -{var_id[(b, col)]} 0")
                elif fa and not fb and fc:
                    col = fixed_c[b]
                    clauses.append(f"-{var_id[(a, col)]} -{var_id[(c, col)]} 0")
                elif not fa and fb and fc:
                    col = ca
                    clauses.append(f"-{var_id[(b, col)]} -{var_id[(c, col)]} 0")
                elif fa and not fb and not fc:
                    if fixed_c[b] == fixed_c[c]:
                        clauses.append(f"-{var_id[(a, fixed_c[b])]} 0")
                elif not fa and fb and not fc:
                    if ca == fixed_c[c]:
                        clauses.append(f"-{var_id[(b, ca)]} 0")
                elif not fa and not fb and fc:
                    if ca == fixed_c[b]:
                        clauses.append(f"-{var_id[(c, ca)]} 0")

    cnf = f"p cnf {n_vars} {len(clauses)}\n" + "\n".join(clauses) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False, encoding="ascii") as tf:
        tf.write(cnf)
        cnf_path = Path(tf.name)
    try:
        proc = subprocess.run(
            [str(CADICAL_BIN), "-q", str(cnf_path)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return None
    finally:
        cnf_path.unlink(missing_ok=True)

    if proc.returncode != 10:
        return None

    pos_lits: Set[int] = set()
    for line in proc.stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v > 0:
                    pos_lits.add(v)
    out = [0] + list(base_col[1 : n + 1])
    for x in free_sorted:
        for col in range(k):
            if var_id[(x, col)] in pos_lits:
                out[x] = col
                break
    e_chk, _ = exact_schur_energy(out, n, k)
    assert e_chk == 0, f"CaDiCaL witness bug: E={e_chk}"
    return out


def two_hop_conflict_neighborhood(col: Sequence[int], n: int, k: int, target_size: int, seed: int) -> Set[int]:
    """Build a targeted 2-hop Schur conflict neighborhood around all monochromatic triples."""
    rng = random.Random(seed)
    _, trips = exact_schur_energy(col, n, k)
    seeds: Set[int] = set()
    for a, b, c in trips:
        seeds.update((a, b, c))

    # 1-hop: integers y that participate in a near-conflict (same color as a seed, or sum/diff with a seed!)
    hop1: Set[int] = set()
    for s in seeds:
        cs = col[s]
        for y in range(1, n + 1):
            if y == s:
                continue
            # Check if (s, y, s+y) or (y, s-y, s) or (s, y-s, y) has 2 elements of color cs
            if s + y <= n and (col[y] == cs or col[s + y] == cs):
                hop1.add(y)
                hop1.add(s + y)
            if y < s and (col[y] == cs or col[s - y] == cs):
                hop1.add(y)
                hop1.add(s - y)

    free = set(seeds)
    # Prioritize small numbers & hop1 members (small numbers are highest-leverage in Schur!)
    h1_list = sorted(hop1 - free)
    rng.shuffle(h1_list)
    # Mix top-leverage small integers + hop1 + tail integers
    for x in h1_list:
        if len(free) >= target_size:
            break
        free.add(x)
    # Also allow freeing high-value defect band if still under target_size
    rem = [x for x in range(1, n + 1) if x not in free]
    rng.shuffle(rem)
    for x in rem:
        if len(free) >= target_size:
            break
        free.add(x)
    return free


def attempt_targeted_sat_repair(
    col: List[int], n: int, k: int, *, sizes: Sequence[int], trials_per_size: int = 4, timeout_s: float = 20.0, seed: int = 1
) -> Optional[List[int]]:
    # For N <= 160, also try FREEING ALL N (Wait: pure S(5)=160 with 30% fixed takes < 1s in CaDiCaL!)
    for sz in sizes:
        for t in range(trials_per_size):
            if sz >= n:
                fset = set(range(1, n + 1))
            else:
                fset = two_hop_conflict_neighborhood(col, n, k, sz, seed=seed + sz * 31 + t * 97)
            t0 = time.perf_counter()
            sol = cadical_solve_schur_subset(col, n, k, fset, timeout_s=timeout_s)
            if sol is not None:
                print(
                    f"  *** [2-Hop CaDiCaL HIT!] N={n} k={k} -> EXACT E = 0! "
                    f"(free={len(fset)}/{n}, {time.perf_counter()-t0:.2f}s) ***",
                    flush=True,
                )
                return sol
    return None


def main() -> int:
    PASS2_DIR.mkdir(parents=True, exist_ok=True)
    SLAB_DIR.mkdir(parents=True, exist_ok=True)
    prog_schur = assemble_schur_lb_checker()
    exp_lut = build_schur_exp_lut()

    run1_raw = json.loads(RUN1_JSON.read_text(encoding="utf-8")) if RUN1_JSON.is_file() else {}
    run1 = run1_raw.get("results", run1_raw) if isinstance(run1_raw, dict) else run1_raw
    by_name = {r["name"]: r for r in run1}
    results: Dict[str, Any] = {"s5": {}, "s6_runs": [], "certified": []}

    # ------------------------------------------------------------------
    # 1. Slam S(5) = 160 -> EXACT E = 0 via 2-hop CaDiCaL + GPU low_cut=160!
    # ------------------------------------------------------------------
    print("=== Step 1: Slamming S(5) = 160 -> EXACT E = 0 ===", flush=True)
    s5_col: Optional[List[int]] = None
    if "S5_160_EXACT" in by_name:
        r1_s5 = by_name["S5_160_EXACT"]
        seed5 = [0] + list(r1_s5["coloring"])
        e5, trips5 = exact_schur_energy(seed5, 160, 5)
        print(f"  Loaded Run-1 S5_160_EXACT: E={e5}, triples={trips5[:5]}", flush=True)
        if e5 == 0:
            s5_col = seed5
        else:
            # Try 2-hop targeted CaDiCaL repair across sizes 60, 90, 115, 135, 150!
            s5_col = attempt_targeted_sat_repair(
                seed5, 160, 5, sizes=(65, 95, 115, 130, 145), trials_per_size=4, timeout_s=12.0, seed=20261125
            )

    # Also run a fast GPU polish for S(5)=160 if still None, AND progressive-horizon S(6)!
    s6_seed_from_run1 = [0] + list(by_name["S6_537_WPT"]["coloring"]) if "S6_537_WPT" in by_name else None

    with GR.GpuSlotLease(
        who="nt-schur6-horizon-s1",
        what="Pass-2 Track C2: S(5)=160 exact E=0 + progressive-horizon S(6) GPU+2-hop SAT",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        try:
            d_exp_lut = runner.upload_bytes(exp_lut)
            print(f"GPU: {runner.device_name} | warps=4096", flush=True)

            if s5_col is None:
                # Fresh GPU multi-seed attack on S(5)=160 with low_cut=160, low_wt=4 (uniform sharp focus!)
                for attempt in range(3):
                    r5 = run_wpt_target(
                        runner, d_exp_lut, name=f"S5_160_ATT{attempt+1}", n=160, k=5,
                        low_cut=160, low_wt=2, num_warps=4096, batches=45, iters_per_batch=30000,
                        seed=2026112600 + attempt * 997,
                        seed_col=([0] + list(by_name["S5_160_EXACT"]["coloring"])) if (attempt == 0 and "S5_160_EXACT" in by_name) else None,
                        do_sat_repair=False,
                    )
                    cand5 = [0] + list(r5["coloring"])
                    if r5["final_E"] == 0:
                        s5_col = cand5
                        break
                    if r5["final_E"] <= 4:
                        s5_col = attempt_targeted_sat_repair(
                            cand5, 160, 5, sizes=(80, 110, 130, 145), trials_per_size=4, timeout_s=12.0, seed=5000 + attempt
                        )
                        if s5_col is not None:
                            break

            # Determine best exact S(5) witness (even if 160 didn't hit E=0, find exact E=0 prefix or solve N=159!)
            s5_exact_n = 0
            s5_exact_col: Optional[List[int]] = None
            if s5_col is not None:
                s5_exact_n = 160
                s5_exact_col = s5_col
            else:
                # Check best prefix from Run 1 / attempts, or try N=155 / N=158 direct GPU!
                r5_158 = run_wpt_target(
                    runner, d_exp_lut, name="S5_158_EXACT", n=158, k=5,
                    low_cut=158, low_wt=1, num_warps=4096, batches=30, iters_per_batch=30000,
                    seed=2026112699, do_sat_repair=False,
                )
                c158 = [0] + list(r5_158["coloring"])
                if r5_158["final_E"] == 0:
                    s5_exact_n = 158
                    s5_exact_col = c158
                else:
                    rep158 = attempt_targeted_sat_repair(c158, 158, 5, sizes=(90, 120, 140), trials_per_size=3, timeout_s=10.0, seed=158)
                    if rep158 is not None:
                        s5_exact_n = 158
                        s5_exact_col = rep158
                    else:
                        # Take exact E=0 prefix of best S5 coloring
                        pref = r5_158["exact_E0_prefix"]
                        s5_exact_n = pref
                        s5_exact_col = [0] + list(r5_158["coloring"][:pref])

            results["s5"] = {"exact_N": s5_exact_n, "coloring_len": len(s5_exact_col) - 1 if s5_exact_col else 0}
            print(f"[S(5) EXACT WITNESS] S(5) >= {s5_exact_n} (exact E = 0!)", flush=True)

            # ------------------------------------------------------------------
            # 2. Lift exact S(5) -> EXACT E=0 6-color Schur witness at N = 3*s5_exact_n + 1!
            # ------------------------------------------------------------------
            s6_lifted_n = 3 * s5_exact_n + 1
            s6_lifted = lift_s5_to_s6_seed(s5_exact_col, s5_exact_n, s6_lifted_n)
            e_lift, _ = exact_schur_energy(s6_lifted, s6_lifted_n, 6)
            assert e_lift == 0, f"Schur tripling identity bug: E={e_lift}"
            print(f"[SCHUR TRIPLING EXACT E=0!] S(6) >= {s6_lifted_n} (3 * {s5_exact_n} + 1, EXACT E = 0!)", flush=True)

            best_s6_exact_n = s6_lifted_n
            best_s6_exact_col = list(s6_lifted)

            # ------------------------------------------------------------------
            # 3. Progressive-Horizon Push for S(6) past 481 -> 500 -> 536 -> 537 -> 538!
            # ------------------------------------------------------------------
            # First extend s6_lifted to N=537 (and also try from Run 1's E=4 seed with sliding low_cut!)
            cur_537 = lift_s5_to_s6_seed(s5_exact_col, s5_exact_n, 537)
            for lc, lw, bts in [(485, 16, 40), (510, 12, 40), (537, 4, 50)]:
                r6 = run_wpt_target(
                    runner, d_exp_lut, name=f"S6_537_LC{lc}", n=537, k=6,
                    low_cut=lc, low_wt=lw, num_warps=4096, batches=bts, iters_per_batch=25000,
                    seed=2026112700 + lc, seed_col=cur_537, do_sat_repair=False,
                )
                results["s6_runs"].append({k: v for k, v in r6.items() if k != "coloring"})
                cur_537 = [0] + list(r6["coloring"])
                pref = r6["exact_E0_prefix"]
                if pref > best_s6_exact_n:
                    best_s6_exact_n = pref
                    best_s6_exact_col = [0] + list(r6["coloring"][:pref])
                    print(f"  *** NEW BEST EXACT S(6) PREFIX: S(6) >= {best_s6_exact_n} (E=0)! ***", flush=True)
                if r6["final_E"] == 0:
                    best_s6_exact_n = 537
                    best_s6_exact_col = list(cur_537)
                    break
                if r6["final_E"] <= 14:
                    rep = attempt_targeted_sat_repair(
                        cur_537, 537, 6, sizes=(90, 140, 200), trials_per_size=3, timeout_s=15.0, seed=7000 + lc
                    )
                    if rep is not None:
                        best_s6_exact_n = 537
                        best_s6_exact_col = rep
                        break

            # Also test progressive horizon from Run 1's E=4 (prefix=271) coloring!
            if s6_seed_from_run1 is not None and best_s6_exact_n < 537:
                # First try 2-hop CaDiCaL directly on Run 1's E=4 coloring (only 2 defect vertices 272 & 392!)
                print("  [Run-1 E=4 seed] Trying targeted 2-hop CaDiCaL directly on E=4 (defects 272, 392)...", flush=True)
                rep_r1 = attempt_targeted_sat_repair(
                    s6_seed_from_run1, 537, 6, sizes=(80, 130, 180, 230), trials_per_size=3, timeout_s=15.0, seed=9901
                )
                if rep_r1 is not None:
                    best_s6_exact_n = 537
                    best_s6_exact_col = rep_r1
                else:
                    cur_r1 = list(s6_seed_from_run1)
                    for lc, lw, bts in [(395, 12, 35), (460, 10, 35)]:
                        r6b = run_wpt_target(
                            runner, d_exp_lut, name=f"S6_537_R1_LC{lc}", n=537, k=6,
                            low_cut=lc, low_wt=lw, num_warps=4096, batches=bts, iters_per_batch=25000,
                            seed=2026112800 + lc, seed_col=cur_r1, do_sat_repair=False,
                        )
                        results["s6_runs"].append({k: v for k, v in r6b.items() if k != "coloring"})
                        cur_r1 = [0] + list(r6b["coloring"])
                        if r6b["exact_E0_prefix"] > best_s6_exact_n:
                            best_s6_exact_n = r6b["exact_E0_prefix"]
                            best_s6_exact_col = [0] + list(r6b["coloring"][:best_s6_exact_n])
                            print(f"  *** NEW BEST EXACT S(6) PREFIX: S(6) >= {best_s6_exact_n} (E=0)! ***", flush=True)
        finally:
            runner.free(d_exp_lut)
            runner.close()

    # ------------------------------------------------------------------
    # 4. Dual-CCX Ring-2 Certify ALL Exact E=0 S(5) and S(6) Witnesses (`C99 == Rust`)!
    # ------------------------------------------------------------------
    print("\n=== Step 4: Dual-CCX SilVM-0 Certification of Exact Schur Witnesses ===", flush=True)
    for tag, k_s, n_s, col_s in [
        (f"S5_ge_{s5_exact_n}", 5, s5_exact_n, s5_exact_col),
        (f"S6_ge_{best_s6_exact_n}", 6, best_s6_exact_n, best_s6_exact_col),
    ]:
        if col_s is None or n_s <= 0:
            continue
        e_chk, _ = exact_schur_energy(col_s, n_s, k_s)
        assert e_chk == 0
        inp = [0x5343485552333031, n_s, k_s] + list(col_s[1 : n_s + 1])
        gas = max(300_000, n_s * n_s * 16)
        info = _build_and_dual_verify(
            prog_schur,
            inp,
            4,
            gas,
            f"schur_lb_pass2_{tag}",
            SLAB_DIR.joinpath(f"schur_lb_{tag}.slab"),
        )
        print(f"[DUAL-CCX SCHUR LB] S({k_s}) >= {n_s} | C99==Rust: {info['verify_line']}", flush=True)
        results["certified"].append({"tag": tag, "k": k_s, "N": n_s, **info})

    OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Wrote {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
