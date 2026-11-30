"""Pass-4 Track A (Final Exact Closers): Prove `T5_08 == 3/8`, `T5_09 == 1/16`, AND check `T5_06 == 15/128` at N=5/N=6!

1. Runs Clarabel analytic-center exact facial reduction (`tol = 1e-9` — fast & clean!) on:
     * `T5_08_s12223 == 3/8`   (iterated C_3, ~65 sharp graphs!)
     * `T5_09_s12223 == 1/16`  (iterated C_3, ~65 sharp graphs!)
   with full `.zcert` persistence + dual C99/Rust `ZCERT256` verification (and 64-bit `SilVM-0` if <= 60 bits).
2. Tests whether `T5_06_s11233 == 15/128` (quasirandom Q) ALREADY proves at `N = 5` (12 tournaments!) or
   `N = 6` (56 tournaments!) — which cuts the exact algebraic identity from 455 equations down to <= 55
   equations (instant exact zero-slack SOS!!).
"""

from __future__ import annotations

import itertools
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

import clarabel
import numpy as np
import scipy.sparse as sp

sys.set_int_max_str_digits(500_000)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.joinpath("pass3")))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from nt_flag7_clarabel import SQRT2, build_primal_clarabel_system  # noqa: E402
from nt_flag7_prover import assemble_q_accum_flag_checker, load_flag_tables_bin  # noqa: E402
from nt_tourn7_clarabel import canon_tourn, compute_tourn_induced_density, enum_tournaments, extract_sub_tourn, mask_to_out  # noqa: E402
from prove_all_exact_tourn5_clarabel import SLAB_DIR, TABLES_BIN, prove_exact_via_clarabel  # noqa: E402
from prove_exact_tourn5_zeroslack import PASS4_DIR  # noqa: E402


def check_t506_small_n(hm: int, N: int) -> Tuple[float, Dict[str, Any]]:
    """Build exact small-N (N=5 or N=6) tournament flag algebra tables in Python and check Clarabel opt for T5_06!"""
    t0 = time.perf_counter()
    graphs = enum_tournaments(N)
    num_g = len(graphs)
    g_outs = [mask_to_out(N, gm) for gm in graphs]

    # Exact h_num[g] / C(N, 5)
    out_h = mask_to_out(5, hm)
    iso_h = set()
    for p in itertools.permutations(range(5)):
        iso_h.add(extract_sub_tourn(out_h, p))
    combs5 = list(itertools.combinations(range(N), 5))
    h_num = [sum(1 for sub in combs5 if extract_sub_tourn(g_outs[g], sub) in iso_h) for g in range(num_g)]
    h_den = len(combs5)

    # Enumerate types tau of size t where 2*k - t <= N (for N=5: (t=1,k=3),(t=3,k=4); for N=6: (t=0,k=3),(t=2,k=4),(t=4,k=5))
    tk_pairs = [(t, (N + t) // 2) for t in range(N) if (N + t) % 2 == 0 and (N + t) // 2 >= t + 1 and (N + t) // 2 <= N - 1]
    blocks = []
    for t, k in tk_pairs:
        types = [0] if t <= 1 else enum_tournaments(t)
        for tau in types:
            tau_out = mask_to_out(t, tau) if t > 0 else []
            # Enumerate all labeled flags on k vertices whose first t vertices induce tau (mod automorphisms of last k-t vertices)
            flag_map: Dict[int, int] = {}
            flags: List[int] = []
            # Canonicalize a k-tournament with first t vertices fixed
            rem_perms = list(itertools.permutations(range(t, k)))
            e_all = k * (k - 1) // 2
            e_t = t * (t - 1) // 2
            # Generate all extensions of tau on k vertices
            for ext in range(1 << (e_all - e_t)):
                fm = tau | (ext << e_t)
                fout = mask_to_out(k, fm)
                best = 1 << 30
                for rp in rem_perms:
                    vp = tuple(range(t)) + rp
                    cm = extract_sub_tourn(fout, vp)
                    if cm < best:
                        best = cm
                if best not in flag_map:
                    flag_map[best] = len(flags)
                    flags.append(best)
            m = len(flags)
            # Compute P_{b, g}[a, b] = average over all ordered t-tuples inducing tau and disjoint (k-t)-subsets
            # Total ordered placements: P(N, t) * C(N-t, k-t) * C(N-k, k-t)
            denom = math.perm(N, t) * math.comb(N - t, k - t) * math.comb(N - k, k - t)
            g_entries: List[Dict[Tuple[int, int], int]] = [{} for _ in range(num_g)]
            all_v = set(range(N))
            t_perms = list(itertools.permutations(range(N), t))
            for g in range(num_g):
                gout = g_outs[g]
                d_g = g_entries[g]
                for tp in t_perms:
                    if t >= 2 and extract_sub_tourn(gout, tp) != tau:
                        continue
                    rem = sorted(all_v - set(tp))
                    for s1 in itertools.combinations(rem, k - t):
                        v1 = tp + s1
                        f1_out = mask_to_out(k, extract_sub_tourn(gout, v1))
                        c1 = min(extract_sub_tourn(f1_out, tuple(range(t)) + rp) for rp in rem_perms)
                        a = flag_map[c1]
                        rem2 = [x for x in rem if x not in s1]
                        for s2 in itertools.combinations(rem2, k - t):
                            v2 = tp + s2
                            f2_out = mask_to_out(k, extract_sub_tourn(gout, v2))
                            c2 = min(extract_sub_tourn(f2_out, tuple(range(t)) + rp) for rp in rem_perms)
                            b = flag_map[c2]
                            d_g[(a, b)] = d_g.get((a, b), 0) + 1
            blocks.append({"t": t, "k": k, "tau": tau, "m": m, "denom": denom, "entries": g_entries})

    # Solve primal Clarabel!
    rows, cols, vals = [], [], []
    rows.append(np.zeros(num_g, dtype=np.int32))
    cols.append(np.arange(num_g, dtype=np.int32))
    vals.append(np.ones(num_g, dtype=np.float64))
    rows.append(np.arange(1, 1 + num_g, dtype=np.int32))
    cols.append(np.arange(num_g, dtype=np.int32))
    vals.append(np.full(num_g, -1.0, dtype=np.float64))
    cur = 1 + num_g
    blk_offs = []
    for blk in blocks:
        m = blk["m"]
        denom = float(blk["denom"])
        blk_offs.append(cur)
        r_l, c_l, v_l = [], [], []
        for g in range(num_g):
            for (a, b), cnt in blk["entries"][g].items():
                ii, jj = (a, b) if a <= b else (b, a)
                tri = (jj * (jj + 1)) // 2 + ii
                sc = 1.0 if ii == jj else (1.0 / SQRT2)
                r_l.append(cur + tri)
                c_l.append(g)
                v_l.append(-(cnt / denom) * sc)
        if r_l:
            rows.append(np.array(r_l, dtype=np.int32))
            cols.append(np.array(c_l, dtype=np.int32))
            vals.append(np.array(v_l, dtype=np.float64))
        cur += m * (m + 1) // 2
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(cur, num_g))
    A.sum_duplicates()
    b_vec = np.zeros(cur, dtype=np.float64)
    b_vec[0] = 1.0
    cones = [clarabel.ZeroConeT(1), clarabel.NonnegativeConeT(num_g)] + [clarabel.PSDTriangleConeT(blk["m"]) for blk in blocks]
    q = -(np.array(h_num, dtype=np.float64) / float(h_den))
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-10
    settings.tol_gap_rel = 1e-10
    settings.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(sp.csc_matrix((num_g, num_g)), q, A, b_vec, cones, settings).solve()
    opt = float(sol.z[0])
    print(f"  [Small-N check T5_06 at N={N}] |G|={num_g} blocks={[b['m'] for b in blocks]} opt={opt:.12f} (15/128={15/128:.12f}, diff={opt - 15/128:+.2e}) in {time.perf_counter()-t0:.2f}s", flush=True)
    return opt, {"N": N, "num_g": num_g, "graphs": graphs, "h_num": h_num, "h_den": h_den, "blocks": blocks, "sol": sol, "blk_offs": blk_offs}


def main() -> int:
    t5 = enum_tournaments(5)

    print("=== Step 1: Testing T5_06_s11233 == 15/128 at N=5 and N=6 ===", flush=True)
    opt5, _ = check_t506_small_n(t5[6], 5)
    opt6, _ = check_t506_small_n(t5[6], 6)

    print("\n=== Step 2: Clarabel Analytic-Center Exact Zero-Slack Prover on T5_08 == 3/8 & T5_09 == 1/16 ===", flush=True)
    SLAB_DIR.mkdir(parents=True, exist_ok=True)
    tbl = load_flag_tables_bin(TABLES_BIN)
    sys_data = build_primal_clarabel_system(tbl)
    prog_qacc = assemble_q_accum_flag_checker()

    results = []
    for name, hm, target_val in [
        ("T5_08_s12223", t5[8], Fraction(3, 8)),
        ("T5_09_s12223", t5[9], Fraction(1, 16)),
    ]:
        rec = prove_exact_via_clarabel(sys_data, name, hm, target_val, prog_qacc)
        results.append(rec)

    out_fp = PASS4_DIR.joinpath("exact_t508_t509_t506_check.json")
    out_fp.write_text(json.dumps({"t506_opt_N5": opt5, "t506_opt_N6": opt6, "results": results}, indent=2), encoding="utf-8")
    print(f"\nDONE -> {out_fp}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
