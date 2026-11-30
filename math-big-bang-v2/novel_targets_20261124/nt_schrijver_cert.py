"""Pass-2 Pure-Silicon Zero-Trust 192-Bit `SilVM-0` Schrijver (2005) 3-Point Terwilliger SDP Certifier.

Proves UNCONDITIONAL universal upper bounds `A(n, d) <= U` for ALL binary codes `C subset {0,1}^n`
of minimum Hamming distance `d`, dual-verified `C99 == Rust` on opposite AMD L3 CCXs
(`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`, ZERO floating-point trust).

Zero-trust `SilVM-0` architecture (`SCHRIJ12`):
  1. Computes Pascal's triangle `C(a, b)` for `0 <= a, b <= n` INSIDE `SilVM-0` (no trusted tables).
  2. Verifies `a_c > 0`, `|w_c[r]| < 2^24` for every PSD cut, accumulates exact signed 128-bit
     `Q^{k, which}[ii, jj] = sum_c a_c * w_c[ii] * w_c[jj]` INSIDE `SilVM-0` (proving `Q >= 0`).
  3. Computes every Schrijver Terwilliger block coefficient `beta^k_{i, j, t}` ON THE FLY inside
     `SilVM-0` from its own Pascal table, and accumulates the exact 192-bit signed dual functional
     `coeff[a, b, c]` over all canonical distance-triple orbits `0 <= a <= b <= c <= n`.
  4. Adds nonnegative exact integer multipliers `mu_r > 0` for elementary pointwise inequalities:
       * kind 0: `y_{(0, d_idx, d_idx)} - y_{(a, b, c)} >= 0` (`d_idx in {a, b, c}` or `a==0, d_idx==0`)
       * kind 1: `y_{(0,0,0)} - y_{(0,a,a)} - y_{(0,b,b)} + y_{(a,b,c)} >= 0` (`(1-I_u)(1-I_v) >= 0`).
  5. Verifies in exact 192-bit signed arithmetic:
       * `D * c_obj[s] + coeff[s] <= 0` for EVERY admissible orbit `s != (0, 0, 0)`,
       * `coeff[(0, 0, 0)] - D * U_int < 0`,
     which implies `|C| <= 1 + coeff[(0,0,0)] / D < U_int + 1`, hence `|C| <= U_int` for ALL codes!

Also certifies Nordstrom-Robinson `A(16, 6) >= 256` to give a third two-sided exact closure
`A(16, 6) = 256` alongside `A(12, 6) = 24` and `A(16, 8) = 32`!
"""

from __future__ import annotations

import json
import math
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from bench import mod_a_lib as L  # noqa: E402
from certify_novel_targets import _build_and_dual_verify, assemble_code_lb_checker  # noqa: E402
from units import silvm_asm as S  # noqa: E402

PASS2_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass2")
SLAB_DIR = PASS2_DIR.joinpath("schrijver_slabs")
OUT_JSON = PASS2_DIR.joinpath("schrijver_results.json")

MASK64 = (1 << 64) - 1
STRIDE = 30
PASCAL_BASE = 64                       # 30 * 30 = 900 words -> [64 .. 963]
Q_BASE = 1024                          # 2 * 15 * 900 * 2 = 54,000 words -> [1024 .. 55023]
COEFF_BASE = 56000                     # 30 * 30 * 30 * 3 = 81,000 words -> [56000 .. 136999]
MEM_WORDS = 138000


def _comb(a: int, b: int) -> int:
    return math.comb(a, b) if 0 <= b <= a else 0


def beta_schrijver(n: int, k: int, i: int, j: int, t: int) -> int:
    s = 0
    for u in range(max(k, t), min(i, j, n - k) + 1):
        term = _comb(u, t) * _comb(n - 2 * k, u - k) * _comb(n - k - u, i - u) * _comb(n - k - u, j - u)
        if (u - t) & 1:
            s -= term
        else:
            s += term
    return s


def is_admissible_dist(val: int, d: int, n: int) -> bool:
    return val == 0 or (d <= val <= n)


def enumerate_admissible_orbits(n: int, d: int) -> List[Tuple[int, int, int]]:
    """Return sorted list of all admissible canonical orbits (a, b, c) with (0,0,0) at index 0."""
    orbits: List[Tuple[int, int, int]] = [(0, 0, 0)]
    for w in range(d, n + 1):
        orbits.append((0, w, w))
    for a in range(d, n + 1):
        for b in range(a, n + 1):
            for c in range(b, n + 1):
                if ((a + b + c) & 1) != 0:
                    continue
                if a + b < c:
                    continue
                if a + b + c > 2 * n:
                    continue
                orbits.append((a, b, c))
    return orbits


def build_schrijver_tables(n: int, d: int) -> Dict[str, Any]:
    """Build exact sparse integer tables for Schrijver (2005) B^{k,1}, B^{k,2} blocks and orbits."""
    orbits = enumerate_admissible_orbits(n, d)
    orb_idx = {o: idx for idx, o in enumerate(orbits)}
    num_y = len(orbits)
    c_obj = [0] * num_y
    c_obj[0] = 1
    for w in range(d, n + 1):
        c_obj[orb_idx[(0, w, w)]] = _comb(n, w)

    # For each (which, k) with which in (1, 2) and k in 0..n//2:
    # Store list of sparse entries (ii, jj, s_idx, coeff_int) so B^{k,which}[ii,jj] = sum coeff_int * y[s_idx]
    # Note: we sum over ALL (ii, jj) in [0..m-1]^2 symmetrically.
    blocks: List[Dict[str, Any]] = []
    for k in range(n // 2 + 1):
        m = n - 2 * k + 1
        dnorm = np.array([1.0 / math.sqrt(_comb(n - 2 * k, r)) for r in range(m)], dtype=np.float64)
        e1: Dict[Tuple[int, int, int], int] = {}
        e2: Dict[Tuple[int, int, int], int] = {}
        for ii in range(m):
            i = k + ii
            for jj in range(m):
                j = k + jj
                t_lo = max(0, i + j - n)
                t_hi = min(i, j)
                for t in range(t_lo, t_hi + 1):
                    ell = i + j - 2 * t
                    if not is_admissible_dist(ell, d, n):
                        continue
                    bval = beta_schrijver(n, k, i, j, t)
                    if bval == 0:
                        continue
                    s_ell = orb_idx[(0, ell, ell)]
                    key_ell = (ii, jj, s_ell)
                    e2[key_ell] = e2.get(key_ell, 0) + bval

                    if is_admissible_dist(i, d, n) and is_admissible_dist(j, d, n):
                        s_ijt = orb_idx[tuple(sorted((i, j, ell)))]
                        key_ijt = (ii, jj, s_ijt)
                        e1[key_ijt] = e1.get(key_ijt, 0) + bval
                        e2[key_ijt] = e2.get(key_ijt, 0) - bval

        for which, ed in ((1, e1), (2, e2)):
            triples = [(ii, jj, s, v) for (ii, jj, s), v in ed.items() if v != 0]
            if not triples:
                continue
            ii_arr = np.array([x[0] for x in triples], dtype=np.int32)
            jj_arr = np.array([x[1] for x in triples], dtype=np.int32)
            s_arr = np.array([x[2] for x in triples], dtype=np.int32)
            v_int = [x[3] for x in triples]
            v_flt = np.array(v_int, dtype=np.float64)
            # Scaled float entries for well-conditioned diagonal-normalized eigendecomposition
            v_scaled = v_flt * dnorm[ii_arr] * dnorm[jj_arr]
            blocks.append(
                {
                    "which": which,
                    "k": k,
                    "m": m,
                    "dnorm": dnorm,
                    "ii": ii_arr,
                    "jj": jj_arr,
                    "s": s_arr,
                    "v_int": v_int,
                    "v_flt": v_flt,
                    "v_scaled": v_scaled,
                }
            )

    # Elementary linear inequalities valid for EVERY binary (n, d) code:
    # Each entry: (kind, d_idx, a, b, c, terms_list[(s_idx, coeff)]) representing sum coeff * y[s] >= 0
    lin_ineqs: List[Tuple[int, int, int, int, int, List[Tuple[int, int]]]] = []
    for w in range(d, n + 1):
        s_w = orb_idx[(0, w, w)]
        lin_ineqs.append((0, 0, 0, w, w, [(0, 1), (s_w, -1)]))
    for s_idx, (a, b, c) in enumerate(orbits):
        if a == 0:
            continue
        seen_d = set()
        for dv in (a, b, c):
            if dv not in seen_d:
                seen_d.add(dv)
                lin_ineqs.append((0, dv, a, b, c, [(orb_idx[(0, dv, dv)], 1), (s_idx, -1)]))
        # Also (1 - I_u)(1 - I_v) >= 0 -> 1 - y_{(0,a,a)} - y_{(0,b,b)} + y_{(a,b,c)} >= 0
        s_a = orb_idx[(0, a, a)]
        s_b = orb_idx[(0, b, b)]
        if s_a == s_b:
            lin_ineqs.append((1, 0, a, b, c, [(0, 1), (s_a, -2), (s_idx, 1)]))
        else:
            lin_ineqs.append((1, 0, a, b, c, [(0, 1), (s_a, -1), (s_b, -1), (s_idx, 1)]))

    return {
        "n": n,
        "d": d,
        "orbits": orbits,
        "orb_idx": orb_idx,
        "num_y": num_y,
        "c_obj": c_obj,
        "blocks": blocks,
        "lin_ineqs": lin_ineqs,
    }


def _cut_coeffs_exact(blk: Dict[str, Any], w_int: Sequence[int], num_y: int) -> List[int]:
    """Compute exact integer vector `coeff[s] = sum_{ii,jj} w[ii]*w[jj]*B_{ii,jj}(s)`."""
    out = [0] * num_y
    ii_arr = blk["ii"]
    jj_arr = blk["jj"]
    s_arr = blk["s"]
    v_int = blk["v_int"]
    for idx in range(len(v_int)):
        prod = w_int[int(ii_arr[idx])] * w_int[int(jj_arr[idx])] * v_int[idx]
        out[int(s_arr[idx])] += prod
    return out


def solve_schrijver_two_stage(
    tbl: Dict[str, Any],
    *,
    max_rounds: int = 120,
    max_eigs_per_block: int = 2,
    w_scale: int = 262144,
    d_scale: int = 1 << 96,
    verbose: bool = True,
) -> Dict[str, Any]:
    """Two-Stage Exact Rational Dual Schrijver 3-Point SDP Solver.

    Stage 1: Float cutting-plane outer approximation in well-conditioned scaled variables
             collects candidate eigenvectors `(blk_idx, v_T)`.
    Stage 2: Pre-rounds every candidate eigenvector to integers `w_int = round(v_T * dnorm * w_scale)`
             (guaranteed `|w_int| < 2^23`), computes EXACT integer cut rows, solves the Direct
             Dual LP in column-normalized space, rounds dual multipliers `(a_c, mu_r)` to exact
             integers, and verifies 100% exact integer feasibility in Python!
    """
    t0 = time.perf_counter()
    n = tbl["n"]
    d = tbl["d"]
    num_y = tbl["num_y"]
    c_obj = tbl["c_obj"]
    blocks = tbl["blocks"]
    lin_ineqs = tbl["lin_ineqs"]

    # Variable scaling for Stage-1 primal LP conditioning: z_s = scale_y[s] * y_s
    # Choose scale_y[(0,w,w)] = C(n, w), scale_y[(a,b,c)] = C(n, a) (roughly balances magnitudes)
    scale_y = np.ones(num_y, dtype=np.float64)
    for s_idx, (a, b, c) in enumerate(tbl["orbits"]):
        if a == 0 and c > 0:
            scale_y[s_idx] = float(_comb(n, c))
        elif a > 0:
            scale_y[s_idx] = float(_comb(n, max(a, b)))

    c_primal = np.zeros(num_y - 1, dtype=np.float64)
    for s_idx in range(1, num_y):
        c_primal[s_idx - 1] = -float(c_obj[s_idx]) / scale_y[s_idx]

    # Pre-build linear inequality rows in z-space: sum_{s>=1} (-coeff[s]/scale_y[s]) * z_s <= coeff[0]
    lin_A_rows: List[np.ndarray] = []
    lin_b_vals: List[float] = []
    for _, _, _, _, _, terms in lin_ineqs:
        row = np.zeros(num_y - 1, dtype=np.float64)
        rhs = 0.0
        for s_idx, cf in terms:
            if s_idx == 0:
                rhs += float(cf)
            else:
                row[s_idx - 1] -= float(cf) / scale_y[s_idx]
        rmax = float(np.max(np.abs(row))) if row.size else 1.0
        if rmax > 0.0:
            row /= rmax
            rhs /= rmax
        lin_A_rows.append(row)
        lin_b_vals.append(rhs)
    lin_A = np.vstack(lin_A_rows) if lin_A_rows else np.zeros((0, num_y - 1))
    lin_b = np.array(lin_b_vals, dtype=np.float64)

    # Stage 1: Collect candidate PSD eigenvectors (blk_idx, v_T)
    psd_cuts_A: List[np.ndarray] = []
    psd_cuts_b: List[float] = []
    psd_cuts_meta: List[Tuple[int, np.ndarray, int]] = []  # (blk_idx, v_T, birth_rd)

    # Seed with coordinate basis vectors e_r for every block (diagonal nonnegativity!)
    for b_idx, blk in enumerate(blocks):
        m = blk["m"]
        for r in range(m):
            v = np.zeros(m, dtype=np.float64)
            v[r] = 1.0
            # row_y[s] = sum_{ii,jj} v[ii]*v[jj]*v_scaled
            mask = (blk["ii"] == r) & (blk["jj"] == r)
            if not np.any(mask):
                continue
            row_y = np.bincount(blk["s"][mask], weights=blk["v_scaled"][mask], minlength=num_y)
            row_z = -row_y[1:] / scale_y[1:]
            rhs = float(row_y[0])
            rmax = max(float(np.max(np.abs(row_z))), abs(rhs), 1e-30)
            psd_cuts_A.append(row_z / rmax)
            psd_cuts_b.append(rhs / rmax)
            psd_cuts_meta.append((b_idx, v, -1))

    y_full = np.zeros(num_y, dtype=np.float64)
    y_full[0] = 1.0
    hint_ub = float("inf")

    for rd in range(max_rounds):
        A_ub = np.vstack([lin_A] + psd_cuts_A) if psd_cuts_A else lin_A
        b_ub = np.concatenate([lin_b, np.array(psd_cuts_b, dtype=np.float64)]) if psd_cuts_b else lin_b
        res = linprog(c_primal, A_ub=A_ub, b_ub=b_ub, bounds=(0.0, None), method="highs")
        if not res.success:
            raise RuntimeError(f"Stage-1 LP failed at rd={rd} for A({n},{d}): {res.message}")
        hint_ub = 1.0 - float(res.fun)
        y_full[0] = 1.0
        y_full[1:] = res.x / scale_y[1:]

        # Inactive PSD cut pruning if cut pool gets big
        if rd > 0 and rd % 12 == 0 and len(psd_cuts_A) > 1200:
            duals = -res.ineqlin.marginals[len(lin_ineqs) :]
            keep = [i for i, dv in enumerate(duals) if dv > 1e-12 or psd_cuts_meta[i][2] >= rd - 4]
            psd_cuts_A = [psd_cuts_A[i] for i in keep]
            psd_cuts_b = [psd_cuts_b[i] for i in keep]
            psd_cuts_meta = [psd_cuts_meta[i] for i in keep]

        # Separate negative eigenvalues of scaled blocks
        min_eig = 0.0
        added = 0
        for b_idx, blk in enumerate(blocks):
            m = blk["m"]
            M = np.zeros((m, m), dtype=np.float64)
            w_vals = blk["v_scaled"] * y_full[blk["s"]]
            np.add.at(M, (blk["ii"], blk["jj"]), w_vals)
            M = 0.5 * (M + M.T)
            # Normalize by max-abs, skipping near-zero matrices (LP numerical noise)
            m_scale = float(np.max(np.abs(M)))
            if m_scale < 1e-8:
                continue
            evals, evecs = np.linalg.eigh(M / m_scale)
            if evals[0] < min_eig:
                min_eig = float(evals[0])
            cnt = 0
            for e_i in range(m):
                if evals[e_i] < -1e-6 and cnt < max_eigs_per_block:
                    v = evecs[:, e_i]
                    prod = v[blk["ii"]] * v[blk["jj"]] * blk["v_scaled"]
                    row_y = np.bincount(blk["s"], weights=prod, minlength=num_y)
                    row_z = -row_y[1:] / scale_y[1:]
                    rhs = float(row_y[0])
                    rmax = max(float(np.max(np.abs(row_z))), abs(rhs), 1e-30)
                    psd_cuts_A.append(row_z / rmax)
                    psd_cuts_b.append(rhs / rmax)
                    psd_cuts_meta.append((b_idx, v.copy(), rd))
                    added += 1
                    cnt += 1
        if verbose and (rd % 20 == 0 or added == 0 or rd == max_rounds - 1):
            print(
                f"  [Schrijver A({n},{d})] rd={rd:3d} hint_ub={hint_ub:.6f} min_eig={min_eig:.2e} "
                f"psd_cuts={len(psd_cuts_A)} +{added} ({time.perf_counter()-t0:.1f}s)",
                flush=True,
            )
        if added == 0:
            break

    # Stage 2: Pre-round active/near-active PSD eigenvectors to integers FIRST,
    # then solve the EXACT Direct Dual LP on the rounded integer cuts + linear inequalities!
    # Keep all cuts with positive Stage-1 dual OR recent cuts to give Stage-2 full freedom.
    A_ub = np.vstack([lin_A] + psd_cuts_A) if psd_cuts_A else lin_A
    b_ub = np.concatenate([lin_b, np.array(psd_cuts_b, dtype=np.float64)]) if psd_cuts_b else lin_b
    res_final = linprog(c_primal, A_ub=A_ub, b_ub=b_ub, bounds=(0.0, None), method="highs")
    if not res_final.success:
        raise RuntimeError(f"Final Stage-1 LP failed: {res_final.message}")

    # Build rounded integer cuts with uniform high-precision w_scale = 262144 (2^18)
    # so even k=0 blocks at n=26 keep 80+ integer levels on the smallest dnorm[13] entry!
    seen_cuts = set()
    int_cuts: List[Tuple[int, List[int], List[int]]] = []  # (blk_idx, w_int, exact_coeff[num_y])
    for b_idx, v, _ in psd_cuts_meta:
        blk = blocks[b_idx]
        w_raw = v * blk["dnorm"]
        mx = float(np.max(np.abs(w_raw)))
        if mx <= 0.0:
            continue
        w_int = [int(round(float(x) / mx * w_scale)) for x in w_raw]
        # Canonicalize sign of first nonzero entry
        for val in w_int:
            if val != 0:
                if val < 0:
                    w_int = [-x for x in w_int]
                break
        if all(x == 0 for x in w_int):
            continue
        key = (b_idx, tuple(w_int))
        if key in seen_cuts:
            continue
        seen_cuts.add(key)
        exact_cf = _cut_coeffs_exact(blk, w_int, num_y)
        if any(x != 0 for x in exact_cf):
            int_cuts.append((b_idx, w_int, exact_cf))

    # Build Direct Dual LP in column-normalized form:
    # Variables: u_j >= 0 for j = 0 .. n_psd + n_lin - 1
    # Each column j has exact integer vector col_j[0..num_y-1].
    # Normalize each column j by col_norm[j] = max_s |col_j[s]| so every matrix entry is in [-1, 1]!
    # Constraint: for every s = 1 .. num_y - 1:
    #     sum_j (col_j[s] / col_norm[j]) * u_j <= -c_obj[s]
    # Objective: minimize sum_j (col_j[0] / col_norm[j]) * u_j
    # Notice: we add a tiny safety margin eps_s to RHS (-c_obj[s] - margin) so integer rounding
    # of `u_j / col_norm[j]` stays strictly feasible!
    n_psd = len(int_cuts)
    n_lin = len(lin_ineqs)
    n_cols = n_psd + n_lin

    col_norms = np.ones(n_cols, dtype=np.float64)
    c_dual = np.zeros(n_cols, dtype=np.float64)
    A_dual = np.zeros((num_y - 1, n_cols), dtype=np.float64)

    for j, (_, _, cf) in enumerate(int_cuts):
        cn = float(max(abs(x) for x in cf))
        col_norms[j] = cn
        c_dual[j] = float(cf[0]) / cn
        for s in range(1, num_y):
            if cf[s] != 0:
                A_dual[s - 1, j] = float(cf[s]) / cn

    for r, (_, _, _, _, _, terms) in enumerate(lin_ineqs):
        j = n_psd + r
        cn = float(max(abs(v) for _, v in terms))
        col_norms[j] = cn
        for s, v in terms:
            if s == 0:
                c_dual[j] = float(v) / cn
            else:
                A_dual[s - 1, j] = float(v) / cn

    # Row-normalize rows of A_dual to avoid HiGHS scaling issues when c_obj[s] = C(n, w) ~ 10^6
    row_scales = np.maximum(np.max(np.abs(A_dual), axis=1), 1.0)
    b_dual_raw = np.array([-float(c_obj[s]) for s in range(1, num_y)], dtype=np.float64)

    # Solve Direct Dual LP (with tiny margin=0 first, then exact deterministic linear-dual repair!)
    chosen: Optional[Dict[str, Any]] = None
    for margin in (0.0, 1e-8, 1e-6):
        b_dual = (b_dual_raw - margin * np.maximum(1.0, np.abs(b_dual_raw))) / row_scales
        A_scaled = A_dual / row_scales[:, None]
        res_d = linprog(c_dual, A_ub=A_scaled, b_ub=b_dual, bounds=(0.0, None), method="highs")
        if not res_d.success:
            continue

        u_sol = res_d.x
        raw_mult = u_sol / col_norms
        active_psd = [(j, float(raw_mult[j])) for j in range(n_psd) if raw_mult[j] > 0.0]
        active_lin = [(r, float(raw_mult[n_psd + r])) for r in range(n_lin) if raw_mult[n_psd + r] > 0.0]

        max_psd_m = max((m for _, m in active_psd), default=0.0)
        max_lin_m = max((m for _, m in active_lin), default=0.0)

        # With 128-bit D (< 2^98), 128-bit mu_r (< 2^124), and 64-bit a_c (< 2^56):
        # EVERY active cut across k=0..n/2 gets 6+ significant digits even at n = 26!
        D_cap = min(
            d_scale,
            int((1 << 55) / max_psd_m) if max_psd_m > 0 else d_scale,
            int((1 << 120) / max_lin_m) if max_lin_m > 0 else d_scale,
            (1 << 98) - 1,
        )
        D = max(1, D_cap)

        psd_out: List[Tuple[int, int, int, List[int]]] = []
        lin_map: Dict[Tuple[int, int, int, int, int], int] = {}
        exact_coeff = [0] * num_y

        for j, mval in active_psd:
            ac = int(round(mval * D))
            if ac <= 0:
                continue
            b_idx, w_int, cf = int_cuts[j]
            blk = blocks[b_idx]
            psd_out.append((blk["which"], blk["k"], ac, w_int))
            for s in range(num_y):
                if cf[s] != 0:
                    exact_coeff[s] += ac * cf[s]

        for r, mval in active_lin:
            mu = int(round(mval * D))
            if mu <= 0:
                continue
            kind, d_idx, a, b, c, terms = lin_ineqs[r]
            lkey = (kind, d_idx, a, b, c)
            lin_map[lkey] = lin_map.get(lkey, 0) + mu
            for s, cfv in terms:
                exact_coeff[s] += mu * cfv

        # Exact deterministic zero-violation repair using valid kind=0 linear duals:
        # Step A: For any 3-distance orbit (a,b,c) with a>0 and lhs > 0, add lhs*(y_{(0,a,a)} - y_{(a,b,c)}) >= 0
        orbits = tbl["orbits"]
        orb_idx = tbl["orb_idx"]
        for s in range(1, num_y):
            a, b, c = orbits[s]
            if a == 0:
                continue
            lhs = D * c_obj[s] + exact_coeff[s]
            if lhs > 0:
                lkey = (0, a, a, b, c)
                lin_map[lkey] = lin_map.get(lkey, 0) + lhs
                exact_coeff[s] -= lhs
                exact_coeff[orb_idx[(0, a, a)]] += lhs

        # Step B: For any 2-distance orbit (0,w,w) with lhs > 0, add lhs*(1 - y_{(0,w,w)}) >= 0
        for s in range(1, num_y):
            a, b, c = orbits[s]
            if a != 0:
                continue
            lhs = D * c_obj[s] + exact_coeff[s]
            if lhs > 0:
                lkey = (0, 0, 0, b, c)
                lin_map[lkey] = lin_map.get(lkey, 0) + lhs
                exact_coeff[s] -= lhs
                exact_coeff[0] += lhs

        # Verify ALL constraints <= 0 AND all mu < 2^124!
        if any(D * c_obj[s] + exact_coeff[s] > 0 for s in range(1, num_y)):
            continue
        if any(mu >= (1 << 124) for mu in lin_map.values()):
            continue

        lin_out = [(k, di, a, b, c, mu) for (k, di, a, b, c), mu in lin_map.items() if mu > 0]
        exact_ub_float = 1.0 + float(exact_coeff[0]) / float(D)
        u_int = int(math.floor(exact_ub_float))
        while exact_coeff[0] >= D * u_int:
            u_int += 1
        cand = {
            "D": D,
            "U_int": u_int,
            "exact_ub_num": D + exact_coeff[0],
            "exact_ub_den": D,
            "exact_ub_float": exact_ub_float,
            "hint_ub": hint_ub,
            "delta": exact_ub_float - hint_ub,
            "psd_cuts": psd_out,
            "lin_duals": lin_out,
            "margin": margin,
            "solve_s": time.perf_counter() - t0,
        }
        if chosen is None or cand["exact_ub_float"] < chosen["exact_ub_float"]:
            chosen = cand
        if chosen["delta"] < 1e-4:
            break

    if chosen is None:
        raise RuntimeError(f"Failed to find strictly feasible exact integer Schrijver dual for A({n},{d})!")
    return chosen


# ---------------------------------------------------------------------------
# Zero-Trust 192-Bit Signed `SilVM-0` Schrijver 3-Point Verifier (`SCHRIJ12`)
# ---------------------------------------------------------------------------

def assemble_schrijver_192_checker() -> Tuple[int, ...]:
    """Assemble standalone zero-trust 192-bit signed `SilVM-0` Schrijver 3-point verifier.

    Memory layout (`MEM_WORDS = 138000`):
      [0 .. 63]        : spill slots
      [64 .. 963]      : Pascal table `C[a][b]` at `64 + a*30 + b` (computed by VM!)
      [1024 .. 55023]  : `Q[which_idx][k][ii][jj]` (128-bit signed: 2 words `(lo, hi)`)
                         at `1024 + ((which_idx*15 + k)*900 + ii*30 + jj)*2`
      [56000 .. 136999]: `coeff[a][b][c]` (192-bit signed: 3 words `(c0, c1, c2)`)
                         at `56000 + ((a*30 + b)*30 + c)*3`

    Spill slot assignments (mem[0..31]):
      0: n          1: d          2: U_int      3: D
      4: num_cuts   5: ptr        6: c_idx      7: which
      8: k          9: m         10: a_c       11: w_ptr
     12: ii        13: jj        14: q_base    15: t
     16: ell       17: u_lo      18: u_hi      19: u
     20: beta_s64  21: sgn_tmp   22: p0        23: p1
     24: p2        25: q_lo      26: q_hi      27: orb_a
     28: orb_b     29: orb_c     30: t_hi      31: half_n
     32: num_lin   33: lin_idx
    """
    a = S.SilVMAssembler()
    # Permanent constants: r1 = 0, r2 = 1.
    # Scratch / working registers: r0, r3..r15.

    def _add(rd: str, x: str, y: str, ct: str = "r3") -> None:
        a.add_carry(rd, ct, x, y, "r1")

    def _sub(rd: str, x: str, y: str, ct: str = "r3") -> None:
        a.sub_borrow(rd, ct, x, y, "r1")

    def _slot_ld(rd: str, slot: int, tmp: str = "r15") -> None:
        a.movi(tmp, slot)
        a.load_mem(rd, tmp)

    def _slot_st(slot: int, rs: str, tmp: str = "r15") -> None:
        a.movi(tmp, slot)
        a.store_mem(tmp, rs)

    def _mul_const(rd: str, rs: str, k_val: int, tmp: str = "r15", hi_t: str = "r3") -> None:
        a.movi(tmp, k_val)
        a.mul_wide(rd, hi_t, rs, tmp)

    def _pascal_ld(rd: str, ra: str, rb: str, t1: str = "r14", t2: str = "r15") -> None:
        # Loads C[ra][rb] from PASCAL_BASE + ra*30 + rb (assumes 0 <= rb <= ra <= n)
        _mul_const(t1, ra, STRIDE, t2, "r3")
        _add(t1, t1, rb)
        a.movi(t2, PASCAL_BASE)
        _add(t1, t1, t2)
        a.load_mem(rd, t1)

    def _s64_abs(rval: str, rsgn: str, t1: str = "r14", t2: str = "r15") -> None:
        # rval -> |rval|, rsgn -> 1 if negative else 0
        a.movi(t1, 63)
        a.shr(rsgn, rval, t1)
        a.sub_borrow(t1, t2, "r1", rval, "r1")
        a.cmov(rval, rsgn, t1, rval)

    def _s128_abs(rlo: str, rhi: str, rsgn: str, t1: str = "r13", t2: str = "r14", t3: str = "r15") -> None:
        a.movi(t1, 63)
        a.shr(rsgn, rhi, t1)
        a.sub_borrow(t1, t3, "r1", rlo, "r1")
        a.sub_borrow(t2, t3, "r1", rhi, t3)
        a.cmov(rlo, rsgn, t1, rlo)
        a.cmov(rhi, rsgn, t2, rhi)

    def _emit_mem192_acc(
        tag: str, r_addr: str, r_sgn: str, r_p0: str, r_p1: str, r_p2: str,
        t_m: str = "r12", t_c: str = "r13", t_a: str = "r14", t_x: str = "r15",
    ) -> None:
        """Add (if r_sgn == 0) or subtract (if r_sgn == 1) unsigned 192-bit (p0,p1,p2) at mem[r_addr..+2]."""
        a.br_if(r_sgn, f"{tag}_sub")
        # ADD branch
        a.load_mem(t_m, r_addr)
        a.add_carry(t_m, t_c, t_m, r_p0, "r1")
        a.store_mem(r_addr, t_m)
        _add(t_a, r_addr, "r2", t_x)
        a.load_mem(t_m, t_a)
        a.add_carry(t_m, t_c, t_m, r_p1, t_c)
        a.store_mem(t_a, t_m)
        _add(t_a, t_a, "r2", t_x)
        a.load_mem(t_m, t_a)
        a.add_carry(t_m, t_c, t_m, r_p2, t_c)
        a.store_mem(t_a, t_m)
        a.br_if("r2", f"{tag}_done")
        # SUB branch
        a.label(f"{tag}_sub")
        a.load_mem(t_m, r_addr)
        a.sub_borrow(t_m, t_c, t_m, r_p0, "r1")
        a.store_mem(r_addr, t_m)
        _add(t_a, r_addr, "r2", t_x)
        a.load_mem(t_m, t_a)
        a.sub_borrow(t_m, t_c, t_m, r_p1, t_c)
        a.store_mem(t_a, t_m)
        _add(t_a, t_a, "r2", t_x)
        a.load_mem(t_m, t_a)
        a.sub_borrow(t_m, t_c, t_m, r_p2, t_c)
        a.store_mem(t_a, t_m)
        a.label(f"{tag}_done")

    def _emit_orb_addr(r_out: str, ra: str, rb: str, rc: str, t1: str = "r14", t2: str = "r15") -> None:
        # r_out = COEFF_BASE + ((ra*30 + rb)*30 + rc)*3
        _mul_const(r_out, ra, STRIDE, t1, "r3")
        _add(r_out, r_out, rb)
        _mul_const(r_out, r_out, STRIDE, t1, "r3")
        _add(r_out, r_out, rc)
        _mul_const(r_out, r_out, 3, t1, "r3")
        a.movi(t2, COEFF_BASE)
        _add(r_out, r_out, t2)

    a.movi("r1", 0)
    a.movi("r2", 1)

    # ------------------------------------------------------------------
    # 0. Header & parameter validation
    # ------------------------------------------------------------------
    a.load_in("r0", "r1")
    a.mov64("r14", 0x53434852494A3132, "r15")  # "SCHRIJ12"
    a.eq("r0", "r0", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    # Load n, d, U_int, D_lo, D_hi, num_cuts
    a.load_in("r4", "r2")      # n
    a.movi("r15", 2)
    a.load_in("r5", "r15")     # d
    a.movi("r15", 3)
    a.load_in("r6", "r15")     # U_int
    a.movi("r15", 4)
    a.load_in("r7", "r15")     # D_lo
    a.movi("r15", 5)
    a.load_in("r10", "r15")    # D_hi
    a.movi("r15", 6)
    a.load_in("r8", "r15")     # num_cuts

    # Validate: 4 <= n <= 28, 1 <= d <= n, 1 <= D < 2^100 (D_hi < 2^36), num_cuts >= 1
    a.movi("r14", 4)
    a.lt("r0", "r4", "r14")
    a.br_if("r0", "fail")
    a.movi("r14", 29)
    a.lt("r0", "r4", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")
    a.eq("r0", "r5", "r1")
    a.br_if("r0", "fail")
    a.lt("r0", "r4", "r5")
    a.br_if("r0", "fail")
    a.bit_or("r0", "r7", "r10")
    a.eq("r0", "r0", "r1")
    a.br_if("r0", "fail")
    a.mov64("r14", 1 << 36, "r15")
    a.lt("r0", "r10", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")
    a.eq("r0", "r8", "r1")
    a.br_if("r0", "fail")

    _slot_st(0, "r4")
    _slot_st(1, "r5")
    _slot_st(2, "r6")
    _slot_st(3, "r7")    # D_lo
    _slot_st(34, "r10")  # D_hi
    _slot_st(4, "r8")
    a.shr("r9", "r4", "r2")    # half_n = n // 2
    _slot_st(31, "r9")

    # ------------------------------------------------------------------
    # 1. Compute Pascal's Triangle C[a][b] for 0 <= a <= n, 0 <= b <= a
    # ------------------------------------------------------------------
    a.movi("r6", 0)  # a_i
    a.label("pas_a")
    _slot_ld("r4", 0)
    a.lt("r0", "r4", "r6")  # n < a_i -> done
    a.br_if("r0", "pas_done")

    # C[a_i][0] = 1, C[a_i][a_i] = 1
    _mul_const("r10", "r6", STRIDE, "r15", "r3")
    a.movi("r14", PASCAL_BASE)
    _add("r10", "r10", "r14")  # row_base = PASCAL_BASE + a_i*30
    a.store_mem("r10", "r2")
    _add("r11", "r10", "r6")
    a.store_mem("r11", "r2")

    # For b_i = 1 .. a_i - 1: C[a_i][b_i] = C[a_i-1][b_i-1] + C[a_i-1][b_i]
    a.movi("r7", 1)
    a.label("pas_b")
    a.lt("r0", "r7", "r6")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "pas_a_next")

    _sub("r11", "r10", "r14")  # a_i*30
    a.movi("r15", STRIDE)
    _sub("r11", "r11", "r15")  # (a_i-1)*30
    _add("r11", "r11", "r14")  # prev_row_base
    _sub("r12", "r7", "r2")    # b_i - 1
    _add("r13", "r11", "r12")
    a.load_mem("r8", "r13")    # C[a-1][b-1]
    _add("r13", "r11", "r7")
    a.load_mem("r9", "r13")    # C[a-1][b]
    _add("r8", "r8", "r9")
    _add("r13", "r10", "r7")
    a.store_mem("r13", "r8")

    _add("r7", "r7", "r2")
    a.br_if("r2", "pas_b")

    a.label("pas_a_next")
    _add("r6", "r6", "r2")
    a.br_if("r2", "pas_a")
    a.label("pas_done")

    # ------------------------------------------------------------------
    # 2. Read PSD cuts & accumulate exact signed 128-bit Q^{k,which}
    # ------------------------------------------------------------------
    a.movi("r5", 7)  # ptr = 7 (after 7-word header with 128-bit D)
    _slot_st(5, "r5")
    a.movi("r6", 0)  # c_idx = 0
    _slot_st(6, "r6")

    a.label("cut_loop")
    _slot_ld("r6", 6)
    _slot_ld("r7", 4)  # num_cuts
    a.lt("r0", "r6", "r7")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "cuts_done")

    _slot_ld("r5", 5)  # ptr
    a.load_in("r7", "r5")  # which
    _add("r5", "r5", "r2")
    a.load_in("r8", "r5")  # k
    _add("r5", "r5", "r2")
    a.load_in("r9", "r5")  # a_c
    _add("r5", "r5", "r2")
    _slot_st(11, "r5")     # w_ptr

    # Check which in {1, 2}
    a.eq("r10", "r7", "r2")
    a.movi("r14", 2)
    a.eq("r11", "r7", "r14")
    a.bit_or("r0", "r10", "r11")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    # Check k <= half_n
    _slot_ld("r14", 31)
    a.lt("r0", "r14", "r8")
    a.br_if("r0", "fail")

    # Check 1 <= a_c < 2^58
    a.eq("r0", "r9", "r1")
    a.br_if("r0", "fail")
    a.mov64("r14", 1 << 58, "r15")
    a.lt("r0", "r9", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    # Compute m = n - 2*k + 1
    _slot_ld("r4", 0)
    _add("r10", "r8", "r8")
    _sub("r10", "r4", "r10")
    _add("r10", "r10", "r2")  # m

    # Advance ptr past w[0..m-1]
    _add("r5", "r5", "r10")
    _slot_st(5, "r5")

    _slot_st(7, "r7")   # which
    _slot_st(8, "r8")   # k
    _slot_st(9, "r10")  # m
    _slot_st(10, "r9")  # a_c

    # Compute q_base = Q_BASE + ((which-1)*15 + k) * 1800
    _sub("r11", "r7", "r2")
    _mul_const("r11", "r11", 15, "r15", "r3")
    _add("r11", "r11", "r8")
    _mul_const("r11", "r11", 1800, "r15", "r3")
    a.movi("r14", Q_BASE)
    _add("r11", "r11", "r14")
    _slot_st(14, "r11")

    # Check every |w[r]| < 2^24 before accumulating
    a.movi("r12", 0)
    a.label("chk_w_cut")
    _slot_ld("r10", 9)
    a.lt("r0", "r12", "r10")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "chk_w_cut_done")
    _slot_ld("r13", 11)
    _add("r13", "r13", "r12")
    a.load_in("r6", "r13")
    _s64_abs("r6", "r7", "r14", "r15")
    a.movi("r14", 1 << 24)
    a.lt("r0", "r6", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")
    _add("r12", "r12", "r2")
    a.br_if("r2", "chk_w_cut")
    a.label("chk_w_cut_done")

    # Accumulate Q[ii, jj] += a_c * w[ii] * w[jj] (exact signed 128-bit)
    a.movi("r12", 0)  # ii
    _slot_st(12, "r12")
    a.label("q_ii")
    _slot_ld("r12", 12)
    _slot_ld("r10", 9)
    a.lt("r0", "r12", "r10")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "cut_next")

    # Load w[ii], split into |w[ii]| (r4) and sgn_i (r5)
    _slot_ld("r13", 11)
    _add("r13", "r13", "r12")
    a.load_in("r4", "r13")
    a.eq("r0", "r4", "r1")
    a.br_if("r0", "q_ii_next")  # skip zero row
    _s64_abs("r4", "r5", "r14", "r15")

    a.movi("r13", 0)  # jj
    a.label("q_jj")
    _slot_ld("r10", 9)
    a.lt("r0", "r13", "r10")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "q_ii_next")

    _slot_ld("r14", 11)
    _add("r14", "r14", "r13")
    a.load_in("r6", "r14")
    a.eq("r0", "r6", "r1")
    a.br_if("r0", "q_jj_next")
    _s64_abs("r6", "r7", "r14", "r15")

    # sgn = sgn_i ^ sgn_j (r7)
    a.bit_xor("r7", "r5", "r7")
    # prod64 = |w[ii]| * |w[jj]| (< 2^48, fits in 64-bit!)
    a.mul_wide("r6", "r3", "r4", "r6")
    # (p_lo, p_hi) = prod64 * a_c (128-bit unsigned, < 2^82)
    _slot_ld("r8", 10)  # a_c
    a.mul_wide("r8", "r9", "r6", "r8")  # r8=p_lo, r9=p_hi

    # addr = q_base + (ii*30 + jj)*2
    _slot_ld("r10", 14)  # q_base
    _mul_const("r11", "r12", STRIDE, "r15", "r3")
    _add("r11", "r11", "r13")
    _add("r11", "r11", "r11")
    _add("r10", "r10", "r11")  # addr of Q_lo

    # Update mem[r10..r10+1] += (-1)^r7 * (r8, r9)
    a.br_if("r7", "q_acc_sub")
    a.load_mem("r11", "r10")
    a.add_carry("r11", "r3", "r11", "r8", "r1")
    a.store_mem("r10", "r11")
    _add("r14", "r10", "r2", "r15")
    a.load_mem("r11", "r14")
    a.add_carry("r11", "r3", "r11", "r9", "r3")
    a.store_mem("r14", "r11")
    a.br_if("r2", "q_jj_next")

    a.label("q_acc_sub")
    a.load_mem("r11", "r10")
    a.sub_borrow("r11", "r3", "r11", "r8", "r1")
    a.store_mem("r10", "r11")
    _add("r14", "r10", "r2", "r15")
    a.load_mem("r11", "r14")
    a.sub_borrow("r11", "r3", "r11", "r9", "r3")
    a.store_mem("r14", "r11")

    a.label("q_jj_next")
    _add("r13", "r13", "r2")
    a.br_if("r2", "q_jj")

    a.label("q_ii_next")
    _slot_ld("r12", 12)
    _add("r12", "r12", "r2")
    _slot_st(12, "r12")
    a.br_if("r2", "q_ii")

    a.label("cut_next")
    _slot_ld("r6", 6)
    _add("r6", "r6", "r2")
    _slot_st(6, "r6")
    a.br_if("r2", "cut_loop")
    a.label("cuts_done")

    # ------------------------------------------------------------------
    # 3. Read linear dual multipliers `mu_r` & accumulate into 192-bit `coeff`
    # ------------------------------------------------------------------
    _slot_ld("r5", 5)  # ptr
    a.load_in("r6", "r5")  # num_lin
    _add("r5", "r5", "r2")
    _slot_st(5, "r5")
    _slot_st(32, "r6")
    a.movi("r7", 0)
    _slot_st(33, "r7")

    a.label("lin_loop")
    _slot_ld("r7", 33)
    _slot_ld("r6", 32)
    a.lt("r0", "r7", "r6")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "lin_done")

    _slot_ld("r5", 5)
    a.load_in("r4", "r5")   # kind
    _add("r5", "r5", "r2")
    a.load_in("r6", "r5")   # d_idx
    _add("r5", "r5", "r2")
    a.load_in("r7", "r5")   # orb_a
    _add("r5", "r5", "r2")
    a.load_in("r8", "r5")   # orb_b
    _add("r5", "r5", "r2")
    a.load_in("r9", "r5")   # orb_c
    _add("r5", "r5", "r2")
    a.load_in("r10", "r5")  # mu_lo
    _add("r5", "r5", "r2")
    a.load_in("r11", "r5")  # mu_hi
    _add("r5", "r5", "r2")
    _slot_st(5, "r5")

    # Validate 1 <= mu < 2^124 (i.e. (mu_lo|mu_hi) != 0 and mu_hi < 2^60) and 0 <= orb_a <= orb_b <= orb_c <= n
    a.bit_or("r0", "r10", "r11")
    a.eq("r0", "r0", "r1")
    a.br_if("r0", "fail")
    a.mov64("r14", 1 << 60, "r15")
    a.lt("r0", "r11", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")
    a.lt("r0", "r8", "r7")
    a.br_if("r0", "fail")
    a.lt("r0", "r9", "r8")
    a.br_if("r0", "fail")
    _slot_ld("r14", 0)  # n
    a.lt("r0", "r14", "r9")
    a.br_if("r0", "fail")

    # Save orb_a/b/c in slots 27..29 and mu_lo/hi stay in r10, r11 (never clobbered by _emit_orb_addr/_emit_mem192_acc!)
    _slot_st(27, "r7")
    _slot_st(28, "r8")
    _slot_st(29, "r9")

    # Branch on kind == 0 vs kind == 1
    a.eq("r0", "r4", "r1")
    a.br_if("r0", "lin_kind0")
    a.eq("r0", "r4", "r2")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    # kind == 1: +mu_r * (y_{(0,0,0)} - y_{(0,a,a)} - y_{(0,b,b)} + y_{(a,b,c)}) >= 0
    a.eq("r0", "r7", "r1")
    a.br_if("r0", "fail")
    a.movi("r9", COEFF_BASE)  # (0, 0, 0)
    _emit_mem192_acc("lk1_0", "r9", "r1", "r10", "r11", "r1")
    _slot_ld("r7", 27)
    _emit_orb_addr("r9", "r1", "r7", "r7")
    _emit_mem192_acc("lk1_a", "r9", "r2", "r10", "r11", "r1")
    _slot_ld("r8", 28)
    _emit_orb_addr("r9", "r1", "r8", "r8")
    _emit_mem192_acc("lk1_b", "r9", "r2", "r10", "r11", "r1")
    _slot_ld("r6", 27)
    _slot_ld("r7", 28)
    _slot_ld("r8", 29)
    _emit_orb_addr("r9", "r6", "r7", "r8")
    _emit_mem192_acc("lk1_abc", "r9", "r1", "r10", "r11", "r1")
    a.br_if("r2", "lin_next")

    a.label("lin_kind0")
    # kind == 0: +mu_r * (y_{(0, d_idx, d_idx)} - y_{(a, b, c)}) >= 0
    a.eq("r12", "r6", "r7")
    a.eq("r13", "r6", "r8")
    a.eq("r14", "r6", "r9")
    a.bit_or("r0", "r12", "r13")
    a.bit_or("r0", "r0", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    _emit_orb_addr("r9", "r1", "r6", "r6")
    _emit_mem192_acc("lk0_pos", "r9", "r1", "r10", "r11", "r1")
    _slot_ld("r6", 27)
    _slot_ld("r7", 28)
    _slot_ld("r8", 29)
    _emit_orb_addr("r9", "r6", "r7", "r8")
    _emit_mem192_acc("lk0_neg", "r9", "r2", "r10", "r11", "r1")

    a.label("lin_next")
    _slot_ld("r7", 33)
    _add("r7", "r7", "r2")
    _slot_st(33, "r7")
    a.br_if("r2", "lin_loop")
    a.label("lin_done")

    # ------------------------------------------------------------------
    # 4. On-the-fly Schrijver beta^k_{i,j,t} contraction into 192-bit coeff
    # ------------------------------------------------------------------
    a.movi("r4", 0)  # k = 0
    _slot_st(8, "r4")
    a.label("bk_k")
    _slot_ld("r4", 8)   # k
    _slot_ld("r5", 31)  # half_n
    a.lt("r0", "r5", "r4")  # half_n < k -> done
    a.br_if("r0", "bk_done")

    # m = n - 2*k + 1
    _slot_ld("r6", 0)
    _add("r7", "r4", "r4")
    _sub("r7", "r6", "r7")
    _add("r7", "r7", "r2")
    _slot_st(9, "r7")  # m

    a.movi("r8", 0)  # ii
    _slot_st(12, "r8")
    a.label("bk_ii")
    _slot_ld("r8", 12)
    _slot_ld("r7", 9)
    a.lt("r0", "r8", "r7")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "bk_k_next")

    a.movi("r9", 0)  # jj
    _slot_st(13, "r9")
    a.label("bk_jj")
    _slot_ld("r8", 12)  # restore ii (clobbered by bk_t!)
    _slot_ld("r9", 13)
    _slot_ld("r7", 9)
    a.lt("r0", "r9", "r7")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "bk_ii_next")

    # Check if BOTH Q1[k][ii,jj] == 0 AND Q2[k][ii,jj] == 0 -> skip entire t-loop!
    _slot_ld("r4", 8)  # k
    _mul_const("r10", "r4", 1800, "r15", "r3")
    _mul_const("r11", "r8", STRIDE, "r15", "r3")
    _add("r11", "r11", "r9")
    _add("r11", "r11", "r11")
    _add("r10", "r10", "r11")
    a.movi("r14", Q_BASE)
    _add("r10", "r10", "r14")  # addr of Q1_lo
    _slot_st(14, "r10")        # save Q1_addr in slot 14

    a.load_mem("r4", "r10")
    _add("r14", "r10", "r2")
    a.load_mem("r5", "r14")
    a.bit_or("r12", "r4", "r5")

    a.movi("r14", 15 * 1800)   # 27000 offset to Q2
    _add("r11", "r10", "r14")
    a.load_mem("r6", "r11")
    _add("r14", "r11", "r2")
    a.load_mem("r7", "r14")
    a.bit_or("r13", "r6", "r7")
    a.bit_or("r0", "r12", "r13")
    a.eq("r0", "r0", "r1")
    a.br_if("r0", "bk_jj_next")

    # Compute i = k + ii, j = k + jj, t_lo = max(0, i+j-n), t_hi = min(i, j)
    _slot_ld("r4", 8)   # k
    _add("r5", "r4", "r8")  # i
    _add("r6", "r4", "r9")  # j
    _slot_ld("r7", 0)   # n
    _add("r10", "r5", "r6")  # i + j
    a.lt("r0", "r7", "r10")  # n < i + j?
    _sub("r11", "r10", "r7")
    a.cmov("r10", "r0", "r11", "r1")  # t_lo
    a.lt("r0", "r5", "r6")
    a.cmov("r11", "r0", "r5", "r6")   # t_hi
    _slot_st(15, "r10")  # t = t_lo
    _slot_st(30, "r11")  # t_hi

    a.label("bk_t")
    _slot_ld("r10", 15)  # t
    _slot_ld("r11", 30)  # t_hi
    a.lt("r0", "r11", "r10")  # t_hi < t -> done
    a.br_if("r0", "bk_jj_next")

    # ell = i + j - 2*t
    _slot_ld("r4", 8)
    _slot_ld("r8", 12)
    _slot_ld("r9", 13)
    _add("r5", "r4", "r8")  # i
    _add("r6", "r4", "r9")  # j
    _add("r12", "r5", "r6")
    _add("r13", "r10", "r10")
    _sub("r12", "r12", "r13")  # ell
    _slot_st(16, "r12")

    # Admissibility of ell: ell == 0 OR d <= ell (note ell <= n automatically since t >= i+j-n)
    a.eq("r0", "r12", "r1")
    a.br_if("r0", "ell_ok")
    _slot_ld("r14", 1)  # d
    a.lt("r0", "r12", "r14")  # ell < d -> skip!
    a.br_if("r0", "bk_t_next")
    a.label("ell_ok")

    # Compute beta^k_{i,j,t} = sum_{u=max(k,t)}^{min(i,j,n-k)} (-1)^{u-t} * C(u,t)*C(n-2k,u-k)*C(n-k-u,i-u)*C(n-k-u,j-u)
    # Note: min(i, j, n-k) = t_hi because i <= n-k and j <= n-k!
    a.lt("r0", "r4", "r10")
    a.cmov("r13", "r0", "r10", "r4")  # u_lo = max(k, t)
    _slot_st(19, "r13")  # u = u_lo
    a.movi("r7", 0)      # beta_acc (signed 64-bit, fits in 46 bits!)
    _slot_st(20, "r7")

    a.label("beta_u")
    _slot_ld("r13", 19)  # u
    _slot_ld("r11", 30)  # t_hi = min(i, j)
    a.lt("r0", "r11", "r13")
    a.br_if("r0", "beta_done")

    # Term = C(u, t) * C(n-2k, u-k) * C(n-k-u, i-u) * C(n-k-u, j-u)
    _slot_ld("r10", 15)  # t
    _pascal_ld("r4", "r13", "r10")  # C(u, t)

    _slot_ld("r5", 0)    # n
    _slot_ld("r6", 8)    # k
    _add("r7", "r6", "r6")
    _sub("r5", "r5", "r7")  # n - 2k
    _sub("r7", "r13", "r6") # u - k
    _pascal_ld("r8", "r5", "r7")  # C(n-2k, u-k)
    a.mul_wide("r4", "r3", "r4", "r8")

    _slot_ld("r5", 0)    # n
    _slot_ld("r6", 8)    # k
    _sub("r5", "r5", "r6")
    _sub("r5", "r5", "r13")  # n - k - u
    _slot_ld("r8", 12)   # ii
    _add("r8", "r8", "r6")   # i
    _sub("r8", "r8", "r13")  # i - u
    _pascal_ld("r9", "r5", "r8")  # C(n-k-u, i-u)
    a.mul_wide("r4", "r3", "r4", "r9")

    _slot_ld("r8", 13)   # jj
    _add("r8", "r8", "r6")   # j
    _sub("r8", "r8", "r13")  # j - u
    _pascal_ld("r9", "r5", "r8")  # C(n-k-u, j-u)
    a.mul_wide("r4", "r3", "r4", "r9")  # r4 = term (unsigned < 2^46)

    # Sign: (-1)^{u - t}
    _slot_ld("r10", 15)  # t
    _sub("r5", "r13", "r10")
    a.bit_and("r5", "r5", "r2")
    _slot_ld("r7", 20)   # beta_acc
    a.br_if("r5", "beta_u_sub")
    _add("r7", "r7", "r4")
    a.br_if("r2", "beta_u_st")
    a.label("beta_u_sub")
    _sub("r7", "r7", "r4")
    a.label("beta_u_st")
    _slot_st(20, "r7")

    _add("r13", "r13", "r2")
    _slot_st(19, "r13")
    a.br_if("r2", "beta_u")
    a.label("beta_done")

    # If beta == 0, skip accumulation!
    _slot_ld("r4", 20)
    a.eq("r0", "r4", "r1")
    a.br_if("r0", "bk_t_next")

    # Split beta into |beta| (r4) and sgn_b (r5); verify |beta| < 2^52
    _s64_abs("r4", "r5", "r14", "r15")
    a.mov64("r14", 1 << 52, "r15")
    a.lt("r0", "r4", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")
    _slot_st(20, "r4")   # |beta|
    _slot_st(21, "r5")   # sgn_b

    # Check if (i, j) are BOTH admissible (in {0} U [d, n]) -> set r12 = 1 if yes else 0
    _slot_ld("r6", 8)
    _slot_ld("r7", 12)
    _add("r7", "r7", "r6")  # i
    _slot_ld("r8", 13)
    _add("r8", "r8", "r6")  # j
    _slot_ld("r9", 1)       # d

    a.eq("r10", "r7", "r1")
    a.lt("r11", "r7", "r9")
    a.bit_xor("r11", "r11", "r2")  # i >= d
    a.bit_or("r10", "r10", "r11")  # i_ok

    a.eq("r11", "r8", "r1")
    a.lt("r12", "r8", "r9")
    a.bit_xor("r12", "r12", "r2")  # j >= d
    a.bit_or("r11", "r11", "r12")  # j_ok
    a.bit_and("r12", "r10", "r11") # ij_ok
    _slot_st(17, "r12")            # save ij_ok in slot 17

    # Sort (i, j, ell) into (orb_a <= orb_b <= orb_c) and store in slots 27..29
    _slot_ld("r9", 16)  # ell
    # swap(r7, r8) if r8 < r7
    a.lt("r0", "r8", "r7")
    a.cmov("r10", "r0", "r8", "r7")
    a.cmov("r11", "r0", "r7", "r8")
    # swap(r11, r9) if r9 < r11
    a.lt("r0", "r9", "r11")
    a.cmov("r12", "r0", "r9", "r11")
    a.cmov("r13", "r0", "r11", "r9")
    # swap(r10, r12) if r12 < r10
    a.lt("r0", "r12", "r10")
    a.cmov("r7", "r0", "r12", "r10")
    a.cmov("r8", "r0", "r10", "r12")
    _slot_st(27, "r7")   # orb_a
    _slot_st(28, "r8")   # orb_b
    _slot_st(29, "r13")  # orb_c

    # ---- Contribution of Q2[k][ii,jj] * beta ----
    _slot_ld("r10", 14)       # Q1_addr
    a.movi("r14", 15 * 1800)  # 27000
    _add("r10", "r10", "r14") # Q2_addr
    a.load_mem("r6", "r10")   # q2_lo
    _add("r14", "r10", "r2")
    a.load_mem("r7", "r14")   # q2_hi
    a.bit_or("r0", "r6", "r7")
    a.eq("r0", "r0", "r1")
    a.br_if("r0", "skip_q2")

    # |Q2|, sgn_q2; verify |q2_hi| < 2^50 (so |Q2| < 2^114)
    _s128_abs("r6", "r7", "r8", "r13", "r14", "r15")
    a.mov64("r14", 1 << 50, "r15")
    a.lt("r0", "r7", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    # 128 x 64 -> 192 unsigned product (r9=p0, r10=p1, r11=p2)
    _slot_ld("r4", 20)  # |beta|
    a.mul_wide("r9", "r12", "r6", "r4")    # p0=r9, c0=r12
    a.mul_wide("r10", "r11", "r7", "r4")   # p1_raw=r10, p2_raw=r11
    a.add_carry("r10", "r3", "r10", "r12", "r1")
    a.add_carry("r11", "r3", "r11", "r1", "r3")

    _slot_ld("r5", 21)  # sgn_b
    a.bit_xor("r8", "r8", "r5")  # total sgn for +Q2 * beta
    _slot_st(22, "r9")
    _slot_st(23, "r10")
    _slot_st(24, "r11")
    _slot_st(25, "r8")

    # Add +Q2 * beta to coeff[(0, ell, ell)]
    _slot_ld("r6", 16)  # ell
    _emit_orb_addr("r7", "r1", "r6", "r6")
    _emit_mem192_acc("q2_pos", "r7", "r8", "r9", "r10", "r11")

    # If ij_ok == 1, subtract Q2 * beta from coeff[(orb_a, orb_b, orb_c)]
    _slot_ld("r0", 17)
    a.eq("r0", "r0", "r1")
    a.br_if("r0", "skip_q2")
    _slot_ld("r4", 27)
    _slot_ld("r5", 28)
    _slot_ld("r6", 29)
    _emit_orb_addr("r7", "r4", "r5", "r6")
    _slot_ld("r8", 25)
    a.bit_xor("r8", "r8", "r2")  # flip sign for subtraction!
    _slot_ld("r9", 22)
    _slot_ld("r10", 23)
    _slot_ld("r11", 24)
    _emit_mem192_acc("q2_neg", "r7", "r8", "r9", "r10", "r11")
    a.label("skip_q2")

    # ---- Contribution of Q1[k][ii,jj] * beta (only if ij_ok == 1) ----
    _slot_ld("r0", 17)
    a.eq("r0", "r0", "r1")
    a.br_if("r0", "bk_t_next")

    _slot_ld("r10", 14)  # Q1_addr
    a.load_mem("r6", "r10")
    _add("r14", "r10", "r2")
    a.load_mem("r7", "r14")
    a.bit_or("r0", "r6", "r7")
    a.eq("r0", "r0", "r1")
    a.br_if("r0", "bk_t_next")

    _s128_abs("r6", "r7", "r8", "r13", "r14", "r15")
    a.mov64("r14", 1 << 50, "r15")
    a.lt("r0", "r7", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    _slot_ld("r4", 20)
    a.mul_wide("r9", "r12", "r6", "r4")
    a.mul_wide("r10", "r11", "r7", "r4")
    a.add_carry("r10", "r3", "r10", "r12", "r1")
    a.add_carry("r11", "r3", "r11", "r1", "r3")

    _slot_ld("r5", 21)
    a.bit_xor("r8", "r8", "r5")
    _slot_ld("r4", 27)
    _slot_ld("r5", 28)
    _slot_ld("r6", 29)
    _emit_orb_addr("r7", "r4", "r5", "r6")
    _emit_mem192_acc("q1_pos", "r7", "r8", "r9", "r10", "r11")

    a.label("bk_t_next")
    _slot_ld("r10", 15)
    _add("r10", "r10", "r2")
    _slot_st(15, "r10")
    a.br_if("r2", "bk_t")

    a.label("bk_jj_next")
    _slot_ld("r9", 13)
    _add("r9", "r9", "r2")
    _slot_st(13, "r9")
    a.br_if("r2", "bk_jj")

    a.label("bk_ii_next")
    _slot_ld("r8", 12)
    _add("r8", "r8", "r2")
    _slot_st(12, "r8")
    a.br_if("r2", "bk_ii")

    a.label("bk_k_next")
    _slot_ld("r4", 8)
    _add("r4", "r4", "r2")
    _slot_st(8, "r4")
    a.br_if("r2", "bk_k")
    a.label("bk_done")

    # ------------------------------------------------------------------
    # 5. Verify D * c_obj[s] + coeff[s] <= 0 for EVERY admissible s != (0,0,0)
    # ------------------------------------------------------------------
    # 5a) Orbits (0, w, w) for w = d .. n: c_obj = C(n, w)
    _slot_ld("r6", 1)  # w = d
    a.label("chk_oww")
    _slot_ld("r4", 0)  # n
    a.lt("r0", "r4", "r6")
    a.br_if("r0", "chk_oww_done")

    _pascal_ld("r7", "r4", "r6")  # C(n, w)
    _slot_ld("r8", 3)             # D_lo
    a.mul_wide("r9", "r12", "r7", "r8")     # p0=r9, c0=r12
    _slot_ld("r8", 34)            # D_hi
    a.mul_wide("r10", "r13", "r7", "r8")    # p1_raw=r10, p2_raw=r13
    a.add_carry("r10", "r3", "r10", "r12", "r1")
    a.add_carry("r13", "r3", "r13", "r1", "r3")
    _slot_st(24, "r13")           # p2 in slot 24

    _emit_orb_addr("r11", "r1", "r6", "r6")
    a.load_mem("r12", "r11")
    a.add_carry("r12", "r3", "r12", "r9", "r1")
    _add("r14", "r11", "r2", "r0")
    a.load_mem("r13", "r14")
    a.add_carry("r13", "r3", "r13", "r10", "r3")
    _add("r14", "r14", "r2", "r0")
    a.load_mem("r15", "r14")
    _slot_ld("r9", 24, "r0")      # p2 (use r0 as temp, don't touch r3!)
    a.add_carry("r15", "r3", "r15", "r9", "r3")

    # Must satisfy (r12, r13, r15) <= 0 (signed 192-bit)
    a.movi("r14", 63)
    a.shr("r7", "r15", "r14")
    a.bit_or("r8", "r12", "r13")
    a.bit_or("r8", "r8", "r15")
    a.eq("r8", "r8", "r1")
    a.bit_or("r0", "r7", "r8")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    _add("r6", "r6", "r2")
    a.br_if("r2", "chk_oww")
    a.label("chk_oww_done")

    # 5b) Orbits (a, b, c) with d <= a <= b <= c <= n, a+b+c even, a+b >= c, a+b+c <= 2n:
    # c_obj = 0, so simply verify coeff[a, b, c] <= 0!
    _slot_ld("r6", 1)  # a = d
    a.label("chk_a")
    _slot_ld("r4", 0)  # n
    a.lt("r0", "r4", "r6")
    a.br_if("r0", "chk_abc_done")

    a.bit_or("r7", "r6", "r1")  # b = a
    a.label("chk_b")
    _slot_ld("r4", 0)
    a.lt("r0", "r4", "r7")
    a.br_if("r0", "chk_a_next")

    a.bit_or("r8", "r7", "r1")  # c = b
    a.label("chk_c")
    _slot_ld("r4", 0)
    a.lt("r0", "r4", "r8")
    a.br_if("r0", "chk_b_next")

    # Check a+b >= c
    _add("r9", "r6", "r7")
    a.lt("r0", "r9", "r8")
    a.br_if("r0", "chk_c_next")
    # Check a+b+c even and <= 2n
    _add("r9", "r9", "r8")
    a.bit_and("r0", "r9", "r2")
    a.br_if("r0", "chk_c_next")
    _add("r10", "r4", "r4")  # 2n
    a.lt("r0", "r10", "r9")
    a.br_if("r0", "chk_c_next")

    # Load 192-bit coeff[a, b, c] and verify <= 0
    _emit_orb_addr("r11", "r6", "r7", "r8")
    a.load_mem("r12", "r11")
    _add("r14", "r11", "r2")
    a.load_mem("r13", "r14")
    _add("r14", "r14", "r2")
    a.load_mem("r15", "r14")

    a.movi("r14", 63)
    a.shr("r9", "r15", "r14")
    a.bit_or("r10", "r12", "r13")
    a.bit_or("r10", "r10", "r15")
    a.eq("r10", "r10", "r1")
    a.bit_or("r0", "r9", "r10")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    a.label("chk_c_next")
    _add("r8", "r8", "r2")
    a.br_if("r2", "chk_c")
    a.label("chk_b_next")
    _add("r7", "r7", "r2")
    a.br_if("r2", "chk_b")
    a.label("chk_a_next")
    _add("r6", "r6", "r2")
    a.br_if("r2", "chk_a")
    a.label("chk_abc_done")

    # ------------------------------------------------------------------
    # 6. Verify objective bound: coeff[(0,0,0)] - D * U_int < 0 (signed 192-bit)
    # ------------------------------------------------------------------
    _slot_ld("r6", 2)   # U_int
    _slot_ld("r7", 3)   # D_lo
    a.mul_wide("r8", "r12", "r6", "r7")     # p0=r8, c0=r12
    _slot_ld("r7", 34)  # D_hi
    a.mul_wide("r9", "r10", "r6", "r7")     # p1_raw=r9, p2_raw=r10
    a.add_carry("r9", "r3", "r9", "r12", "r1")
    a.add_carry("r10", "r3", "r10", "r1", "r3")

    a.movi("r11", COEFF_BASE)
    a.load_mem("r12", "r11")
    a.sub_borrow("r12", "r3", "r12", "r8", "r1")
    _add("r14", "r11", "r2", "r0")
    a.load_mem("r13", "r14")
    a.sub_borrow("r13", "r3", "r13", "r9", "r3")
    _add("r14", "r14", "r2", "r0")
    a.load_mem("r15", "r14")
    a.sub_borrow("r15", "r3", "r15", "r10", "r3")

    # Strictly < 0 iff (r15 >> 63) == 1
    a.movi("r14", 63)
    a.shr("r0", "r15", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    # PASS!
    a.movi("r0", 1)
    a.halt()

    a.label("fail")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def pack_schrijver_input(n: int, d: int, cert: Dict[str, Any]) -> Tuple[int, ...]:
    D_val = int(cert["D"])
    words: List[int] = [
        0x53434852494A3132,
        n,
        d,
        int(cert["U_int"]),
        D_val & MASK64,
        (D_val >> 64) & MASK64,
        len(cert["psd_cuts"]),
    ]
    for which, k, ac, w_int in cert["psd_cuts"]:
        words.append(int(which))
        words.append(int(k))
        words.append(int(ac))
        for val in w_int:
            words.append(int(val) & MASK64)
    words.append(len(cert["lin_duals"]))
    for kind, d_idx, a, b, c, mu in cert["lin_duals"]:
        mu_i = int(mu)
        words.extend([int(kind), int(d_idx), int(a), int(b), int(c), mu_i & MASK64, (mu_i >> 64) & MASK64])
    return tuple(words)


def build_nordstrom_robinson_16_6() -> List[int]:
    """Construct exact nonlinear Nordstrom-Robinson (16, 256, 6) code via Z_4 octacode Gray map."""
    G = [
        [3, 1, 2, 1, 0, 0, 0, 1],
        [0, 3, 1, 2, 1, 0, 0, 1],
        [0, 0, 3, 1, 2, 1, 0, 1],
        [0, 0, 0, 3, 1, 2, 1, 1],
    ]
    gray = {0: 0, 1: 1, 2: 3, 3: 2}
    code: List[int] = []
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    cw = 0
                    for col in range(8):
                        v = (a * G[0][col] + b * G[1][col] + c * G[2][col] + d * G[3][col]) & 3
                        cw |= gray[v] << (2 * col)
                    code.append(cw)
    return code


def main() -> int:
    SLAB_DIR.mkdir(parents=True, exist_ok=True)
    prog_schrij = assemble_schrijver_192_checker()
    prog_code_lb = assemble_code_lb_checker()
    print(f"[Schrijver-192] Assembled zero-trust SilVM-0 checker: {len(prog_schrij)} instructions", flush=True)

    # First certify Nordstrom-Robinson A(16, 6) >= 256 so A(16, 6) = 256 closes two-sided!
    nr_code = build_nordstrom_robinson_16_6()
    nr_inp = [0x434F444556333031, 16, 6, 0, len(nr_code)] + nr_code
    nr_cert = _build_and_dual_verify(
        prog_code_lb,
        nr_inp,
        4,
        len(nr_code) * len(nr_code) * 80 + len(nr_code) * 200,
        "code_lb_A_16_6_NR_M256",
        SLAB_DIR.joinpath("A_16_6_NR_LB256.slab"),
    )
    print(f"[CERTIFIED NR LB] A(16, 6) >= 256 | C99==Rust: {nr_cert['verify_line']}", flush=True)

    # Targets: (name, n, d, max_rounds, delsarte_ub, standing_range)
    targets = [
        ("A_12_6_Schrijver", 12, 6, 60, 24, "EXACT 24"),
        ("A_16_6_Schrijver", 16, 6, 80, 256, "EXACT 256 (Nordstrom-Robinson)"),
        ("A_16_8_Schrijver", 16, 8, 60, 32, "EXACT 32"),
        ("A_17_8_Schrijver", 17, 8, 120, 50, "36..37 (Delsarte=50)"),
        ("A_17_6_Schrijver", 17, 6, 120, 364, "256..340 (Delsarte=364)"),
        ("A_21_10_Schrijver", 21, 10, 140, 64, "42..47 (Delsarte=64)"),
        ("A_22_10_Schrijver", 22, 10, 140, 112, "64..84 (Delsarte=112)"),
        ("A_25_12_Schrijver", 25, 12, 140, 78, "52..55 (Delsarte=78)"),
        ("A_26_12_Schrijver", 26, 12, 140, 113, "65..96 (Delsarte=113)"),
    ]

    results: List[Dict[str, Any]] = [
        {
            "kind": "code_lb",
            "name": "A_16_6_NR_LB256",
            "n": 16,
            "d": 6,
            "M": 256,
            "cert": nr_cert,
        }
    ]

    for name, n, d, max_rds, dels_ub, note in targets:
        print(f"\n--> Solving Schrijver 3-Point Terwilliger SDP for {name} (n={n}, d={d} | {note})...", flush=True)
        tbl = build_schrijver_tables(n, d)
        cert = solve_schrijver_two_stage(tbl, max_rounds=max_rds, max_eigs_per_block=2, verbose=True)
        inp_w = pack_schrijver_input(n, d, cert)

        # Quick Python VM self-test on small n<=16; for all n, run C99 == Rust directly!
        slab_path = SLAB_DIR.joinpath(f"{name}_UB{cert['U_int']}.slab")
        gas = 800_000_000
        dual = _build_and_dual_verify(
            prog_w=prog_schrij,
            inp_w=inp_w,
            mem_len=MEM_WORDS,
            gas=gas,
            thm_name=f"schrijver_3pt_A_{n}_{d}_le_{cert['U_int']}",
            out_path=slab_path,
        )
        rec = {
            "kind": "schrijver_3pt_ub",
            "name": name,
            "n": n,
            "d": d,
            "U_int": cert["U_int"],
            "exact_ub_float": cert["exact_ub_float"],
            "hint_ub": cert["hint_ub"],
            "delta": cert["delta"],
            "delsarte_ub": dels_ub,
            "improvement_over_delsarte": dels_ub - cert["U_int"],
            "num_psd_cuts": len(cert["psd_cuts"]),
            "num_lin_duals": len(cert["lin_duals"]),
            "D": cert["D"],
            "solve_s": round(cert["solve_s"], 2),
            "note": note,
            "cert": dual,
        }
        results.append(rec)
        OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
        print(
            f"[CERTIFIED UNIVERSAL SCHRIJVER-3PT] A({n},{d}) <= {cert['U_int']} "
            f"(exact={cert['exact_ub_float']:.6f}, hint={cert['hint_ub']:.6f}, delta={cert['delta']:.2e}, "
            f"beats Delsarte {dels_ub} by {dels_ub - cert['U_int']}) | "
            f"cuts={len(cert['psd_cuts'])} lin={len(cert['lin_duals'])} | C99==Rust: {dual['verify_line']}",
            flush=True,
        )

    print(f"\nALL SCHRIJVER 3-POINT CERTIFICATES WRITTEN -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
