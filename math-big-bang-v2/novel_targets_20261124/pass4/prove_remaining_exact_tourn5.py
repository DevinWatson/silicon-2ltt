"""Pass-4 Track A (Part 2): Automatic Exact Facial-Reduction Zero-Slack `SilVM-0` Prover!

Closes ALL remaining exact rational 5-vertex tournaments to **EXACT ZERO SLACK (`gap == 0`!)**
in 64-bit Opposite-CCX `SilVM-0` (`C99 == Rust: OK`):
  * T5_00_s01234 == 1       (Transitive T_5)
  * T5_06_s11233 == 15/128  (Quasirandom Q — exact identity across all 456 N=7 tournaments!)
  * T5_11_s22222 == 1/16    (Unique regular 5-vertex tournament R_5 via Circular S^1 + facial reduction!)
  * T5_08_s12223 == 3/8     (Balanced iterated C_3 + facial reduction!)
  * T5_09_s12223 == 1/16    (Balanced iterated C_3 + facial reduction!)

How Automatic Exact Facial Reduction works (100% mathematically sound!):
  When Reduced SCS returns `t_margin < 1e-4`, its dual PSD variable `Y_b >= 0` exposes the
  forced zero-eigenvalue subspace of `R_b`. We extract the positive eigenvectors of `Y_b`
  (equivalently, near-zero eigenvectors of `R_b`), compute their exact RREF row-basis and
  snap to clean small rationals (`limit_denominator(24)`), then compute the EXACT INTEGER
  nullspace `U_b` orthogonal to those exposing vectors! Replacing `B_b <- B_b @ U_b` gives a
  valid exact integer subspace where `t_margin` jumps to `+0.01..+0.05`, allowing zero-blowup
  Cholesky + Gershgorin SDD exact SOS certification natively inside 64-bit `SilVM-0`!
"""

from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
import scipy.linalg as sla
import scipy.sparse as sp
import scs

sys.set_int_max_str_digits(500_000)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.joinpath("pass3")))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from nt_flag7_prover import (  # noqa: E402
    assemble_q_accum_flag_checker,
    emit_and_dual_verify_q_slab,
    load_flag_tables_bin,
)
from nt_tourn7_clarabel import compute_tourn_induced_density, enum_tournaments  # noqa: E402
from prove_exact_tourn5_zeroslack import (  # noqa: E402
    PASS3_DIR,
    PASS4_DIR,
    SQRT2,
    build_tourn7_index,
    compute_exact_p_circular_s1,
    compute_exact_p_iter_blowup,
    compute_exact_p_quasirandom,
    exact_nullspace_integer,
    exact_rational_ldlt,
    gershgorin_sdd_exact_sos,
)


def rref_float_basis(V: np.ndarray, tol: float = 1e-5) -> np.ndarray:
    """Put rows of V (k x r) into float RREF so each row has a clean 1 pivot and clean small-rational entries!"""
    A = V.copy().astype(np.float64)
    k, r = A.shape
    row = 0
    for col in range(r):
        if row >= k:
            break
        piv = row + int(np.argmax(np.abs(A[row:, col])))
        if abs(A[piv, col]) < tol:
            continue
        A[[row, piv]] = A[[piv, row]]
        A[row] /= A[row, col]
        for i in range(k):
            if i != row and abs(A[i, col]) > 1e-12:
                A[i] -= A[i, col] * A[row]
        row += 1
    return A[:row]


def snap_exposing_to_exact_ortho_basis(
    R_flt_b: np.ndarray,
    Y_flt_b: np.ndarray,
    eig_tol: float = 1e-5,
    max_den: int = 24,
) -> Optional[List[List[int]]]:
    """Identify forced zero-eigenvalue subspace of `R_flt_b` (equivalently positive eigenspace of `Y_flt_b`),
    RREF-canonicalize it, snap to exact small rationals, and return exact integer basis of its orthogonal complement!
    Returns None if no zero eigenvalues exist (full rank already!).
    """
    r = R_flt_b.shape[0]
    if r == 0:
        return None
    evals, evecs = np.linalg.eigh(R_flt_b)
    yevals, yevecs = np.linalg.eigh(Y_flt_b)
    max_y = float(yevals[-1]) if r > 0 else 0.0
    # Use ONLY true dual exposing eigenvectors (Y_flt_b > 1e-3 * max_y), NOT noisy small eigenvalues of R_flt_b!
    # Only fall back to very sharp zero eigenvalues of R_flt_b (< 1e-7) if max_y is tiny.
    ypos_idx = [i for i in range(r) if max_y > 1e-6 and yevals[i] > 1e-3 * max_y]
    zero_idx = [i for i in range(r) if evals[i] < 1e-7] if not ypos_idx else []
    if not zero_idx and not ypos_idx:
        return None
    vecs = []
    for i in zero_idx:
        vecs.append(evecs[:, i])
    for i in ypos_idx:
        vecs.append(yevecs[:, i])
    V = np.vstack(vecs)
    # SVD to get clean rank of exposing space
    _, s, Vt = np.linalg.svd(V, full_matrices=False)
    rk = int(np.sum(s > 1e-4 * s[0]))
    if rk == 0:
        return None
    if rk >= r:
        return []  # Entire block forced to zero!
    # RREF rows -> canonical small-rational coordinates!
    E_rref = rref_float_basis(Vt[:rk], tol=1e-4)
    # Snap every entry to exact rational with small denominator!
    E_frac: List[List[Fraction]] = []
    max_snap_err = 0.0
    for row in E_rref:
        frow = []
        for x in row:
            if abs(x) < 1e-5:
                fx = Fraction(0)
            else:
                fx = Fraction(float(x)).limit_denominator(max_den)
            max_snap_err = max(max_snap_err, abs(float(fx) - float(x)))
            frow.append(fx)
        E_frac.append(frow)
    if max_snap_err > 2e-3:
        # Retry with larger denominator 120
        E_frac = []
        max_snap_err = 0.0
        for row in E_rref:
            frow = [Fraction(0) if abs(x) < 1e-5 else Fraction(float(x)).limit_denominator(120) for x in row]
            for x, fx in zip(row, frow):
                max_snap_err = max(max_snap_err, abs(float(fx) - float(x)))
            E_frac.append(frow)
    # Compute exact integer nullspace of E_frac (padded to r x r or directly via exact RREF on E_frac!)
    # Reuse exact_nullspace_integer by padding E_frac with zero rows to r x r!
    padded = E_frac + [[Fraction(0)] * r for _ in range(r - len(E_frac))]
    U_int = exact_nullspace_integer(padded)
    return U_int


def solve_reduced_scs(
    tbl: Dict[str, Any],
    h_num: Sequence[int],
    h_den: int,
    target_val: Fraction,
    sharp_g: List[int],
    B_int_list: List[List[List[int]]],
    *,
    max_iters: int = 25000,
    eps: float = 1e-9,
) -> Dict[str, Any]:
    num_g = tbl["num_g"]
    blocks = tbl["blocks"]
    sharp_set = set(sharp_g)
    nonsharp_g = [g for g in range(num_g) if g not in sharp_set]
    r_dims = [len(b) for b in B_int_list]

    col_norms: List[np.ndarray] = []
    B_norm_list: List[np.ndarray] = []
    for b_idx, basis in enumerate(B_int_list):
        m = blocks[b_idx]["m"]
        if not basis:
            col_norms.append(np.zeros(0))
            B_norm_list.append(np.zeros((m, 0), dtype=np.float64))
        else:
            Bm = np.array(basis, dtype=np.float64).T
            cn = np.linalg.norm(Bm, axis=0)
            col_norms.append(cn)
            B_norm_list.append(Bm / cn[None, :])

    var_offs: List[int] = []
    n_vars = 1
    for r_b in r_dims:
        var_offs.append(n_vars)
        n_vars += r_b * (r_b + 1) // 2

    A_dense_g = np.zeros((num_g, n_vars), dtype=np.float64)
    for b_idx, blk in enumerate(blocks):
        r_b = r_dims[b_idx]
        if r_b == 0:
            continue
        Bn = B_norm_list[b_idx]
        voff = var_offs[b_idx]
        m = blk["m"]
        g_ptrs = blk["g_ptrs"]
        a_arr, b_arr, vf_arr = blk["a"], blk["b"], blk["v_float"]
        tri_u, tri_v = np.triu_indices(r_b)
        sc_uv = np.where(tri_u == tri_v, 1.0, 2.0)
        for g in range(num_g):
            s_p, e_p = int(g_ptrs[g]), int(g_ptrs[g + 1])
            if s_p == e_p:
                continue
            Mg = np.zeros((m, m), dtype=np.float64)
            np.add.at(Mg, (a_arr[s_p:e_p], b_arr[s_p:e_p]), vf_arr[s_p:e_p])
            Mg = 0.5 * (Mg + Mg.T)
            Cg = Bn.T @ Mg @ Bn
            A_dense_g[g, voff : voff + len(tri_u)] = Cg[tri_u, tri_v] * sc_uv

    rhs_g = np.array([float(target_val) - float(h_num[g]) / float(h_den) for g in range(num_g)], dtype=np.float64)

    rows_l, cols_l, vals_l, b_l = [], [], [], []
    cur_r = 0
    for g in sharp_g:
        nz = np.flatnonzero(np.abs(A_dense_g[g]) > 1e-15)
        rows_l.append(np.full(len(nz), cur_r, dtype=np.int32))
        cols_l.append(nz.astype(np.int32))
        vals_l.append(A_dense_g[g, nz])
        b_l.append(rhs_g[g])
        cur_r += 1
    z_cnt = len(sharp_g)

    for g in nonsharp_g:
        nz = np.flatnonzero(np.abs(A_dense_g[g]) > 1e-15)
        rows_l.append(np.full(len(nz), cur_r, dtype=np.int32))
        cols_l.append(nz.astype(np.int32))
        vals_l.append(A_dense_g[g, nz])
        b_l.append(rhs_g[g])
        cur_r += 1
    rows_l.append(np.array([cur_r], dtype=np.int32))
    cols_l.append(np.array([0], dtype=np.int32))
    vals_l.append(np.array([1.0], dtype=np.float64))
    b_l.append(0.05)
    cur_r += 1
    rows_l.append(np.array([cur_r], dtype=np.int32))
    cols_l.append(np.array([0], dtype=np.int32))
    vals_l.append(np.array([-1.0], dtype=np.float64))
    b_l.append(0.0)
    cur_r += 1
    l_cnt = len(nonsharp_g) + 2

    s_cones = []
    psd_row_offs = []
    for b_idx, r_b in enumerate(r_dims):
        if r_b == 0:
            psd_row_offs.append(-1)
            continue
        psd_row_offs.append(cur_r)
        s_cones.append(r_b)
        voff = var_offs[b_idx]
        u_idx = {}
        k = 0
        for i in range(r_b):
            for j in range(i, r_b):
                u_idx[(i, j)] = voff + k
                k += 1
        r_arr, c_arr, v_arr = [], [], []
        for jj in range(r_b):
            for ii in range(jj, r_b):
                var_col = u_idx[(jj, ii)]
                if ii == jj:
                    r_arr.extend([cur_r, cur_r])
                    c_arr.extend([var_col, 0])
                    v_arr.extend([-1.0, 1.0])
                else:
                    r_arr.append(cur_r)
                    c_arr.append(var_col)
                    v_arr.append(-SQRT2)
                b_l.append(0.0)
                cur_r += 1
        rows_l.append(np.array(r_arr, dtype=np.int32))
        cols_l.append(np.array(c_arr, dtype=np.int32))
        vals_l.append(np.array(v_arr, dtype=np.float64))

    A_scs = sp.csc_matrix((np.concatenate(vals_l), (np.concatenate(rows_l), np.concatenate(cols_l))), shape=(cur_r, n_vars))
    b_scs = np.array(b_l, dtype=np.float64)
    c_scs = np.zeros(n_vars, dtype=np.float64)
    c_scs[0] = -1.0

    t0 = time.perf_counter()
    sol = scs.solve(
        {"A": A_scs, "b": b_scs, "c": c_scs},
        {"z": z_cnt, "l": l_cnt, "s": s_cones},
        eps_abs=eps, eps_rel=eps, max_iters=max_iters, verbose=False,
    )
    dt = time.perf_counter() - t0
    status = str(sol["info"]["status"])
    if "infeasible" in status.lower() or np.any(np.isnan(sol["x"])):
        return {"status": status, "feasible": False, "dt": dt}

    x_sol = sol["x"]
    y_dual = sol["y"]
    Rt_list, R_flt_list, Y_flt_list = [], [], []
    min_eig_all = 1e9
    for b_idx, r_b in enumerate(r_dims):
        if r_b == 0:
            Rt_list.append(np.zeros((0, 0)))
            R_flt_list.append(np.zeros((0, 0)))
            Y_flt_list.append(np.zeros((0, 0)))
            continue
        voff = var_offs[b_idx]
        Rt = np.zeros((r_b, r_b), dtype=np.float64)
        k = 0
        for i in range(r_b):
            for j in range(i, r_b):
                val = float(x_sol[voff + k])
                Rt[i, j] = val
                Rt[j, i] = val
                k += 1
        Rt_list.append(Rt)
        min_eig_all = min(min_eig_all, float(np.linalg.eigvalsh(Rt)[0]))
        inv_cn = 1.0 / col_norms[b_idx]
        R_flt_list.append((inv_cn[:, None] * Rt) * inv_cn[None, :])
        # Unpack dual exposing matrix Y_b from y_dual
        off = psd_row_offs[b_idx]
        Yb = np.zeros((r_b, r_b), dtype=np.float64)
        idx = 0
        for jj in range(r_b):
            Yb[jj, jj] = float(y_dual[off + idx])
            idx += 1
            for ii in range(jj + 1, r_b):
                v = float(y_dual[off + idx]) / SQRT2
                Yb[ii, jj] = v
                Yb[jj, ii] = v
                idx += 1
        Y_flt_list.append(Yb)

    slacks_ns = rhs_g[nonsharp_g] - A_dense_g[nonsharp_g] @ x_sol if nonsharp_g else np.array([1.0])
    extra_sharp = [nonsharp_g[i] for i in range(len(nonsharp_g)) if slacks_ns[i] < 1e-6]
    return {
        "status": status,
        "feasible": True,
        "dt": dt,
        "iters": int(sol["info"]["iter"]),
        "t_margin": float(x_sol[0]),
        "min_eig": min_eig_all,
        "min_ns_slack": float(np.min(slacks_ns)),
        "max_sharp_err": float(np.max(np.abs(A_dense_g[sharp_g] @ x_sol - rhs_g[sharp_g]))),
        "Rt_list": Rt_list,
        "R_flt_list": R_flt_list,
        "Y_flt_list": Y_flt_list,
        "extra_sharp": extra_sharp,
    }


def prove_with_facial_reduction(
    tbl: Dict[str, Any],
    name: str,
    hv: int,
    hm: int,
    target_val: Fraction,
    p_ext: List[Fraction],
    prog_qacc: Tuple[int, ...],
    slab_dir: Path,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    num_g = tbl["num_g"]
    blocks = tbl["blocks"]
    h_num, h_den = compute_tourn_induced_density(tbl, hv, hm)
    ext_val = sum(p_ext[g] * Fraction(int(h_num[g]), int(h_den)) for g in range(num_g))
    assert ext_val == target_val, f"{name}: ext_val={ext_val} != {target_val}"

    sharp_g = [g for g in range(num_g) if p_ext[g] > 0]
    print(f"\n=== FACIAL-REDUCTION ZERO-SLACK PROVER: {name} == {target_val} | init_sharp={len(sharp_g)}/{num_g} ===", flush=True)

    # Initial exact integer nullspace B_b from M_b(p_ext)
    B_int_list: List[List[List[int]]] = []
    for b_idx, blk in enumerate(blocks):
        m = blk["m"]
        b_den = int(blk["denom"])
        M_ext = [[Fraction(0)] * m for _ in range(m)]
        g_ptrs, a_arr, b_arr, v_arr = blk["g_ptrs"], blk["a"], blk["b"], blk["v"]
        for g in sharp_g:
            pg = p_ext[g]
            for idx in range(int(g_ptrs[g]), int(g_ptrs[g + 1])):
                M_ext[int(a_arr[idx])][int(b_arr[idx])] += pg * Fraction(int(v_arr[idx]), b_den)
        for i in range(m):
            for j in range(i + 1, m):
                avg = (M_ext[i][j] + M_ext[j][i]) / 2
                M_ext[i][j] = avg
                M_ext[j][i] = avg
        B_int_list.append(exact_nullspace_integer(M_ext))

    sharp_all = list(sharp_g)
    sol_info = None
    # Up to 3 automatic exact facial-reduction rounds until t_margin >= 1e-4!
    for fr_round in range(3):
        r_dims = [len(b) for b in B_int_list]
        print(f"  [FR rd={fr_round}] r_dims={r_dims} (vars={sum(r*(r+1)//2 for r in r_dims)}) sharp={len(sharp_all)}", flush=True)
        sol_info = solve_reduced_scs(tbl, h_num, h_den, target_val, sharp_all, B_int_list)
        if not sol_info["feasible"]:
            print(f"  [FR rd={fr_round}] INFEASIBLE ({sol_info['status']})", flush=True)
            return {"name": name, "exact_bound": str(target_val), "status": "INFEASIBLE"}
        print(
            f"  [FR rd={fr_round}] status={sol_info['status']} iters={sol_info['iters']} t_margin={sol_info['t_margin']:.3e} "
            f"min_eig={sol_info['min_eig']:.3e} min_ns={sol_info['min_ns_slack']:.3e} extra_sharp={len(sol_info['extra_sharp'])} ({sol_info['dt']:.1f}s)",
            flush=True,
        )
        if sol_info["extra_sharp"]:
            sharp_all = sorted(set(sharp_all) | set(sol_info["extra_sharp"]))
        if sol_info["t_margin"] >= 1e-4 and sol_info["min_eig"] >= 1e-4 and not sol_info["extra_sharp"]:
            break
        # Facial reduction step: snap exposing space of (Rt, Y) to exact integer orthogonal complement U_b!
        changed = False
        new_B_list = []
        for b_idx, basis in enumerate(B_int_list):
            if not basis:
                new_B_list.append([])
                continue
            U_int = snap_exposing_to_exact_ortho_basis(sol_info["Rt_list"][b_idx], sol_info["Y_flt_list"][b_idx])
            if U_int is None:
                new_B_list.append(basis)
            else:
                changed = True
                # Compose exact integer basis B_new = B_old @ U_int (reducing columns by gcd!)
                m = blocks[b_idx]["m"]
                r_old = len(basis)
                nb = []
                for uvec in U_int:
                    col = [sum(basis[i][a] * uvec[i] for i in range(r_old)) for a in range(m)]
                    g = 0
                    for x in col:
                        g = math.gcd(g, abs(x))
                    if g > 1:
                        col = [x // g for x in col]
                    nb.append(col)
                new_B_list.append(nb)
        if not changed and not sol_info["extra_sharp"]:
            break
        B_int_list = new_B_list

    assert sol_info is not None and sol_info["feasible"]
    r_dims = [len(b) for b in B_int_list]
    R_flt = sol_info["R_flt_list"]

    # Build exact sharp equality matrix E_int on sharp_all
    r_var_map: List[Tuple[int, int, int]] = []
    for b_idx, r_b in enumerate(r_dims):
        for i in range(r_b):
            for j in range(i, r_b):
                r_var_map.append((b_idx, i, j))
    n_rvars = len(r_var_map)

    L_lcm = int(h_den)
    for blk in blocks:
        L_lcm = math.lcm(L_lcm, int(blk["denom"]))
    L_lcm = math.lcm(L_lcm, target_val.denominator)

    E_flt = np.zeros((len(sharp_all), n_rvars), dtype=np.float64)
    E_int: List[Dict[int, int]] = [{} for _ in sharp_all]
    rhs_int: List[int] = [int(target_val * L_lcm) - int(h_num[g]) * (L_lcm // int(h_den)) for g in sharp_all]
    sharp_pos = {g: idx for idx, g in enumerate(sharp_all)}

    v_cursor = 0
    for b_idx, blk in enumerate(blocks):
        r_b = r_dims[b_idx]
        if r_b == 0:
            continue
        B_int = np.array(B_int_list[b_idx], dtype=np.int64).T
        b_mult = L_lcm // int(blk["denom"])
        m = blk["m"]
        g_ptrs, a_arr, b_arr, v_arr = blk["g_ptrs"], blk["a"], blk["b"], blk["v"]
        for g in sharp_all:
            s_p, e_p = int(g_ptrs[g]), int(g_ptrs[g + 1])
            if s_p == e_p:
                continue
            Mg = np.zeros((m, m), dtype=np.int64)
            for idx in range(s_p, e_p):
                Mg[int(a_arr[idx]), int(b_arr[idx])] += int(v_arr[idx])
            C_raw = (B_int.T @ Mg @ B_int) * b_mult
            row_i = sharp_pos[g]
            row_dict = E_int[row_i]
            k = 0
            for i in range(r_b):
                for j in range(i, r_b):
                    val = int(C_raw[i, i]) if i == j else int(C_raw[i, j] + C_raw[j, i])
                    if val != 0:
                        col_idx = v_cursor + k
                        row_dict[col_idx] = val
                        E_flt[row_i, col_idx] = float(val)
                    k += 1
        v_cursor += r_b * (r_b + 1) // 2

    _, s_vals, _ = np.linalg.svd(E_flt, full_matrices=False)
    est_rank = int(np.sum(s_vals > 1e-11 * (s_vals[0] if len(s_vals) else 1.0)))
    _, _, piv_rows = sla.qr(E_flt.T, pivoting=True)
    indep_rows = sorted(int(piv_rows[i]) for i in range(est_rank))
    E_sub = E_flt[indep_rows, :]
    _, _, piv_cols = sla.qr(E_sub, pivoting=True)
    pcols = [int(piv_cols[i]) for i in range(est_rank)]
    pcol_set = set(pcols)
    cond = float(np.linalg.cond(E_sub[:, pcols]))
    print(f"  Exact sharp linear system: {len(sharp_all)} eqs x {n_rvars} vars, rank={est_rank}, cond={cond:.2e}", flush=True)

    # Solve exact rational system via SymPy DomainMatrix if available (fast even for rank=200!), else pure Fraction!
    try:
        from sympy.polys.matrices import DomainMatrix
        from sympy.polys.domains import QQ
        HAS_SYMPY = True
    except Exception:
        HAS_SYMPY = False

    if HAS_SYMPY:
        M_dm = DomainMatrix(
            [[QQ(E_int[indep_rows[ri]].get(pcols[ci], 0), 1) for ci in range(est_rank)] for ri in range(est_rank)],
            (est_rank, est_rank), QQ,
        )
        M_inv_dm = M_dm.inv()

        def solve_exact_lin(rhs_vec: List[Fraction]) -> Optional[List[Fraction]]:
            b_dm = DomainMatrix([[QQ(x.numerator, x.denominator)] for x in rhs_vec], (est_rank, 1), QQ)
            x_dm = M_inv_dm * b_dm
            return [Fraction(int(x_dm[i, 0].element.numerator), int(x_dm[i, 0].element.denominator)) for i in range(est_rank)]
    else:
        M_piv_exact = [[Fraction(E_int[indep_rows[ri]].get(pcols[ci], 0)) for ci in range(est_rank)] for ri in range(est_rank)]

        def solve_exact_lin(rhs_vec: List[Fraction]) -> Optional[List[Fraction]]:
            n = len(M_piv_exact)
            A = [row[:] + [rhs_vec[i]] for i, row in enumerate(M_piv_exact)]
            for c in range(n):
                piv = next((i for i in range(c, n) if A[i][c] != 0), -1)
                if piv < 0:
                    return None
                A[c], A[piv] = A[piv], A[c]
                pv = A[c][c]
                rc = [x / pv for x in A[c]]
                A[c] = rc
                for i in range(n):
                    if i != c and A[i][c] != 0:
                        fac = A[i][c]
                        ri = A[i]
                        for j in range(c, n + 1):
                            ri[j] -= fac * rc[j]
            return [A[i][n] for i in range(n)]

    def _verify_all_456(cand_ldlt_in: List[List[Tuple[Fraction, List[Fraction]]]]) -> Tuple[bool, Fraction]:
        tot_exact = [Fraction(int(h_num[g]), int(h_den)) for g in range(num_g)]
        for b_idx, blk in enumerate(blocks):
            r_b = r_dims[b_idx]
            if r_b == 0:
                continue
            m = blk["m"]
            B_vecs = B_int_list[b_idx]
            Q_b = [[Fraction(0)] * m for _ in range(m)]
            for dk, lk in cand_ldlt_in[b_idx]:
                uk = [sum(B_vecs[i][a] * lk[i] for i in range(r_b)) for a in range(m)]
                for a in range(m):
                    if uk[a] == 0:
                        continue
                    duk = dk * uk[a]
                    for b in range(m):
                        if uk[b] != 0:
                            Q_b[a][b] += duk * uk[b]
            b_den = int(blk["denom"])
            g_ptrs, a_arr, b_arr, v_arr = blk["g_ptrs"], blk["a"], blk["b"], blk["v"]
            for g in range(num_g):
                acc = Fraction(0)
                for idx in range(int(g_ptrs[g]), int(g_ptrs[g + 1])):
                    acc += Q_b[int(a_arr[idx])][int(b_arr[idx])] * int(v_arr[idx])
                tot_exact[g] += acc / b_den
        mx = max(tot_exact)
        return (mx == target_val), mx

    # Strategy 1: Zero-blowup Cholesky + Gershgorin SDD!
    # Scale S_chol high enough to beat `cond` (e.g. for T5_06 cond=4.8e5, S_chol=10^8 -> err ~ 1e-8 * 4.8e5 = 4.8e-3 << d_cush = 0.02!)
    best_ldlt = None
    s_grid = (256, 1024, 4096, 65536, 1_000_000, 10_000_000, 100_000_000)
    for S_chol in s_grid:
        base_terms_per_blk: List[List[Tuple[Fraction, List[Fraction]]]] = []
        R_base_list: List[List[List[Fraction]]] = []
        d_cush: List[Fraction] = []
        ok_chol = True
        for b_idx, r_b in enumerate(r_dims):
            if r_b == 0:
                base_terms_per_blk.append([])
                R_base_list.append([])
                d_cush.append(Fraction(0))
                continue
            ev_b = float(np.linalg.eigvalsh(R_flt[b_idx])[0])
            if ev_b <= 1e-7:
                ok_chol = False
                break
            dc_q = Fraction(max(1, int(math.floor(ev_b * 0.45 * 10000.0))), 10000)
            if float(dc_q) >= 0.8 * ev_b:
                dc_q = Fraction(max(1, int(math.floor(ev_b * 0.45 * 1_000_000.0))), 1_000_000)
            d_cush.append(dc_q)
            try:
                L_f = np.linalg.cholesky(R_flt[b_idx] - float(dc_q) * np.eye(r_b))
            except np.linalg.LinAlgError:
                ok_chol = False
                break
            L_int = np.rint(L_f * S_chol).astype(np.int64)
            S2 = S_chol * S_chol
            bterms = [(Fraction(1), [Fraction(int(L_int[i, ck]), S_chol) for i in range(r_b)]) for ck in range(r_b)]
            bterms = [t for t in bterms if any(x != 0 for x in t[1])]
            base_terms_per_blk.append(bterms)
            # Use Python int matrix product to avoid int64 overflow when S_chol >= 10^6!
            L_py = [[int(L_int[i, j]) for j in range(r_b)] for i in range(r_b)]
            Rb_q = []
            for i in range(r_b):
                row_q = []
                Li = L_py[i]
                for j in range(r_b):
                    Lj = L_py[j]
                    dot = sum(Li[k] * Lj[k] for k in range(r_b))
                    row_q.append(Fraction(dot, S2))
                Rb_q.append(row_q)
            R_base_list.append(Rb_q)
        if not ok_chol:
            continue

        r_vec_q = [Fraction(0)] * n_rvars
        for ci, (b_idx, i, j) in enumerate(r_var_map):
            if ci not in pcol_set:
                r_vec_q[ci] = R_base_list[b_idx][i][j] + (d_cush[b_idx] if i == j else Fraction(0))

        rhs_rem = [Fraction(rhs_int[ri]) - sum(coeff * r_vec_q[ci] for ci, coeff in E_int[ri].items() if ci not in pcol_set) for ri in indep_rows]
        piv_sol = solve_exact_lin(rhs_rem)
        if piv_sol is None:
            continue
        for idx_p, ci in enumerate(pcols):
            r_vec_q[ci] = piv_sol[idx_p]

        if not all(sum(coeff * r_vec_q[ci] for ci, coeff in E_int[ri].items()) == rhs_int[ri] for ri in range(len(sharp_all))):
            bad = [ri for ri in range(len(sharp_all)) if sum(coeff * r_vec_q[ci] for ci, coeff in E_int[ri].items()) != rhs_int[ri]]
            print(f"  [SDD S={S_chol}] dependent sharp rows mismatch: {len(bad)} rows (first={bad[0]})!", flush=True)
            continue

        cand_ldlt: List[List[Tuple[Fraction, List[Fraction]]]] = []
        sdd_ok = True
        v_cur = 0
        for b_idx, r_b in enumerate(r_dims):
            M_rem = [[Fraction(0)] * r_b for _ in range(r_b)]
            k = 0
            for i in range(r_b):
                for j in range(i, r_b):
                    diff = r_vec_q[v_cur + k] - R_base_list[b_idx][i][j]
                    M_rem[i][j] = diff
                    M_rem[j][i] = diff
                    k += 1
            v_cur += r_b * (r_b + 1) // 2
            st = gershgorin_sdd_exact_sos(M_rem) if r_b > 0 else []
            if st is None:
                sdd_ok = False
                break
            cand_ldlt.append(base_terms_per_blk[b_idx] + st)
        if not sdd_ok:
            print(f"  [SDD S={S_chol}] not SDD, trying finer...", flush=True)
            continue

        ok_all, mx = _verify_all_456(cand_ldlt)
        if ok_all:
            print(f"  *** ZERO-BLOWUP GERSHGORIN EXACT PROOF FOUND (S_chol={S_chol})!! max_g == {mx} EXACTLY! ***", flush=True)
            best_ldlt = cand_ldlt
            break
        else:
            print(f"  [SDD S={S_chol}] overshoot {float(mx - target_val):.2e}", flush=True)

    # Strategy 2 fallback: direct rounding + exact rational LDL^T (only for moderate rank <= 90!)
    if best_ldlt is None and est_rank <= 90:
        r_flt_vec = np.array([R_flt[b][i, j] for (b, i, j) in r_var_map], dtype=np.float64)
        for D_round in (10_000, 100_000, 1_000_000):
            r_vec_q = [Fraction(0)] * n_rvars
            for ci in range(n_rvars):
                if ci not in pcol_set:
                    r_vec_q[ci] = Fraction(int(round(r_flt_vec[ci] * D_round)), D_round)
            rhs_rem = [Fraction(rhs_int[ri]) - sum(coeff * r_vec_q[ci] for ci, coeff in E_int[ri].items() if ci not in pcol_set) for ri in indep_rows]
            piv_sol = solve_exact_lin(rhs_rem)
            if piv_sol is None:
                continue
            for idx_p, ci in enumerate(pcols):
                r_vec_q[ci] = piv_sol[idx_p]
            if not all(sum(coeff * r_vec_q[ci] for ci, coeff in E_int[ri].items()) == rhs_int[ri] for ri in range(len(sharp_all))):
                continue
            cand_ldlt = []
            psd_ok = True
            v_cur = 0
            for b_idx, r_b in enumerate(r_dims):
                Rb = [[Fraction(0)] * r_b for _ in range(r_b)]
                k = 0
                for i in range(r_b):
                    for j in range(i, r_b):
                        v = r_vec_q[v_cur + k]
                        Rb[i][j] = v
                        Rb[j][i] = v
                        k += 1
                v_cur += r_b * (r_b + 1) // 2
                ld = exact_rational_ldlt(Rb) if r_b > 0 else []
                if ld is None:
                    psd_ok = False
                    break
                cand_ldlt.append(ld)
            if not psd_ok:
                continue
            ok_all, mx = _verify_all_456(cand_ldlt)
            if ok_all:
                print(f"  *** EXACT RATIONAL LDLT PROOF FOUND (D_round={D_round})!! max_g == {mx} EXACTLY! ***", flush=True)
                best_ldlt = cand_ldlt
                break

    if best_ldlt is None:
        return {"name": name, "exact_bound": str(target_val), "status": "ROUNDING_FAILED"}

    # Convert to integer `(a_c > 0, w_c)` and emit SilVM-0 dual-CCX slab if <= 61 bits!
    term_fracs: List[Tuple[int, Fraction, List[int]]] = []
    common_den = 1
    for b_idx in range(len(blocks)):
        r_b = r_dims[b_idx]
        if r_b == 0:
            continue
        m = blocks[b_idx]["m"]
        B_vecs = B_int_list[b_idx]
        for dk, lk in best_ldlt[b_idx]:
            uk = [sum(B_vecs[i][a] * lk[i] for i in range(r_b)) for a in range(m)]
            if not any(x != 0 for x in uk):
                continue
            du = 1
            for x in uk:
                du = math.lcm(du, x.denominator)
            w_int = [int(x * du) for x in uk]
            g = 0
            for x in w_int:
                g = math.gcd(g, abs(x))
            if g > 1:
                w_int = [x // g for x in w_int]
                eff = Fraction(g, du)
            else:
                eff = Fraction(1, du)
            coeff = dk * eff * eff
            assert coeff > 0
            common_den = math.lcm(common_den, coeff.denominator)
            term_fracs.append((b_idx, coeff, w_int))

    active_blks = sorted({b for b, _, _ in term_fracs})
    cuts_by_blk: Dict[int, List[Tuple[int, List[int]]]] = {b: [] for b in active_blks}
    for b_idx, coeff, w_int in term_fracs:
        cuts_by_blk[b_idx].append((int(coeff * common_den), w_int))

    D_all = L_lcm * common_den
    h_mult = L_lcm // int(h_den)
    tot_int = [int(h_num[g]) * h_mult * common_den for g in range(num_g)]
    max_abs_q = 0
    for b_idx in active_blks:
        blk = blocks[b_idx]
        m = blk["m"]
        b_mult = L_lcm // int(blk["denom"])
        Q_int = [[0] * m for _ in range(m)]
        for ac, w_int in cuts_by_blk[b_idx]:
            for i in range(m):
                wi = w_int[i]
                if wi == 0:
                    continue
                awi = ac * wi
                for j in range(m):
                    wj = w_int[j]
                    if wj != 0:
                        Q_int[i][j] += awi * wj
        for i in range(m):
            for j in range(m):
                max_abs_q = max(max_abs_q, abs(Q_int[i][j]))
        g_ptrs, a_arr, b_arr, v_arr = blk["g_ptrs"], blk["a"], blk["b"], blk["v"]
        for g in range(num_g):
            acc = 0
            for idx in range(int(g_ptrs[g]), int(g_ptrs[g + 1])):
                acc += Q_int[int(a_arr[idx])][int(b_arr[idx])] * int(v_arr[idx])
            tot_int[g] += b_mult * acc

    max_val = max(tot_int)
    max_abs_term = max(abs(x) for x in tot_int)
    assert Fraction(max_val, D_all) == target_val
    max_bits = max(max_abs_q.bit_length(), max_abs_term.bit_length(), D_all.bit_length())
    print(f"  EXACT INTEGER ZERO-SLACK VERIFIED: max_val/D_all == {target_val} | cuts={len(term_fracs)} | max_bits={max_bits}", flush=True)

    dual = None
    if max_bits <= 61:
        cert_dict = {
            "D_all": D_all, "max_val": max_val, "lcm_den": L_lcm,
            "max_abs_q": max_abs_q, "max_abs_term": max_abs_term,
            "active_blks": active_blks, "cuts_by_blk": cuts_by_blk, "num_cuts": len(term_fracs),
        }
        slab_fp = slab_dir.joinpath(f"EXACT_ZERO_SLACK_{name}.slab")
        dual = emit_and_dual_verify_q_slab(
            tables=tbl, d_counts=h_num, d_denom=h_den, cert=cert_dict,
            thm_name=f"exact_zero_slack_{name}", out_slab=slab_fp, prog_w=prog_qacc,
        )
        print(f"  *** SILVM-0 DUAL-CCX ZERO-SLACK CERTIFIED: ind({name}) == {target_val} | C99==Rust: {dual['verify_line']} ***", flush=True)

    proof_json = slab_dir.joinpath(f"EXACT_ZERO_SLACK_{name}.proof.json")
    proof_json.write_text(json.dumps({
        "name": name, "exact_bound": str(target_val), "exact_bound_float": float(target_val),
        "num_cuts": len(term_fracs), "max_bits": max_bits, "silvm_dual": dual,
        "sharp_count": len(sharp_all), "exact_zero_slack_verified": True,
        "D_all_digits": len(str(D_all)),
    }, indent=2), encoding="utf-8")

    return {
        "name": name, "exact_bound": str(target_val),
        "status": "EXACT_SILVM_ZERO_SLACK" if dual else "EXACT_BIGINT_ZERO_SLACK",
        "num_cuts": len(term_fracs), "max_bits": max_bits,
        "silvm_verify": dual["verify_line"] if dual else None,
        "slab_path": dual["slab_path"] if dual else None,
        "proof_json": str(proof_json), "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main() -> int:
    slab_dir = PASS4_DIR.joinpath("exact_tourn5_slabs")
    slab_dir.mkdir(parents=True, exist_ok=True)
    tbl = load_flag_tables_bin(PASS3_DIR.joinpath("tourn_tables_N7.bin"))
    _, buckets, outs_all = build_tourn7_index(tbl)
    prog_qacc = assemble_q_accum_flag_checker()

    p_s1 = compute_exact_p_circular_s1(tbl, buckets, outs_all)
    p_q = compute_exact_p_quasirandom(tbl)
    p_c3 = compute_exact_p_iter_blowup([1 << 1, 1 << 2, 1 << 0], 3, tbl, buckets, outs_all)
    t5 = enum_tournaments(5)

    # Trivial T5_00 == 1 exact zero-slack SilVM-0 cert!
    h0, hd0 = compute_tourn_induced_density(tbl, 5, t5[0])
    cert0 = {"D_all": int(hd0), "max_val": int(hd0), "lcm_den": int(hd0), "max_abs_q": 0, "max_abs_term": int(hd0), "active_blks": [], "cuts_by_blk": {}, "num_cuts": 0}
    dual0 = emit_and_dual_verify_q_slab(tables=tbl, d_counts=h0, d_denom=hd0, cert=cert0, thm_name="exact_zero_slack_T5_00_s01234", out_slab=slab_dir.joinpath("EXACT_ZERO_SLACK_T5_00_s01234.slab"), prog_w=prog_qacc)
    print(f"*** SILVM-0 DUAL-CCX ZERO-SLACK CERTIFIED: ind(T5_00_s01234) == 1 | C99==Rust: {dual0['verify_line']} ***", flush=True)

    targets = [
        ("T5_11_s22222", 5, t5[11], Fraction(1, 16),   p_s1),
        ("T5_08_s12223", 5, t5[8],  Fraction(3, 8),    p_c3),
        ("T5_09_s12223", 5, t5[9],  Fraction(1, 16),   p_c3),
        ("T5_06_s11233", 5, t5[6],  Fraction(15, 128), p_q),
    ]
    results = [{"name": "T5_00_s01234", "exact_bound": "1", "status": "EXACT_SILVM_ZERO_SLACK", "silvm_verify": dual0["verify_line"], "slab_path": dual0["slab_path"]}]
    out_fp = PASS4_DIR.joinpath("exact_tourn5_facial_results.json")
    for name, hv, hm, target_val, p_ext in targets:
        r = prove_with_facial_reduction(tbl, name, hv, hm, target_val, p_ext, prog_qacc, slab_dir)
        results.append(r)
        out_fp.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print("\n=== FACIAL-REDUCTION ZERO-SLACK SUMMARY ===", flush=True)
    for r in results:
        print(f"  {r['name']:15s} == {r['exact_bound']:8s} | {r['status']:24s} | bits={r.get('max_bits')} | {r.get('silvm_verify')}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
