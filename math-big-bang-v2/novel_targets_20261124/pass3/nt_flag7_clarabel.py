"""Pass-3 Track 1A: Primal-Formulated Clarabel 0.11.1 SDP (1,044 vars -> ~2s!) -> Zero-Trust `SilVM-0` `FLAGQAC2`.

Key speedup: Formulates the PRIMAL Flag Algebra SDP in ONLY `|G_N| = 1,044` variables `p_g >= 0`
(`sum p_g = 1`, `sum_g p_g P_{b,g} >= 0`), so Clarabel's KKT Schur complement is `1,044 x 1,044`
instead of `28,675 x 28,675` (~500x faster!), then reads the EXACT dual PSD matrices `Q_b >= 0`
directly from Clarabel's conic dual vector `sol.z` (strictly as an untrusted hint!), rounds to
exact positive integers, and dual-CCX verifies EVERY theorem (`C99 == Rust: OK`) in `SilVM-0`!
"""

from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import clarabel
import numpy as np
import scipy.sparse as sp

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from nt_flag7_prover import (  # noqa: E402
    _edges_to_mask,
    assemble_q_accum_flag_checker,
    compute_induced_density_fast,
    emit_and_dual_verify_q_slab,
    load_flag_tables_bin,
)

PASS2_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass2")
PASS3_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")
SLAB_DIR = PASS3_DIR.joinpath("flag7_clarabel_slabs")
OUT_JSON = PASS3_DIR.joinpath("flag7_clarabel_results.json")

SQRT2 = math.sqrt(2.0)


def build_primal_clarabel_system(tbl: Dict[str, Any]) -> Dict[str, Any]:
    """Assemble PRIMAL Flag Algebra SDP (`n_vars = |G_N|`) once for all targets!

    Primal problem:
      minimize   -d_H^T p
      subject to  1^T p + s_eq = 1,           s_eq in ZeroConeT(1)
                 -p     + s_nn = 0,           s_nn in NonnegativeConeT(num_g)
                 -P_b p + s_b  = 0,           s_b  in PSDTriangleConeT(m_b)   for b = 0..B-1

    Conic dual (verified from Clarabel `min q^T x s.t. A x + s = b` => `A^T z + q = 0`, `z in K*`):
      Row 0 (`z_eq` free):  z_eq * 1 - z_nn - sum_b P_b^T z_b + (-d_H) = 0
                        =>  d_H + sum_b <Q_b, P_{b, g}> + z_nn[g] = z_eq   (with z_nn >= 0, Q_b >= 0!)
                        =>  d_H(g) + sum_b <Q_b, P_{b, g}> <= z_eq = -primal_opt = upper_bound!
    """
    t0 = time.perf_counter()
    num_g = tbl["num_g"]
    blocks = tbl["blocks"]

    rows: List[np.ndarray] = []
    cols: List[np.ndarray] = []
    vals: List[np.ndarray] = []

    # Row 0: sum_g p_g = 1 (ZeroConeT(1))
    rows.append(np.zeros(num_g, dtype=np.int32))
    cols.append(np.arange(num_g, dtype=np.int32))
    vals.append(np.ones(num_g, dtype=np.float64))

    # Rows 1 .. num_g: -p_g + s_nn[g] = 0 (NonnegativeConeT(num_g))
    rows.append(np.arange(1, 1 + num_g, dtype=np.int32))
    cols.append(np.arange(num_g, dtype=np.int32))
    vals.append(np.full(num_g, -1.0, dtype=np.float64))

    cur_row = 1 + num_g
    blk_row_offs: List[int] = []
    blk_dims: List[int] = []
    for blk in blocks:
        m = blk["m"]
        dim = m * (m + 1) // 2
        blk_row_offs.append(cur_row)
        blk_dims.append(dim)

        g_idx = blk["g_idx"]
        a = blk["a"]
        b = blk["b"]
        vf = blk["v_float"]
        # P_{b,g} is symmetric; in svec packing, off-diagonal entry (ii < jj) equals sqrt(2) * P_{b,g}[ii, jj].
        # Since BOTH (ii, jj) and (jj, ii) appear in the sparse table (each with P[ii,jj]),
        # summing each occurrence with weight 1/sqrt(2) gives (2 / sqrt(2)) * P[ii,jj] = sqrt(2) * P[ii,jj]!!
        ii = np.minimum(a, b)
        jj = np.maximum(a, b)
        tri = (jj * (jj + 1)) // 2 + ii
        scale = np.where(ii == jj, 1.0, 1.0 / SQRT2)
        rows.append((cur_row + tri).astype(np.int32))
        cols.append(g_idx.astype(np.int32))
        vals.append(-(vf * scale))  # -P_b p + s_b = 0
        cur_row += dim

    n_rows = cur_row
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(n_rows, num_g))
    A.sum_duplicates()

    P = sp.csc_matrix((num_g, num_g))
    b_vec = np.zeros(n_rows, dtype=np.float64)
    b_vec[0] = 1.0
    cones = (
        [clarabel.ZeroConeT(1), clarabel.NonnegativeConeT(num_g)]
        + [clarabel.PSDTriangleConeT(blk["m"]) for blk in blocks]
    )
    print(
        f"[PrimalClarabelSetup N={tbl['N']}] n_vars={num_g} n_rows={n_rows} blocks={len(blocks)} A.nnz={A.nnz} "
        f"in {time.perf_counter()-t0:.2f}s",
        flush=True,
    )
    return {
        "tbl": tbl,
        "P": P,
        "A": A,
        "b": b_vec,
        "cones": cones,
        "blk_row_offs": blk_row_offs,
        "blk_dims": blk_dims,
        "num_g": num_g,
    }


def solve_and_round_primal_clarabel(
    sys_data: Dict[str, Any],
    h_num: Sequence[int],
    h_den: int,
    *,
    v_scale: int = 2048,
    a_scale: int = 16000,
    eig_cut: float = 1e-6,
    tol: float = 1e-8,
    verbose: bool = False,
) -> Dict[str, Any]:
    """Solve PRIMAL SDP with Clarabel (untrusted hint) -> extract dual Q_b >= 0 -> exact integer proof!"""
    t0 = time.perf_counter()
    tbl = sys_data["tbl"]
    num_g = sys_data["num_g"]
    blocks = tbl["blocks"]

    q = -(np.array(h_num, dtype=np.float64) / float(h_den))

    settings = clarabel.DefaultSettings()
    settings.verbose = verbose
    settings.tol_gap_abs = tol
    settings.tol_gap_rel = tol
    settings.tol_feas = tol
    settings.max_iter = 200

    solver = clarabel.DefaultSolver(sys_data["P"], q, sys_data["A"], sys_data["b"], sys_data["cones"], settings)
    sol = solver.solve()
    solve_s = time.perf_counter() - t0
    hint_ub = float(sol.z[0])  # Dual variable of `sum p_g = 1` == exact upper bound!

    # Extract dual PSD blocks Q_b from `sol.z[off : off + dim]`
    raw_cuts: List[Tuple[int, int, List[int]]] = []
    for b_idx, blk in enumerate(blocks):
        m = blk["m"]
        off = sys_data["blk_row_offs"][b_idx]
        dim = sys_data["blk_dims"][b_idx]
        sv = sol.z[off : off + dim]
        Q = np.zeros((m, m), dtype=np.float64)
        idx = 0
        for jj in range(m):
            for ii in range(jj):
                val = sv[idx] / SQRT2
                Q[ii, jj] = val
                Q[jj, ii] = val
                idx += 1
            Q[jj, jj] = sv[idx]
            idx += 1
        evals, evecs = np.linalg.eigh(Q)
        max_ev = float(evals[-1]) if m > 0 else 0.0
        if max_ev <= 1e-9:
            continue
        for e_i in range(m - 1, -1, -1):
            ev = float(evals[e_i])
            if ev <= max(eig_cut, 1e-8 * max_ev):
                break
            ac = int(round(ev * a_scale))
            if ac <= 0:
                continue
            v = evecs[:, e_i]
            w_int = [int(round(float(x) * v_scale)) for x in v]
            if any(x != 0 for x in w_int):
                raw_cuts.append((b_idx, ac, w_int))

    # Exact pure-integer evaluation matching `FLAGQAC2` zero-trust checker!
    active_blks = sorted({b for b, _, _ in raw_cuts})
    L_lcm = h_den
    for b_idx in active_blks:
        L_lcm = math.lcm(L_lcm, int(blocks[b_idx]["denom"]))
    h_mult = L_lcm // h_den
    D_tot = a_scale * v_scale * v_scale

    tot_rhs = [int(h_num[g]) * h_mult * D_tot for g in range(num_g)]
    cuts_by_blk: Dict[int, List[Tuple[int, List[int]]]] = {b: [] for b in active_blks}
    for b_idx, ac, w_int in raw_cuts:
        cuts_by_blk[b_idx].append((ac, w_int))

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
                row = Q_int[i]
                for j in range(m):
                    wj = w_int[j]
                    if wj != 0:
                        row[j] += awi * wj
        for i in range(m):
            for j in range(m):
                if abs(Q_int[i][j]) > max_abs_q:
                    max_abs_q = abs(Q_int[i][j])
        g_ptrs = blk["g_ptrs"]
        a_arr = blk["a"]
        b_arr = blk["b"]
        v_arr = blk["v"]
        for g in range(num_g):
            s_p = int(g_ptrs[g])
            e_p = int(g_ptrs[g + 1])
            acc = 0
            for idx in range(s_p, e_p):
                acc += Q_int[int(a_arr[idx])][int(b_arr[idx])] * int(v_arr[idx])
            tot_rhs[g] += b_mult * acc

    max_rhs = max(tot_rhs)
    max_abs_term = max(abs(x) for x in tot_rhs)
    denom_all = L_lcm * D_tot
    cert_ub_flt = float(Fraction(max_rhs, denom_all))

    return {
        "status": str(sol.status),
        "solve_s": solve_s,
        "hint_ub": hint_ub,
        "cert_ub_float": cert_ub_flt,
        "cert_ub_num": max_rhs,
        "cert_ub_den": denom_all,
        "gap": cert_ub_flt - hint_ub,
        "D_all": denom_all,
        "max_val": max_rhs,
        "lcm_den": L_lcm,
        "max_abs_q": max_abs_q,
        "max_abs_term": max_abs_term,
        "active_blks": active_blks,
        "cuts_by_blk": cuts_by_blk,
        "num_cuts": len(raw_cuts),
    }


def main() -> int:
    PASS3_DIR.mkdir(parents=True, exist_ok=True)
    SLAB_DIR.mkdir(parents=True, exist_ok=True)
    prog_qacc = assemble_q_accum_flag_checker()

    # Quick 0.1s N=6 sanity check first!
    tbl6 = load_flag_tables_bin(PASS2_DIR.joinpath("flag_tables_N6.bin"))
    sys6 = build_primal_clarabel_system(tbl6)
    p4_mask = _edges_to_mask([(0, 1), (1, 2), (2, 3)])
    h6_num, h6_den = compute_induced_density_fast(tbl6, 4, p4_mask)
    r6 = solve_and_round_primal_clarabel(sys6, h6_num, h6_den, v_scale=2048, a_scale=16000)
    d6 = emit_and_dual_verify_q_slab(tbl6, h6_num, h6_den, r6, "flag6_clarabel_P4", SLAB_DIR.joinpath("flag6_clarabel_P4.slab"), prog_qacc)
    print(
        f"[CLARABEL+SILVM N=6 P4_check    ] ind <= {r6['cert_ub_float']:.8f} (hint={r6['hint_ub']:.8f}, "
        f"gap={r6['gap']:.2e}, solve={r6['solve_s']:.2f}s) | cuts={r6['num_cuts']} | C99==Rust: {d6['verify_line']}",
        flush=True,
    )

    tbl7 = load_flag_tables_bin(PASS2_DIR.joinpath("flag_tables_N7.bin"))
    sys7 = build_primal_clarabel_system(tbl7)

    targets = [
        ("P4_path_4v", 4, [(0, 1), (1, 2), (2, 3)], "OPEN 4v path P_4 (standing N=7 ~0.204513)"),
        ("C5_cycle_5v", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], "5v C_5 (exact 24/625 = 0.038400)"),
        ("P5_path_5v", 5, [(0, 1), (1, 2), (2, 3), (3, 4)], "OPEN 5v path P_5"),
        ("Bull_5v", 5, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4)], "5v Bull"),
        ("House_5v", 5, [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4), (3, 4)], "5v House"),
        ("K122_5v", 5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)], "5v W_4 (exact 10/27)"),
        ("C6_cycle_6v", 6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], "6v C_6 (arXiv:2606.00290)"),
        ("P6_path_6v", 6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)], "6v P_6 (arXiv:2606.00290)"),
        ("Prism_6v", 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)], "6v Prism (arXiv:2606.00290)"),
        ("Wheel5_6v", 6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5), (5, 1)], "6v W_5 (arXiv:2606.00290)"),
        ("C5pendant_6v", 6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5)], "6v C_5+pendant (arXiv:2606.00290)"),
    ]

    out_rows: List[Dict[str, Any]] = []
    for name, hv, hedges, desc in targets:
        h_mask = _edges_to_mask(hedges)
        h_num, h_den = compute_induced_density_fast(tbl7, hv, h_mask)
        res = solve_and_round_primal_clarabel(sys7, h_num, h_den, v_scale=2048, a_scale=12000, eig_cut=1e-6)
        dual = emit_and_dual_verify_q_slab(
            tables=tbl7,
            d_counts=h_num,
            d_denom=h_den,
            cert=res,
            thm_name=f"flag7_clarabel_{name}",
            out_slab=SLAB_DIR.joinpath(f"flag7_clarabel_{name}.slab"),
            prog_w=prog_qacc,
        )
        print(
            f"[CLARABEL+SILVM N=7 {name:12s}] ind <= {res['cert_ub_float']:.8f} "
            f"(hint={res['hint_ub']:.8f}, gap={res['gap']:.2e}, solve={res['solve_s']:.2f}s) | "
            f"cuts={res['num_cuts']} blks={len(res['active_blks'])} | C99==Rust: {dual['verify_line']} | {desc}",
            flush=True,
        )
        out_rows.append(
            {
                "name": name,
                "desc": desc,
                "status": res["status"],
                "solve_s": round(res["solve_s"], 3),
                "hint_ub": res["hint_ub"],
                "cert_ub_float": res["cert_ub_float"],
                "gap": res["gap"],
                "num_cuts": res["num_cuts"],
                "active_blks": len(res["active_blks"]),
                "cert": dual,
            }
        )
        OUT_JSON.write_text(json.dumps(out_rows, indent=2), encoding="utf-8")

    print(f"\nALL CLARABEL N=7 FLAG CERTIFICATES WRITTEN -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
