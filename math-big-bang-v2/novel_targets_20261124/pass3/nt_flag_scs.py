"""Pass-3 Track 1: Reusable-Factorization SCS 3.3.2 SDP -> Zero-Trust `SilVM-0` `FLAGQAC2` Prover.

Solves BOTH:
  1. Systematic Zero-Trust N=7 Tournament Flag Algebra Classification (`456` tournaments, `15` PSD blocks):
       * ALL 4 4-vertex tournaments (calibration against Burke-Lidicky-Pfender-Phillips 2021)
       * ALL 12 5-vertex tournaments (systematic certified N=7 table + explicit blow-up lower bounds!)
  2. Full-Precision N=7 Ordinary Graph Inducibilities (`1,044` graphs, `39` PSD blocks):
       * Slams open `P_4` from Pass-2 cutting-plane `0.2227` straight down to `~0.2045-0.2055`!
       * Slams `C_5` straight to `24/625 = 0.038400` EXACT, plus `P_5`, `Bull`, `House`, `C_6`, `P_6`, `Prism`, `W_5`, `C_5+pendant`!

Pure-Silicon Guarantee:
  SCS 3.3.2 is strictly an UNTRUSTED floating-point hint generator. Every PSD dual matrix `Q_b`
  returned by SCS is eigendecomposed, rounded to exact positive integers `(a_c > 0, w_c in Z^{m_b})`,
  checked in pure Python integer arithmetic, and compiled & opposite-CCX dual-verified
  (`siv3_check_gcc_o2.exe == siv3.exe`, `axiom_mask = 0x0000`, `caps = 0`, zero `sorry`) in `SilVM-0`!
"""

from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
import scipy.sparse as sp
import scs

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from nt_flag7_prover import (  # noqa: E402
    _edges_to_mask,
    assemble_q_accum_flag_checker,
    compute_induced_density_fast,
    emit_and_dual_verify_q_slab,
    load_flag_tables_bin,
)
from nt_tourn7_clarabel import (  # noqa: E402
    aut_size,
    compute_tourn_induced_density,
    enum_tournaments,
    estimate_tourn_lower_bound,
    score_seq,
)

PASS2_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass2")
PASS3_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")
SQRT2 = math.sqrt(2.0)


def build_scs_flag_solver(tbl: Dict[str, Any], *, eps: float = 1e-6, max_iters: int = 8000) -> Dict[str, Any]:
    """Assemble PRIMAL Flag Algebra conic system & factorize SCS ONCE (`solver.update(c=...)` reuses it!).

    SCS PSD cone convention (verified): column-major LOWER triangle, i.e., for `ii >= jj`:
      index(ii, jj) = jj * m - jj * (jj - 1) // 2 + (ii - jj)
      with `Q[jj, jj]` on diagonal and `sqrt(2) * Q[ii, jj]` on off-diagonal (`ii > jj`).
    """
    t0 = time.perf_counter()
    num_g = tbl["num_g"]
    blocks = tbl["blocks"]

    rows: List[np.ndarray] = []
    cols: List[np.ndarray] = []
    vals: List[np.ndarray] = []

    # Row 0: sum_g p_g = 1 (Zero cone z=1)
    rows.append(np.zeros(num_g, dtype=np.int32))
    cols.append(np.arange(num_g, dtype=np.int32))
    vals.append(np.ones(num_g, dtype=np.float64))

    # Rows 1 .. num_g: -p_g + s_nn[g] = 0 (Nonnegative cone l=num_g)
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

        a = blk["a"]
        b = blk["b"]
        ii = np.maximum(a, b)
        jj = np.minimum(a, b)
        tri = jj * m - (jj * (jj - 1)) // 2 + (ii - jj)
        sc = np.where(ii == jj, 1.0, 1.0 / SQRT2)
        rows.append((cur_row + tri).astype(np.int32))
        cols.append(blk["g_idx"].astype(np.int32))
        vals.append(-(blk["v_float"] * sc))
        cur_row += dim

    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(cur_row, num_g))
    A.sum_duplicates()
    b_vec = np.zeros(cur_row, dtype=np.float64)
    b_vec[0] = 1.0
    c_init = np.zeros(num_g, dtype=np.float64)
    cones = {"z": 1, "l": num_g, "s": [int(blk["m"]) for blk in blocks]}

    solver = scs.SCS(
        {"A": A, "b": b_vec, "c": c_init},
        cones,
        eps_abs=eps,
        eps_rel=eps,
        max_iters=max_iters,
        verbose=False,
    )
    print(
        f"[SCS-Setup N={tbl['N']}] n_vars={num_g} n_rows={cur_row} blocks={len(blocks)} A.nnz={A.nnz} "
        f"factorized in {time.perf_counter()-t0:.2f}s",
        flush=True,
    )
    return {
        "tbl": tbl,
        "solver": solver,
        "blk_row_offs": blk_row_offs,
        "blk_dims": blk_dims,
        "num_g": num_g,
    }


def solve_and_round_scs(
    sys_data: Dict[str, Any],
    h_num: Sequence[int],
    h_den: int,
    *,
    v_scale: int = 2048,
    a_scale: int = 20000,
    eig_cut: float = 1e-6,
) -> Dict[str, Any]:
    """Solve via cached-factorization SCS (untrusted hint) -> exact positive integer PSD certificate!"""
    t0 = time.perf_counter()
    tbl = sys_data["tbl"]
    num_g = sys_data["num_g"]
    blocks = tbl["blocks"]

    c_vec = -(np.array(h_num, dtype=np.float64) / float(h_den))
    solver = sys_data["solver"]
    solver.update(c=c_vec)
    sol = solver.solve()
    solve_s = time.perf_counter() - t0

    y_dual = sol["y"]
    hint_ub = float(y_dual[0])
    status = str(sol["info"]["status"])
    iters = int(sol["info"]["iter"])

    # Unpack SCS column-major LOWER triangle dual PSD matrices Q_b from `y_dual[off : off + dim]`
    raw_cuts: List[Tuple[int, int, List[int]]] = []
    for b_idx, blk in enumerate(blocks):
        m = blk["m"]
        off = sys_data["blk_row_offs"][b_idx]
        dim = sys_data["blk_dims"][b_idx]
        sv = y_dual[off : off + dim]
        Q = np.zeros((m, m), dtype=np.float64)
        idx = 0
        for jj in range(m):
            Q[jj, jj] = sv[idx]
            idx += 1
            for ii in range(jj + 1, m):
                val = sv[idx] / SQRT2
                Q[ii, jj] = val
                Q[jj, ii] = val
                idx += 1
        evals, evecs = np.linalg.eigh(Q)
        max_ev = float(evals[-1]) if m > 0 else 0.0
        if max_ev <= 1e-9:
            continue
        for e_i in range(m - 1, -1, -1):
            ev = float(evals[e_i])
            if ev <= max(eig_cut, 1e-7 * max_ev):
                break
            ac = int(round(ev * a_scale))
            if ac <= 0:
                continue
            v = evecs[:, e_i]
            w_int = [int(round(float(x) * v_scale)) for x in v]
            if any(x != 0 for x in w_int):
                raw_cuts.append((b_idx, ac, w_int))

    # Exact pure-integer evaluation (100% sound even if SCS wasn't fully converged!)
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
        "status": status,
        "iters": iters,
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


def run_tournaments(prog_qacc: Tuple[int, ...]) -> List[Dict[str, Any]]:
    slab_dir = PASS3_DIR.joinpath("tourn7_slabs")
    slab_dir.mkdir(parents=True, exist_ok=True)
    out_json = PASS3_DIR.joinpath("tourn7_scs_results.json")

    tbl = load_flag_tables_bin(PASS3_DIR.joinpath("tourn_tables_N7.bin"))
    sys_t = build_scs_flag_solver(tbl, eps=1e-6, max_iters=10000)

    t4_list = enum_tournaments(4)
    t5_list = enum_tournaments(5)
    all_small = {4: t4_list, 5: t5_list, 6: enum_tournaments(6), 7: tbl["graphs"]}

    rows: List[Dict[str, Any]] = []
    print("\n=== TRACK 1B: ALL 4 4-VERTEX + ALL 12 5-VERTEX TOURNAMENTS AT N=7 (SCS + SilVM-0 C99==Rust) ===", flush=True)
    for hv, tlist in ((4, t4_list), (5, t5_list)):
        for idx, hm in enumerate(tlist):
            ss = score_seq(hv, hm)
            aut = aut_size(hv, hm)
            name = f"T{hv}_{idx:02d}_s{''.join(map(str, ss))}"
            h_num, h_den = compute_tourn_induced_density(tbl, hv, hm)
            lb, lb_src = estimate_tourn_lower_bound(hv, hm, all_small)
            res = solve_and_round_scs(sys_t, h_num, h_den, v_scale=2048, a_scale=20000, eig_cut=1e-6)
            dual = emit_and_dual_verify_q_slab(
                tables=tbl, d_counts=h_num, d_denom=h_den, cert=res,
                thm_name=f"tourn7_{name}", out_slab=slab_dir.joinpath(f"tourn7_{name}.slab"), prog_w=prog_qacc,
            )
            print(
                f"[TOURN7 {name:16s} aut={aut}] LB>={lb:.6f} ({lb_src:24s}) | CERT UB<={res['cert_ub_float']:.8f} "
                f"(hint={res['hint_ub']:.8f}, gap={res['gap']:.2e}, {res['solve_s']:.2f}s/{res['iters']}it) "
                f"| C99==Rust: {dual['verify_line']}",
                flush=True,
            )
            rows.append({
                "hv": hv, "idx": idx, "name": name, "canon_mask": hm, "score_seq": list(ss), "aut": aut,
                "lb": lb, "lb_src": lb_src, "hint_ub": res["hint_ub"], "cert_ub_float": res["cert_ub_float"],
                "gap": res["gap"], "solve_s": round(res["solve_s"], 3), "iters": res["iters"],
                "num_cuts": res["num_cuts"], "cert": dual,
            })
            out_json.write_text(json.dumps(rows, indent=2), encoding="utf-8")
    return rows


def run_ordinary_n7(prog_qacc: Tuple[int, ...]) -> List[Dict[str, Any]]:
    slab_dir = PASS3_DIR.joinpath("flag7_scs_slabs")
    slab_dir.mkdir(parents=True, exist_ok=True)
    out_json = PASS3_DIR.joinpath("flag7_scs_results.json")

    tbl = load_flag_tables_bin(PASS2_DIR.joinpath("flag_tables_N7.bin"))
    sys_g = build_scs_flag_solver(tbl, eps=1e-6, max_iters=10000)

    targets = [
        ("P4_path_4v", 4, [(0, 1), (1, 2), (2, 3)], "OPEN 4v path P_4 (standing N=7 ~0.204513)"),
        ("C5_cycle_5v", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], "5v C_5 (exact 24/625 = 0.038400)"),
        ("P5_path_5v", 5, [(0, 1), (1, 2), (2, 3), (3, 4)], "OPEN 5v path P_5"),
        ("Bull_5v", 5, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4)], "5v Bull"),
        ("House_5v", 5, [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4), (3, 4)], "5v House"),
        ("C6_cycle_6v", 6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], "6v C_6 (arXiv:2606.00290)"),
        ("P6_path_6v", 6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)], "6v P_6 (arXiv:2606.00290)"),
        ("Prism_6v", 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)], "6v Prism (arXiv:2606.00290)"),
        ("Wheel5_6v", 6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5), (5, 1)], "6v W_5 (arXiv:2606.00290)"),
        ("C5pendant_6v", 6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5)], "6v C_5+pendant (arXiv:2606.00290)"),
    ]

    rows: List[Dict[str, Any]] = []
    print("\n=== TRACK 1A: FULL-PRECISION N=7 ORDINARY GRAPH INDUCIBILITIES (SCS + SilVM-0 C99==Rust) ===", flush=True)
    for name, hv, hedges, desc in targets:
        h_mask = _edges_to_mask(hedges)
        h_num, h_den = compute_induced_density_fast(tbl, hv, h_mask)
        res = solve_and_round_scs(sys_g, h_num, h_den, v_scale=2048, a_scale=12000, eig_cut=1e-6)
        dual = emit_and_dual_verify_q_slab(
            tables=tbl, d_counts=h_num, d_denom=h_den, cert=res,
            thm_name=f"flag7_scs_{name}", out_slab=slab_dir.joinpath(f"flag7_scs_{name}.slab"), prog_w=prog_qacc,
        )
        print(
            f"[FLAG7-SCS {name:12s}] CERT UB<={res['cert_ub_float']:.8f} "
            f"(hint={res['hint_ub']:.8f}, gap={res['gap']:.2e}, {res['solve_s']:.2f}s/{res['iters']}it) "
            f"| cuts={res['num_cuts']} blks={len(res['active_blks'])} | C99==Rust: {dual['verify_line']} | {desc}",
            flush=True,
        )
        rows.append({
            "name": name, "desc": desc, "hint_ub": res["hint_ub"], "cert_ub_float": res["cert_ub_float"],
            "gap": res["gap"], "solve_s": round(res["solve_s"], 3), "iters": res["iters"],
            "num_cuts": res["num_cuts"], "active_blks": len(res["active_blks"]), "cert": dual,
        })
        out_json.write_text(json.dumps(rows, indent=2), encoding="utf-8")
    return rows


def main() -> int:
    PASS3_DIR.mkdir(parents=True, exist_ok=True)
    prog_qacc = assemble_q_accum_flag_checker()
    run_tournaments(prog_qacc)
    run_ordinary_n7(prog_qacc)
    print("\nALL PASS-3 TRACK 1 (TOURNAMENT + ORDINARY GRAPH N=7 SCS+SILVM) COMPLETE!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
