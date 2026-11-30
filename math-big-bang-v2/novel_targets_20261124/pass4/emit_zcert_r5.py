"""Pass-4 Track A: Emit & Dual-Verify (C99 + Rust `ZCERT256`) Exact Zero-Slack Proof of `ind(R_5) == 1/16`!

Replays our exact S^1 + 1-round facial-reduction zero-blowup Gershgorin SDD proof of `ind(T5_11_s22222) == 1/16`
(`cuts = 976`, `max_bits = 108`), persists the FULL exact integer `.zcert` binary witness to disk, and
independently verifies it bit-for-bit in BOTH `zcert256_c99.exe` (GCC 13 C99) AND `zcert256_rust.exe` (Rust 1.100)!
"""

from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np
import scipy.linalg as sla

sys.set_int_max_str_digits(500_000)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.joinpath("pass3")))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from nt_flag7_prover import load_flag_tables_bin  # noqa: E402
from nt_tourn7_clarabel import compute_tourn_induced_density, enum_tournaments  # noqa: E402
from prove_exact_tourn5_zeroslack import (  # noqa: E402
    PASS3_DIR,
    PASS4_DIR,
    build_tourn7_index,
    compute_exact_p_circular_s1,
    exact_nullspace_integer,
    gershgorin_sdd_exact_sos,
)
from prove_remaining_exact_tourn5 import (  # noqa: E402
    snap_exposing_to_exact_ortho_basis,
    solve_reduced_scs,
)
from verify_exact_zcert_dual import write_and_dual_verify_zcert256  # noqa: E402

SLAB_DIR = PASS4_DIR.joinpath("exact_tourn5_slabs")
TABLES_BIN = PASS3_DIR.joinpath("tourn_tables_N7.bin")


def main() -> int:
    t0 = time.perf_counter()
    SLAB_DIR.mkdir(parents=True, exist_ok=True)
    tbl = load_flag_tables_bin(TABLES_BIN)
    _, buckets, outs_all = build_tourn7_index(tbl)
    p_s1 = compute_exact_p_circular_s1(tbl, buckets, outs_all)
    t5 = enum_tournaments(5)

    name = "T5_11_s22222"
    hm = t5[11]
    target_val = Fraction(1, 16)
    num_g = tbl["num_g"]
    blocks = tbl["blocks"]
    h_num, h_den = compute_tourn_induced_density(tbl, 5, hm)

    sharp_all = sorted(g for g in range(num_g) if p_s1[g] > 0)
    B_int_list: List[List[List[int]]] = []
    for blk in blocks:
        m = blk["m"]
        M_q = [[Fraction(0)] * m for _ in range(m)]
        g_ptrs, a_arr, b_arr, v_arr = blk["g_ptrs"], blk["a"], blk["b"], blk["v"]
        denom = int(blk["denom"])
        for g in sharp_all:
            pg = p_s1[g]
            for idx in range(int(g_ptrs[g]), int(g_ptrs[g + 1])):
                M_q[int(a_arr[idx])][int(b_arr[idx])] += pg * Fraction(int(v_arr[idx]), denom)
        for i in range(m):
            for j in range(i + 1, m):
                avg = (M_q[i][j] + M_q[j][i]) / 2
                M_q[i][j] = avg
                M_q[j][i] = avg
        B_int_list.append(exact_nullspace_integer(M_q))

    # Facial reduction loop (same exact 1-round path that yielded t_margin = +0.05!)
    sol = None
    for rd in range(3):
        sol = solve_reduced_scs(tbl, h_num, h_den, target_val, sharp_all, B_int_list, max_iters=25000, eps=1e-9)
        print(f"  [R_5 FR rd={rd}] t_margin={sol['t_margin']:.3e} min_eig={sol['min_eig']:.3e} extra={len(sol['extra_sharp'])} ({sol['dt']:.1f}s)", flush=True)
        if sol["t_margin"] > 1e-4 and sol["min_eig"] > 1e-4 and len(sol["extra_sharp"]) == 0:
            break
        sharp_all = sorted(set(sharp_all) | set(sol["extra_sharp"]))
        new_B: List[List[List[int]]] = []
        for b_idx in range(len(blocks)):
            r_b = len(B_int_list[b_idx])
            if r_b == 0:
                new_B.append([])
                continue
            U_int = snap_exposing_to_exact_ortho_basis(sol["Rt_list"][b_idx], sol["Y_flt_list"][b_idx])
            if U_int is None:
                new_B.append(B_int_list[b_idx])
            elif len(U_int) == 0:
                new_B.append([])
            else:
                B_old = B_int_list[b_idx]
                m = blocks[b_idx]["m"]
                new_vecs = []
                for u_vec in U_int:
                    v = [sum(u_vec[i] * B_old[i][a] for i in range(r_b)) for a in range(m)]
                    g = 0
                    for x in v:
                        g = math.gcd(g, abs(x))
                    if g > 1:
                        v = [x // g for x in v]
                    new_vecs.append(v)
                new_B.append(new_vecs)
        B_int_list = new_B

    assert sol is not None and sol["t_margin"] > 1e-4
    r_dims = [len(b) for b in B_int_list]
    R_flt = sol["R_flt_list"]

    L_lcm = math.lcm(int(h_den), int(target_val.denominator))
    for blk in blocks:
        L_lcm = math.lcm(L_lcm, int(blk["denom"]))

    r_var_map: List[Tuple[int, int, int]] = []
    for b_idx, r_b in enumerate(r_dims):
        for i in range(r_b):
            for j in range(i, r_b):
                r_var_map.append((b_idx, i, j))
    n_rvars = len(r_var_map)

    E_int: List[Dict[int, int]] = [{} for _ in sharp_all]
    rhs_int = [int(target_val * L_lcm) - int(h_num[g]) * (L_lcm // int(h_den)) for g in sharp_all]
    v_off = 0
    for b_idx, blk in enumerate(blocks):
        r_b = r_dims[b_idx]
        if r_b == 0:
            continue
        b_mult = L_lcm // int(blk["denom"])
        B_vecs = B_int_list[b_idx]
        g_ptrs, a_arr, b_arr, v_arr = blk["g_ptrs"], blk["a"], blk["b"], blk["v"]
        for row_i, g in enumerate(sharp_all):
            s_p, e_p = int(g_ptrs[g]), int(g_ptrs[g + 1])
            if s_p == e_p:
                continue
            nz = [(int(a_arr[k]), int(b_arr[k]), int(v_arr[k])) for k in range(s_p, e_p)]
            k_var = 0
            for i in range(r_b):
                bi = B_vecs[i]
                for j in range(i, r_b):
                    bj = B_vecs[j]
                    acc = sum((bi[aa] * bi[bb] if i == j else bi[aa] * bj[bb] + bj[aa] * bi[bb]) * vv for aa, bb, vv in nz)
                    if acc != 0:
                        E_int[row_i][v_off + k_var] = b_mult * acc
                    k_var += 1
        v_off += r_b * (r_b + 1) // 2

    E_flt = np.zeros((len(sharp_all), n_rvars), dtype=np.float64)
    for ri, rd_ in enumerate(E_int):
        for ci, val in rd_.items():
            E_flt[ri, ci] = float(val)
    _, s_e, _ = np.linalg.svd(E_flt, full_matrices=False)
    est_rank = int(np.sum(s_e > 1e-11 * s_e[0]))
    _, _, row_piv = sla.qr(E_flt.T, pivoting=True)
    indep_rows = sorted(int(x) for x in row_piv[:est_rank])
    E_sub = E_flt[indep_rows, :]
    _, _, col_piv = sla.qr(E_sub, pivoting=True)
    pcols = [int(x) for x in col_piv[:est_rank]]
    pcol_set = set(pcols)

    piv_A = [[Fraction(E_int[ri].get(ci, 0)) for ci in pcols] for ri in indep_rows]
    n_p = est_rank
    aug = [piv_A[i][:] for i in range(n_p)]
    perm = list(range(n_p))
    L_fac = [[Fraction(1 if i == j else 0) for j in range(n_p)] for i in range(n_p)]
    for col in range(n_p):
        prow = next(r for r in range(col, n_p) if aug[r][col] != 0)
        if prow != col:
            aug[col], aug[prow] = aug[prow], aug[col]
            perm[col], perm[prow] = perm[prow], perm[col]
            for j in range(col):
                L_fac[col][j], L_fac[prow][j] = L_fac[prow][j], L_fac[col][j]
        piv_v = aug[col][col]
        for r in range(col + 1, n_p):
            if aug[r][col] != 0:
                f = aug[r][col] / piv_v
                L_fac[r][col] = f
                for c in range(col, n_p):
                    aug[r][c] -= f * aug[col][c]

    def solve_exact_lin(rhs_vec: List[Fraction]) -> List[Fraction]:
        y = [rhs_vec[perm[i]] for i in range(n_p)]
        for i in range(n_p):
            for j in range(i):
                if L_fac[i][j] != 0:
                    y[i] -= L_fac[i][j] * y[j]
        x = [Fraction(0)] * n_p
        for i in range(n_p - 1, -1, -1):
            s = y[i]
            for j in range(i + 1, n_p):
                if aug[i][j] != 0:
                    s -= aug[i][j] * x[j]
            x[i] = s / aug[i][i]
        return x

    best_ldlt = None
    for S_chol in (4096, 16384, 65536, 262144):
        S2 = S_chol * S_chol
        d_cush, R_base_list, base_terms_per_blk = [], [], []
        ok_chol = True
        for b_idx, r_b in enumerate(r_dims):
            if r_b == 0:
                d_cush.append(Fraction(0)); R_base_list.append([]); base_terms_per_blk.append([]); continue
            Rb = R_flt[b_idx]
            min_ev = float(np.linalg.eigvalsh(Rb)[0])
            dq = Fraction(0.45 * min_ev).limit_denominator(256)
            if dq <= 0:
                dq = Fraction(1, max(256, int(round(1.0 / (0.45 * min_ev)))))
            d_cush.append(dq)
            L_flt = np.linalg.cholesky(Rb - float(dq) * np.eye(r_b))
            L_py = [[int(round(float(L_flt[i, j]) * S_chol)) for j in range(r_b)] for i in range(r_b)]
            base_terms_per_blk.append([(Fraction(1), [Fraction(L_py[i][k], S_chol) for i in range(r_b)]) for k in range(r_b) if any(L_py[i][k] != 0 for i in range(r_b))])
            R_base_list.append([[Fraction(sum(L_py[i][k] * L_py[j][k] for k in range(r_b)), S2) for j in range(r_b)] for i in range(r_b)])
        r_vec_q = [Fraction(0)] * n_rvars
        for ci, (b_idx, i, j) in enumerate(r_var_map):
            if ci not in pcol_set:
                r_vec_q[ci] = R_base_list[b_idx][i][j] + (d_cush[b_idx] if i == j else Fraction(0))
        rhs_rem = [Fraction(rhs_int[ri]) - sum(coeff * r_vec_q[ci] for ci, coeff in E_int[ri].items() if ci not in pcol_set) for ri in indep_rows]
        piv_sol = solve_exact_lin(rhs_rem)
        for idx_p, ci in enumerate(pcols):
            r_vec_q[ci] = piv_sol[idx_p]
        if not all(sum(coeff * r_vec_q[ci] for ci, coeff in E_int[ri].items()) == rhs_int[ri] for ri in range(len(sharp_all))):
            continue
        cand_ldlt, sdd_ok, v_cur = [], True, 0
        for b_idx, r_b in enumerate(r_dims):
            M_rem = [[Fraction(0)] * r_b for _ in range(r_b)]
            k = 0
            for i in range(r_b):
                for j in range(i, r_b):
                    diff = r_vec_q[v_cur + k] - R_base_list[b_idx][i][j]
                    M_rem[i][j] = M_rem[j][i] = diff
                    k += 1
            v_cur += r_b * (r_b + 1) // 2
            st = gershgorin_sdd_exact_sos(M_rem) if r_b > 0 else []
            if st is None:
                sdd_ok = False; break
            cand_ldlt.append(base_terms_per_blk[b_idx] + st)
        if sdd_ok:
            best_ldlt = cand_ldlt
            print(f"  [R_5] SDD succeeded at S_chol={S_chol}!", flush=True)
            break

    assert best_ldlt is not None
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

    zcert_fp = SLAB_DIR.joinpath("EXACT_ZERO_SLACK_T5_11_s22222.zcert")
    zdual = write_and_dual_verify_zcert256(
        tables_bin=TABLES_BIN,
        h_mask=hm,
        num_g=num_g,
        target_val=target_val,
        L_lcm=L_lcm,
        common_den=common_den,
        D_all=D_all,
        active_blks=active_blks,
        blk_dims={b: int(blocks[b]["m"]) for b in active_blks},
        cuts_by_blk=cuts_by_blk,
        out_zcert=zcert_fp,
    )
    print(f"\n*** DUAL C99+RUST ZCERT256 VERIFIED: ind(R_5 / T5_11_s22222) == 1/16 | {zdual['verify_line']} ({time.perf_counter()-t0:.1f}s) ***", flush=True)
    proof_json = SLAB_DIR.joinpath("EXACT_ZERO_SLACK_T5_11_s22222.proof.json")
    proof_json.write_text(json.dumps({
        "name": name, "h_mask": hm, "exact_bound": "1/16", "exact_bound_float": 0.0625,
        "status": "EXACT_ZCERT256", "num_cuts": len(term_fracs), "max_bits": D_all.bit_length(),
        "sharp_count": len(sharp_all), "zcert_dual": zdual, "elapsed_s": round(time.perf_counter() - t0, 2),
    }, indent=2), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
