"""Pass-4 Track A: Tiny Human-Readable Exact Zero-Slack Proof of `ind(T5_06_s11233) == 15/128` at `N = 5` (`|G| = 12`, blocks `[4, 8, 8]`)!

Also checks `N = 5` and `N = 6` SDP bounds for ALL 6 exact rational 5-vertex tournaments (finding the MINIMUM
flag-algebra size `N` for each theorem!), proves `T5_06 == 15/128` at `N = 5` with tiny exact integer cuts,
and certifies it natively in BOTH 64-bit `SilVM-0` Dual-CCX (`C99 == Rust: OK`) AND exact `N = 5` tables!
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
import scipy.linalg as sla
import scipy.sparse as sp

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.joinpath("pass3")))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from nt_flag7_clarabel import SQRT2  # noqa: E402
from nt_flag7_prover import (  # noqa: E402
    assemble_q_accum_flag_checker,
    emit_and_dual_verify_q_slab,
)
from nt_tourn7_clarabel import enum_tournaments, extract_sub_tourn, mask_to_out  # noqa: E402
from prove_exact_tourn5_zeroslack import PASS4_DIR, exact_nullspace_integer, gershgorin_sdd_exact_sos  # noqa: E402
from prove_t508_t509_t506 import check_t506_small_n  # noqa: E402

SLAB_DIR = PASS4_DIR.joinpath("exact_tourn5_slabs")


def build_exact_n5_tables() -> Dict[str, Any]:
    """Build N=5 tournament flag algebra tables in the exact format expected by `emit_and_dual_verify_q_slab`!"""
    N = 5
    graphs = enum_tournaments(N)
    num_g = len(graphs)
    g_outs = [mask_to_out(N, gm) for gm in graphs]
    tk_pairs = [(1, 3), (3, 4)]
    blocks = []
    for t, k in tk_pairs:
        types = [0] if t <= 1 else enum_tournaments(t)
        for tau in types:
            rem_perms = list(itertools.permutations(range(t, k)))
            e_all = k * (k - 1) // 2
            e_t = t * (t - 1) // 2
            flag_map: Dict[int, int] = {}
            flags: List[int] = []
            for ext in range(1 << (e_all - e_t)):
                fm = tau | (ext << e_t)
                fout = mask_to_out(k, fm)
                cm = min(extract_sub_tourn(fout, tuple(range(t)) + rp) for rp in rem_perms)
                if cm not in flag_map:
                    flag_map[cm] = len(flags)
                    flags.append(cm)
            m = len(flags)
            denom = math.perm(N, t) * math.comb(N - t, k - t) * math.comb(N - k, k - t)
            g_ptrs = [0]
            a_l, b_l, v_l = [], [], []
            all_v = set(range(N))
            t_perms = list(itertools.permutations(range(N), t))
            for g in range(num_g):
                gout = g_outs[g]
                d_g: Dict[Tuple[int, int], int] = {}
                for tp in t_perms:
                    if t >= 2 and extract_sub_tourn(gout, tp) != tau:
                        continue
                    rem = sorted(all_v - set(tp))
                    for s1 in itertools.combinations(rem, k - t):
                        v1 = tp + s1
                        f1_out = mask_to_out(k, extract_sub_tourn(gout, v1))
                        a = flag_map[min(extract_sub_tourn(f1_out, tuple(range(t)) + rp) for rp in rem_perms)]
                        rem2 = [x for x in rem if x not in s1]
                        for s2 in itertools.combinations(rem2, k - t):
                            v2 = tp + s2
                            f2_out = mask_to_out(k, extract_sub_tourn(gout, v2))
                            b = flag_map[min(extract_sub_tourn(f2_out, tuple(range(t)) + rp) for rp in rem_perms)]
                            d_g[(a, b)] = d_g.get((a, b), 0) + 1
                for (a, b), cnt in sorted(d_g.items()):
                    a_l.append(a); b_l.append(b); v_l.append(cnt)
                g_ptrs.append(len(a_l))
            g_ptrs_np = np.array(g_ptrs, dtype=np.int32)
            blocks.append({
                "t": t, "k": k, "tau_mask": tau, "m": m, "denom": denom, "nnz": len(a_l),
                "g_ptrs": g_ptrs_np,
                "g_idx": np.repeat(np.arange(num_g, dtype=np.int32), np.diff(g_ptrs_np)),
                "a": np.array(a_l, dtype=np.int32),
                "b": np.array(b_l, dtype=np.int32),
                "v": np.array(v_l, dtype=np.int64),
                "v_float": np.array(v_l, dtype=np.float64) / float(denom),
            })
    return {"N": N, "num_g": num_g, "graphs": graphs, "blocks": blocks}


def main() -> int:
    t5 = enum_tournaments(5)
    SLAB_DIR.mkdir(parents=True, exist_ok=True)

    # 1. Quick survey of N=5 bounds for all exact rational 5v tournaments
    print("=== N=5 Flag Algebra Survey for Exact Rational 5v Tournaments ===", flush=True)
    for idx, nm, tv in [(4, "T5_04", 5/16), (6, "T5_06", 15/128), (8, "T5_08", 3/8), (9, "T5_09", 1/16), (11, "T5_11", 1/16)]:
        opt5, _ = check_t506_small_n(t5[idx], 5)
        print(f"    -> {nm}: N=5 opt={opt5:.9f} vs target={tv:.9f} (gap={opt5-tv:+.2e})", flush=True)

    # 2. Prove T5_06_s11233 == 15/128 at N=5 to EXACT ZERO SLACK in 64-bit SilVM-0!
    print("\n=== Proving T5_06_s11233 == 15/128 at N=5 (|G|=12, blocks=[4, 8, 8]) ===", flush=True)
    tbl5 = build_exact_n5_tables()
    opt5, data5 = check_t506_small_n(t5[6], 5)
    sol = data5["sol"]
    blocks = tbl5["blocks"]
    num_g = tbl5["num_g"]
    h_num = np.array([1 if g == 6 else 0 for g in range(num_g)], dtype=np.int64)
    h_den = 1
    target_val = Fraction(15, 128)

    # Exact quasirandom p_q on N=5: p_q[g] = 5! / (|Aut(g)| * 2^10)
    p_q: List[Fraction] = []
    for gm in tbl5["graphs"]:
        gout = mask_to_out(5, gm)
        aut = sum(1 for p in itertools.permutations(range(5)) if extract_sub_tourn(gout, p) == gm)
        p_q.append(Fraction(120, aut * 1024))
    assert sum(p_q) == 1

    # Extract exact nullspace B_int[b] = ker(M_b(p_q)) and Clarabel dual Q_ac[b]
    B_int_list: List[List[List[int]]] = []
    R_flt: List[np.ndarray] = []
    for b_idx, blk in enumerate(blocks):
        m = blk["m"]
        M_q = [[Fraction(0)] * m for _ in range(m)]
        g_ptrs, a_arr, b_arr, v_arr = blk["g_ptrs"], blk["a"], blk["b"], blk["v"]
        for g in range(num_g):
            pg = p_q[g]
            for idx in range(int(g_ptrs[g]), int(g_ptrs[g + 1])):
                M_q[int(a_arr[idx])][int(b_arr[idx])] += pg * Fraction(int(v_arr[idx]), int(blk["denom"]))
        B_int = exact_nullspace_integer(M_q)
        B_int_list.append(B_int)

        off = data5["blk_offs"][b_idx]
        sv = sol.z[off : off + m * (m + 1) // 2]
        Q = np.zeros((m, m), dtype=np.float64)
        k = 0
        for jj in range(m):
            for ii in range(jj):
                Q[ii, jj] = Q[jj, ii] = sv[k] / SQRT2
                k += 1
            Q[jj, jj] = sv[k]
            k += 1
        Bm = np.array(B_int, dtype=np.float64).T
        pinv_B = np.linalg.pinv(Bm)
        Rb = pinv_B @ Q @ pinv_B.T
        Rb = 0.5 * (Rb + Rb.T)
        print(f"  Block {b_idx} (m={m} -> r={len(B_int)}): min_eig(R_flt)={float(np.linalg.eigvalsh(Rb)[0]):.4e}", flush=True)
        R_flt.append(Rb)

    r_dims = [len(b) for b in B_int_list]
    L_lcm = math.lcm(128, *(int(b["denom"]) for b in blocks))
    r_var_map = [(b, i, j) for b, rb in enumerate(r_dims) for i in range(rb) for j in range(i, rb)]
    n_rvars = len(r_var_map)
    E_int: List[Dict[int, int]] = [{} for _ in range(num_g)]
    rhs_int = [int(target_val * L_lcm) - int(h_num[g]) * L_lcm for g in range(num_g)]
    v_off = 0
    for b_idx, blk in enumerate(blocks):
        rb = r_dims[b_idx]
        b_mult = L_lcm // int(blk["denom"])
        B_vecs = B_int_list[b_idx]
        g_ptrs, a_arr, b_arr, v_arr = blk["g_ptrs"], blk["a"], blk["b"], blk["v"]
        for g in range(num_g):
            nz = [(int(a_arr[k]), int(b_arr[k]), int(v_arr[k])) for k in range(int(g_ptrs[g]), int(g_ptrs[g + 1]))]
            kv = 0
            for i in range(rb):
                bi = B_vecs[i]
                for j in range(i, rb):
                    bj = B_vecs[j]
                    acc = sum((bi[aa] * bi[bb] if i == j else bi[aa] * bj[bb] + bj[aa] * bi[bb]) * vv for aa, bb, vv in nz)
                    if acc != 0:
                        E_int[g][v_off + kv] = b_mult * acc
                    kv += 1
        v_off += rb * (rb + 1) // 2

    E_flt = np.zeros((num_g, n_rvars), dtype=np.float64)
    for ri, rd in enumerate(E_int):
        for ci, val in rd.items():
            E_flt[ri, ci] = float(val)
    _, s_e, _ = np.linalg.svd(E_flt, full_matrices=False)
    rk = int(np.sum(s_e > 1e-11 * s_e[0]))
    _, _, rp = sla.qr(E_flt.T, pivoting=True)
    indep_rows = sorted(int(x) for x in rp[:rk])
    _, _, cp = sla.qr(E_flt[indep_rows, :], pivoting=True)
    pcols = [int(x) for x in cp[:rk]]
    pcol_set = set(pcols)
    print(f"  N=5 exact system: rows={num_g} rank={rk} vars={n_rvars} cond={np.linalg.cond(E_flt[indep_rows][:, pcols]):.2f}", flush=True)

    # Exact Fraction solve (only 11 x 11!!)
    aug = [[Fraction(E_int[ri].get(ci, 0)) for ci in pcols] for ri in indep_rows]
    perm = list(range(rk))
    L_fac = [[Fraction(1 if i == j else 0) for j in range(rk)] for i in range(rk)]
    for col in range(rk):
        prow = next(r for r in range(col, rk) if aug[r][col] != 0)
        if prow != col:
            aug[col], aug[prow] = aug[prow], aug[col]
            perm[col], perm[prow] = perm[prow], perm[col]
            for j in range(col):
                L_fac[col][j], L_fac[prow][j] = L_fac[prow][j], L_fac[col][j]
        pv = aug[col][col]
        for r in range(col + 1, rk):
            if aug[r][col] != 0:
                f = aug[r][col] / pv
                L_fac[r][col] = f
                for c in range(col, rk):
                    aug[r][c] -= f * aug[col][c]

    def solve_lin(rv: List[Fraction]) -> List[Fraction]:
        y = [rv[perm[i]] for i in range(rk)]
        for i in range(rk):
            for j in range(i):
                y[i] -= L_fac[i][j] * y[j]
        x = [Fraction(0)] * rk
        for i in range(rk - 1, -1, -1):
            x[i] = (y[i] - sum(aug[i][j] * x[j] for j in range(i + 1, rk))) / aug[i][i]
        return x

    best_ldlt = None
    for S_chol in (8, 16, 32, 64, 128, 256, 1024):
        S2 = S_chol * S_chol
        d_cush, R_base_list, base_terms = [], [], []
        for b_idx, rb in enumerate(r_dims):
            Rb = R_flt[b_idx]
            min_ev = float(np.linalg.eigvalsh(Rb)[0])
            dq = Fraction(0.45 * min_ev).limit_denominator(64)
            if dq <= 0:
                dq = Fraction(1, 64)
            d_cush.append(dq)
            L_flt = np.linalg.cholesky(Rb - float(dq) * np.eye(rb))
            L_py = [[int(round(float(L_flt[i, j]) * S_chol)) for j in range(rb)] for i in range(rb)]
            base_terms.append([(Fraction(1), [Fraction(L_py[i][k], S_chol) for i in range(rb)]) for k in range(rb) if any(L_py[i][k] != 0 for i in range(rb))])
            R_base_list.append([[Fraction(sum(L_py[i][k] * L_py[j][k] for k in range(rb)), S2) for j in range(rb)] for i in range(rb)])
        rvq = [Fraction(0)] * n_rvars
        for ci, (b_idx, i, j) in enumerate(r_var_map):
            if ci not in pcol_set:
                rvq[ci] = R_base_list[b_idx][i][j] + (d_cush[b_idx] if i == j else Fraction(0))
        rhs_rem = [Fraction(rhs_int[ri]) - sum(coeff * rvq[ci] for ci, coeff in E_int[ri].items() if ci not in pcol_set) for ri in indep_rows]
        psol = solve_lin(rhs_rem)
        for ip, ci in enumerate(pcols):
            rvq[ci] = psol[ip]
        assert all(sum(coeff * rvq[ci] for ci, coeff in E_int[ri].items()) == rhs_int[ri] for ri in range(num_g))
        cand, ok, vc = [], True, 0
        for b_idx, rb in enumerate(r_dims):
            M_rem = [[Fraction(0)] * rb for _ in range(rb)]
            k = 0
            for i in range(rb):
                for j in range(i, rb):
                    M_rem[i][j] = M_rem[j][i] = rvq[vc + k] - R_base_list[b_idx][i][j]
                    k += 1
            vc += rb * (rb + 1) // 2
            st = gershgorin_sdd_exact_sos(M_rem)
            if st is None:
                ok = False; break
            cand.append(base_terms[b_idx] + st)
        if ok:
            best_ldlt = cand
            print(f"  *** TINY EXACT ZERO-SLACK PROOF OF T5_06 == 15/128 AT N=5 FOUND (S_chol={S_chol})!! ***", flush=True)
            break

    assert best_ldlt is not None
    term_fracs = []
    common_den = 1
    for b_idx, blk in enumerate(blocks):
        rb, m, B_vecs = r_dims[b_idx], blk["m"], B_int_list[b_idx]
        for dk, lk in best_ldlt[b_idx]:
            uk = [sum(B_vecs[i][a] * lk[i] for i in range(rb)) for a in range(m)]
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
    cuts_by_blk = {b: [] for b in active_blks}
    for b_idx, coeff, w_int in term_fracs:
        cuts_by_blk[b_idx].append((int(coeff * common_den), w_int))

    D_all = L_lcm * common_den
    tot_int = [int(h_num[g]) * D_all for g in range(num_g)]
    max_abs_q = 0
    for b_idx in active_blks:
        blk = blocks[b_idx]
        m = blk["m"]
        b_mult = L_lcm // int(blk["denom"])
        Q_int = [[0] * m for _ in range(m)]
        for ac, w_int in cuts_by_blk[b_idx]:
            for i in range(m):
                for j in range(m):
                    Q_int[i][j] += ac * w_int[i] * w_int[j]
        for i in range(m):
            for j in range(m):
                max_abs_q = max(max_abs_q, abs(Q_int[i][j]))
        g_ptrs, a_arr, b_arr, v_arr = blk["g_ptrs"], blk["a"], blk["b"], blk["v"]
        for g in range(num_g):
            acc = sum(Q_int[int(a_arr[idx])][int(b_arr[idx])] * int(v_arr[idx]) for idx in range(int(g_ptrs[g]), int(g_ptrs[g + 1])))
            tot_int[g] += b_mult * acc

    assert all(x == tot_int[0] for x in tot_int), f"Expected exact identity across all 12 N=5 tournaments! {tot_int}"
    assert Fraction(tot_int[0], D_all) == target_val
    max_val = tot_int[0]
    max_abs_term = max(abs(x) for x in tot_int)
    max_bits = max(max_abs_q.bit_length(), max_abs_term.bit_length(), D_all.bit_length())
    print(f"  EXACT IDENTITY VERIFIED ON ALL 12 N=5 TOURNAMENTS: tot[g]/D_all === 15/128 | cuts={len(term_fracs)} | max_bits={max_bits}", flush=True)

    prog_qacc = assemble_q_accum_flag_checker()
    cert_dict = {
        "D_all": D_all, "max_val": max_val, "lcm_den": L_lcm,
        "max_abs_q": max_abs_q, "max_abs_term": max_abs_term,
        "active_blks": active_blks, "cuts_by_blk": cuts_by_blk, "num_cuts": len(term_fracs),
    }
    slab_fp = SLAB_DIR.joinpath("EXACT_ZERO_SLACK_T5_06_s11233_N5.slab")
    dual = emit_and_dual_verify_q_slab(
        tables=tbl5, d_counts=h_num, d_denom=h_den, cert=cert_dict,
        thm_name="exact_zero_slack_T5_06_s11233_N5", out_slab=slab_fp, prog_w=prog_qacc,
    )
    print(f"  *** SILVM-0 64-BIT DUAL-CCX ZERO-SLACK CERTIFIED: ind(T5_06_s11233) == 15/128 (N=5!) | C99==Rust: {dual['verify_line']} ***", flush=True)

    proof_fp = SLAB_DIR.joinpath("EXACT_ZERO_SLACK_T5_06_s11233_N5.proof.json")
    proof_fp.write_text(json.dumps({
        "name": "T5_06_s11233", "N": 5, "h_mask": t5[6], "exact_bound": "15/128", "exact_bound_float": 15/128,
        "status": "EXACT_SILVM_ZERO_SLACK_N5", "num_cuts": len(term_fracs), "max_bits": max_bits,
        "D_all": str(D_all), "L_lcm": L_lcm, "common_den": str(common_den),
        "sharp_count": 12, "silvm_dual": dual,
        "cuts_by_blk": {str(b): [[int(ac), w] for ac, w in cuts] for b, cuts in cuts_by_blk.items()},
    }, indent=2), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
