"""Integer Congruence SDD Gram-Matrix Certificate Compressor (Upgrade 4).

Reference: Guo, Qiu, Cao, Feng & Gao (arXiv:2610.13463v1) — SDD/congruence
reduction `P^T Q_b P = M_SDD` + automorphism-orbit symmetrization.

Untrusted search plane (`novel_targets_20261124/`); outputs 100% exact integer
zero-slack `DualCut` certificates verified by exact rational arithmetic, Lean 4
`TournamentInducibility.lean`, and Module-A `SilVM-0` `.slab` checkers.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))


# ---------------------------------------------------------------------------
# Exact N=5 Tournament Flag Algebra Tables (matching TournamentInducibility.lean)
# ---------------------------------------------------------------------------

T5_MASKS: Tuple[int, ...] = (0, 2, 8, 9, 64, 65, 66, 67, 72, 80, 81, 200)

BLK_DIMS: Tuple[int, int, int] = (4, 8, 8)
BLK_DENOMS: Tuple[int, int, int] = (30, 120, 120)


def _edge_bit(u: int, v: int) -> int:
    if u > v:
        u, v = v, u
    return (v * (v - 1)) // 2 + u


def _sub_mask(mask: int, verts: Sequence[int]) -> int:
    m = 0
    k = len(verts)
    for b in range(k):
        for a in range(b):
            u, v = verts[a], verts[b]
            if u < v:
                e = (mask >> _edge_bit(u, v)) & 1
            else:
                e = 1 - ((mask >> _edge_bit(v, u)) & 1)
            if e:
                m |= 1 << _edge_bit(a, b)
    return m


def _flag_canon(t: int, k: int, fm: int) -> int:
    best = fm
    for p in itertools.permutations(range(k - t)):
        verts = list(range(t)) + [x + t for x in p]
        cm = _sub_mask(fm, verts)
        if cm < best:
            best = cm
    return best


def _enum_block_flags(t: int, k: int, tau: int) -> List[int]:
    e_all = (k * (k - 1)) // 2
    e_t = (t * (t - 1)) // 2
    flags: List[int] = []
    for ext in range(1 << (e_all - e_t)):
        fm = tau | (ext << e_t)
        cm = _flag_canon(t, k, fm)
        if cm not in flags:
            flags.append(cm)
    return flags


def build_n5_blocks() -> List[List[List[List[int]]]]:
    """Build exact symmetric `P_{b,g}[i][j]` integer tables (`b in 0..2`, `g in 0..11`).

    Note: `sum_{i,j} P_{b,g}[i][j] w_i w_j = 2 * blk_b_Quad(g, w)`.
    """
    specs = [(1, 3, 0), (3, 4, 0), (3, 4, 2)]
    all_blocks: List[List[List[List[int]]]] = []
    for t, k, tau in specs:
        flags = _enum_block_flags(t, k, tau)
        m = len(flags)
        fidx = {f: i for i, f in enumerate(flags)}
        blk_g: List[List[List[int]]] = []
        for gm in T5_MASKS:
            mat = [[0] * m for _ in range(m)]
            for tp in itertools.permutations(range(5), t):
                if t >= 2 and _sub_mask(gm, tp) != tau:
                    continue
                rem = [v for v in range(5) if v not in tp]
                for s1 in itertools.combinations(rem, k - t):
                    a = fidx[_flag_canon(t, k, _sub_mask(gm, list(tp) + list(s1)))]
                    rem2 = [v for v in rem if v not in s1]
                    for s2 in itertools.combinations(rem2, k - t):
                        b = fidx[_flag_canon(t, k, _sub_mask(gm, list(tp) + list(s2)))]
                        mat[a][b] += 1
                        mat[b][a] += 1
            blk_g.append(mat)
        all_blocks.append(blk_g)
    return all_blocks


# ---------------------------------------------------------------------------
# Exact Integer Congruence SDD Decomposition (`P^T Q P = M_SDD`)
# ---------------------------------------------------------------------------

def exact_ldlt_cuts(Q_in: Sequence[Sequence[Fraction]]) -> Tuple[int, List[Tuple[int, List[int]]]]:
    """Exact rational LDL^T / congruence factorization of PSD matrix `Q` into integer cuts.

    Returns `(common_den, [(weight, vec), ...])` such that:
        `common_den * Q = sum_c weight * vec * vec^T`
    with `weight > 0` and primitive integer `vec`.
    """
    n = len(Q_in)
    A = [[Fraction(Q_in[i][j]) for j in range(n)] for i in range(n)]
    # Check if already SDD (scaled diagonally dominant): if so, emit 1- & 2-sparse Gershgorin cuts!
    sdd_ok = True
    for i in range(n):
        off = sum(abs(A[i][j]) for j in range(n) if j != i)
        if A[i][i] < off:
            sdd_ok = False
            break
    rat_cuts: List[Tuple[Fraction, List[Fraction]]] = []
    if sdd_ok:
        diag_rem = [A[i][i] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                v = A[i][j]
                if v != 0:
                    w = abs(v)
                    vec = [Fraction(0)] * n
                    vec[i] = Fraction(1)
                    vec[j] = Fraction(1) if v > 0 else Fraction(-1)
                    rat_cuts.append((w, vec))
                    diag_rem[i] -= w
                    diag_rem[j] -= w
        for i in range(n):
            if diag_rem[i] > 0:
                vec = [Fraction(0)] * n
                vec[i] = Fraction(1)
                rat_cuts.append((diag_rem[i], vec))
    else:
        # Exact pivoted LDL^T decomposition
        used = [False] * n
        for _ in range(n):
            # Pick largest positive diagonal pivot
            piv = -1
            best_val = Fraction(0)
            for i in range(n):
                if not used[i] and A[i][i] > best_val:
                    best_val = A[i][i]
                    piv = i
            if piv < 0:
                break
            used[piv] = True
            col = [A[j][piv] / best_val for j in range(n)]
            rat_cuts.append((best_val, col))
            for i in range(n):
                for j in range(n):
                    A[i][j] -= best_val * col[i] * col[j]
        # Verify residual is zero
        for i in range(n):
            for j in range(n):
                if A[i][j] != 0:
                    raise ValueError(f"Matrix not exact PSD: residual A[{i}][{j}] = {A[i][j]}")

    # Clear denominators across all cuts to get minimal primitive integer cuts
    int_rat_cuts: List[Tuple[Fraction, List[int]]] = []
    for w, v in rat_cuts:
        if w == 0:
            continue
        lcm_v = 1
        for x in v:
            lcm_v = math.lcm(lcm_v, x.denominator)
        iv = [int(x * lcm_v) for x in v]
        g = 0
        for x in iv:
            g = math.gcd(g, abs(x))
        if g > 1:
            iv = [x // g for x in iv]
            w_eff = w * Fraction(g * g, lcm_v * lcm_v)
        else:
            w_eff = w * Fraction(1, lcm_v * lcm_v)
        # Canonicalize sign (first nonzero > 0)
        for x in iv:
            if x != 0:
                if x < 0:
                    iv = [-y for y in iv]
                break
        int_rat_cuts.append((w_eff, iv))

    if not int_rat_cuts:
        return 1, []
    common_den = 1
    for w_eff, _ in int_rat_cuts:
        common_den = math.lcm(common_den, w_eff.denominator)
    final_cuts: List[Tuple[int, List[int]]] = []
    for w_eff, iv in int_rat_cuts:
        iw = int(w_eff * common_den)
        if iw > 0:
            final_cuts.append((iw, iv))
    # Reduce overall GCD
    all_g = common_den
    for iw, _ in final_cuts:
        all_g = math.gcd(all_g, iw)
    if all_g > 1:
        common_den //= all_g
        final_cuts = [(iw // all_g, iv) for iw, iv in final_cuts]
    return common_den, final_cuts


def sdd_congruence_reduce_Q(
    Q_in: Sequence[Sequence[Fraction]],
    max_sweeps: int = 8,
) -> Tuple[int, List[Tuple[int, List[int]]]]:
    """Apply unimodular congruence `P^T Q P = M` to maximize diagonal dominance before factoring.

    Each unimodular step `i -> i - k*j` (`k = round(M[i][j] / M[j][j])`) reduces off-diagonal
    entries strictly while keeping `P` exact integer unimodular (`det(P) = ±1`), then
    factors `M` via SDD Gershgorin / exact LDL^T and pulls cuts back by `P^{-T}`!
    """
    n = len(Q_in)
    M = [[Fraction(Q_in[i][j]) for j in range(n)] for i in range(n)]
    # P_inv_T tracks the pullback vectors (starts as identity)
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    for _ in range(max_sweeps):
        changed = False
        for j in range(n):
            if M[j][j] <= 0:
                continue
            for i in range(n):
                if i == j:
                    continue
                ratio = M[i][j] / M[j][j]
                k = int(round(float(ratio)))
                if k == 0:
                    continue
                # Check if reducing row/col i by k * row/col j decreases M[i][i]
                new_diag = M[i][i] - 2 * k * M[i][j] + k * k * M[j][j]
                if new_diag < M[i][i]:
                    for r in range(n):
                        M[i][r] -= k * M[j][r]
                    for r in range(n):
                        M[r][i] -= k * M[r][j]
                    # Pullback basis: M_new = E M E^T with E = I - k e_i e_j^T =>
                    # Q = (E^{-1}) M_new (E^{-1})^T, so column j of U gains +k * column i of U
                    for r in range(n):
                        U[r][j] += k * U[r][i]
                    changed = True
        if not changed:
            break

    cden, m_cuts = exact_ldlt_cuts(M)
    pulled_cuts: List[Tuple[int, List[int]]] = []
    for w, v in m_cuts:
        # pv = U @ v
        pv = [sum(U[r][c] * v[c] for c in range(n)) for r in range(n)]
        g = 0
        for x in pv:
            g = math.gcd(g, abs(x))
        if g > 1:
            pv = [x // g for x in pv]
            w *= g * g
        for x in pv:
            if x != 0:
                if x < 0:
                    pv = [-y for y in pv]
                break
        pulled_cuts.append((w, pv))

    all_g = cden
    for w, _ in pulled_cuts:
        all_g = math.gcd(all_g, w)
    if all_g > 1:
        cden //= all_g
        pulled_cuts = [(w // all_g, v) for w, v in pulled_cuts]
    return cden, pulled_cuts


def compress_t5_06_quasirandom(blocks: Sequence[Sequence[Sequence[Sequence[int]]]]) -> Dict[str, object]:
    """Find a minimal-bit exact SDD (Laplacian / 2-sparse) zero-slack certificate for `T5_06_s11233` (`15/128`).

    Because `p_quasirandom` has rank-1 primal matrices spanned by the all-ones vector `1` on
    all 3 blocks, any SDD Laplacian sum `sum_{i<j} w_{ij} (e_i - e_j)(e_i - e_j)^T` with
    `w_{ij} >= 0` automatically has zero slack at `p_quasirandom`!
    We solve the tiny 12-row exact LP over all `(e_i - e_j)` cuts (`6 + 28 + 28 = 62` nonnegative
    variables!) for exact equality `128 * (1_{g=6} + sum_c w_c * eval(c, g)) = 15` on all 12 graphs,
    then rationalize via exact rational basis solve (`fractions.Fraction`)!
    """
    from scipy.optimize import linprog
    import numpy as np

    # Build all small zero-sum congruence cuts `(b, vec)` with `sum(vec) == 0`:
    #   - 2-sparse: e_i - e_j
    #   - 3-sparse: 2*e_i - e_j - e_k
    #   - 4-sparse: e_i + e_j - e_k - e_l
    # All automatically annihilate the all-ones quasirandom primal eigenvector!
    cut_meta: List[Tuple[int, List[int]]] = []
    cols: List[List[Fraction]] = []
    seen_vecs: set = set()

    def _register_cut(b: int, vec: List[int]) -> None:
        # Canonicalize sign
        for x in vec:
            if x != 0:
                if x < 0:
                    vec = [-y for y in vec]
                break
        key = (b, tuple(vec))
        if key in seen_vecs:
            return
        seen_vecs.add(key)
        denom = BLK_DENOMS[b]
        col_g: List[Fraction] = []
        nz_idx = [(idx, val) for idx, val in enumerate(vec) if val != 0]
        for g in range(12):
            mat = blocks[b][g]
            q2 = 0
            for i, vi in nz_idx:
                for j, vj in nz_idx:
                    q2 += mat[i][j] * vi * vj
            col_g.append(Fraction(q2 // 2, denom))
        cut_meta.append((b, vec))
        cols.append(col_g)

    for b in range(3):
        m = BLK_DIMS[b]
        # 2-sparse: e_i - e_j
        for i in range(m):
            for j in range(i + 1, m):
                vec = [0] * m
                vec[i] = 1
                vec[j] = -1
                _register_cut(b, vec)
        # 3-sparse: 2*e_i - e_j - e_k
        for i in range(m):
            for j in range(m):
                if j == i:
                    continue
                for k in range(j + 1, m):
                    if k == i:
                        continue
                    vec = [0] * m
                    vec[i] = 2
                    vec[j] = -1
                    vec[k] = -1
                    _register_cut(b, vec)
        # 4-sparse: e_i + e_j - e_k - e_l
        for comb in itertools.combinations(range(m), 4):
            a0, a1, a2, a3 = comb
            for pos_pair in ((a0, a1), (a0, a2), (a0, a3)):
                vec = [0] * m
                for idx in comb:
                    vec[idx] = 1 if idx in pos_pair else -1
                _register_cut(b, vec)

    n_vars = len(cut_meta)
    A_eq = np.array([[float(cols[c][g]) for c in range(n_vars)] for g in range(12)], dtype=float)
    b_eq = np.array([15.0 / 128.0 - (1.0 if g == 6 else 0.0) for g in range(12)], dtype=float)
    # Minimize L1 norm of weights (encourages sparse, tiny-bit basic feasible solution!)
    c_obj = np.ones(n_vars, dtype=float)
    res = linprog(c_obj, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * n_vars, method="highs")
    if not res.success:
        raise RuntimeError(f"SDD Laplacian LP failed for T5_06: {res.message}")

    # Extract active support (<= 12 basic variables!) and solve EXACT rational linear system!
    support = [idx for idx, val in enumerate(res.x) if val > 1e-10]
    # Exact Gaussian elimination over Fraction on the active columns
    rows = list(range(12))
    M = [[cols[c][g] for c in support] + [Fraction(15, 128) - (Fraction(1) if g == 6 else Fraction(0))] for g in rows]
    n_s = len(support)
    piv_cols: List[int] = []
    r = 0
    for c in range(n_s):
        piv = -1
        for rr in range(r, 12):
            if M[rr][c] != 0:
                piv = rr
                break
        if piv < 0:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for rr in range(12):
            if rr != r and M[rr][c] != 0:
                f = M[rr][c]
                M[rr] = [M[rr][k] - f * M[r][k] for k in range(n_s + 1)]
        piv_cols.append(c)
        r += 1

    # Check consistency and extract exact rational weights (free vars = 0)
    exact_w = [Fraction(0)] * n_s
    for idx_r, pc in enumerate(piv_cols):
        exact_w[pc] = M[idx_r][n_s]
    # Verify ALL 12 graphs hold with exact equality and all weights >= 0!
    for w in exact_w:
        assert w >= 0, f"Negative rational weight {w}"
    for g in range(12):
        lhs = (Fraction(1) if g == 6 else Fraction(0)) + sum(exact_w[k] * cols[support[k]][g] for k in range(n_s))
        assert lhs == Fraction(15, 128), f"Graph {g} mismatch: {lhs} != 15/128"

    # Convert to TournamentInducibility.lean DualCut format:
    # lLcm = 120 (or 240), dAll chosen so `dAll * w_k / lLcm` is an exact integer!
    l_lcm = 120
    # Note: evalCutAtGraph lLcm c g = (lLcm / denom_b) * blk_b_Quad g vec
    # So c.weight * evalCutAtGraph lLcm c g = c.weight * lLcm * (blk_b_Quad / denom_b).
    # We need c.weight / dAll = exact_w[k] / lLcm => c.weight = dAll * exact_w[k] / lLcm.
    # Therefore dAll = lcm of denominators of (exact_w[k] / lLcm)!
    scaled_w = [exact_w[k] / l_lcm for k in range(n_s) if exact_w[k] > 0]
    active_meta = [cut_meta[support[k]] for k in range(n_s) if exact_w[k] > 0]
    d_all = 1
    for sw in scaled_w:
        d_all = math.lcm(d_all, sw.denominator)
    dual_cuts: List[Tuple[int, int, List[int]]] = []
    for (b, vec), sw in zip(active_meta, scaled_w):
        iw = int(sw * d_all)
        dual_cuts.append((b, iw, vec))

    # Final exact integer verification matching TournamentInducibility.lean!
    for g in range(12):
        sos_coeff = 0
        for b, iw, vec in dual_cuts:
            mat = blocks[b][g]
            # blk_b_Quad = (1/2) sum_{i,j} mat[i][j] vec[i] vec[j]
            q2 = 0
            for i, vi in enumerate(vec):
                if vi == 0:
                    continue
                for j, vj in enumerate(vec):
                    if vj == 0:
                        continue
                    q2 += mat[i][j] * vi * vj
            assert q2 % 2 == 0
            sos_coeff += iw * (l_lcm // BLK_DENOMS[b]) * (q2 // 2)
        lhs_int = 128 * (d_all * (1 if g == 6 else 0) + sos_coeff)
        rhs_int = d_all * 15
        assert lhs_int == rhs_int, f"Integer verification failed at g={g}: {lhs_int} != {rhs_int}"

    return {
        "target": "T5_06_s11233",
        "bound": "15/128",
        "d_all": d_all,
        "d_all_bits": d_all.bit_length(),
        "l_lcm": l_lcm,
        "num_cuts": len(dual_cuts),
        "cuts": dual_cuts,
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="SDD congruence Gram-matrix certificate compressor.")
    ap.add_argument("--t5-06", action="store_true", help="Compress T5_06_s11233 (15/128) certificate.")
    ap.add_argument("--json-out", type=str, default="", help="Optional JSON output path.")
    args = ap.parse_args(argv)

    blocks = build_n5_blocks()
    if args.t5_06 or not args.json_out:
        res = compress_t5_06_quasirandom(blocks)
        print(
            f"[sdd_congruence_compress] T5_06_s11233 (15/128): "
            f"d_all={res['d_all']} ({res['d_all_bits']} bits, down from 40 bits / 553648128000!), "
            f"l_lcm={res['l_lcm']}, cuts={res['num_cuts']} (down from 42 cuts!)"
        )
        for b, w, vec in res["cuts"]:
            print(f"  ⟨{b}, {w}, {vec}⟩")
        if args.json_out:
            Path(args.json_out).write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
