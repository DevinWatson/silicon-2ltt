"""Pure-Integer CaDiCaL 2.1.2 Local Sub-Tensor Rank Reducer for Exact Z and F_3 (`r3-tensor-z`).

Given an exact bilinear matrix-multiplication decomposition of `<n, m, p>` over either:
  * Exact `F_3` (`mode = 1`, entries in `{-1, 0, +1}`), or
  * Exact `Z`   (`mode = 0`, ternary `{-1, 0, +1}` SAT core lifting to exact `Z`),

selects promising `k`-triple subsets (`k in {4, 5, 6, 7}`) by shared `(U, V, W)` support
overlap and linear dependence, compresses their residual sub-tensor `T_sub` to its exact
active subspace `(dA, dB, dC)` (pruning any subset whose unfolding rank >= `k` in microseconds),
encodes exact rank-`(k - 1)` existence as a pure-integer Tseitin DIMACS CNF with exact sign
canonicalization + lexicographic symmetry breaking, and queries `CaDiCaL 2.1.2` under a
deterministic conflict budget (`-c <conflicts>`).

Whenever `CaDiCaL` returns `SAT`, decodes the `(k - 1)` triples, lifts back to `<n, m, p>`,
splices into the full scheme, and EXHAUSTIVELY verifies `0` basis errors across ALL
`(n * m) * (m * p) * (n * p)` entries in pure integer arithmetic.

Strictly ZERO floats, ZERO `/` true division, ZERO `time.monotonic()`, ZERO `scipy`/`numpy`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from hunts_r3.tensor_z.build_const_r3_z import (  # noqa: E402
    PackedTriple,
    canonicalize_packed_triple,
    scheme_signature,
    u60_to_vec,
    vec_to_u60,
    verify_mm_tensor_exact,
)

DEFAULT_CADICAL_EXE: Path = Path(
    r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.36.0\bin\cadical.exe"
)

MODE_Z: int = 0
MODE_F3: int = 1


# ---------------------------------------------------------------------------
# Pure-Integer Modular & Exact Tensor Utilities
# ---------------------------------------------------------------------------

def _balanced_mod3(x: int) -> int:
    r = x % 3
    return -1 if r == 2 else r


def _mod_inv(a: int, p: int) -> int:
    a = a % p
    if a == 0:
        raise ZeroDivisionError("no inverse for 0")
    t, new_t = 0, 1
    r, new_r = p, a
    while new_r != 0:
        q = r // new_r
        t, new_t = new_t, t - q * new_t
        r, new_r = new_r, r - q * new_r
    if r != 1:
        raise ZeroDivisionError("not invertible")
    return t % p


def verify_int_mm_tensor(
    n: int,
    m: int,
    p: int,
    u_mat: Sequence[Sequence[int]],
    v_mat: Sequence[Sequence[int]],
    w_mat: Sequence[Sequence[int]],
    mod_p: int = 0,
) -> int:
    """Exhaustively verify sum_l u_l (x) v_l (x) w_l == <n, m, p> over Z (mod_p=0) or F_3 (mod_p=3)."""
    dim_a = n * m
    dim_b = m * p
    dim_c = n * p
    rank = len(u_mat)
    if len(v_mat) != rank or len(w_mat) != rank:
        return dim_a * dim_b * dim_c
    stride_a = dim_b * dim_c
    acc = [0] * (dim_a * dim_b * dim_c)
    for l_idx in range(rank):
        if len(u_mat[l_idx]) != dim_a or len(v_mat[l_idx]) != dim_b or len(w_mat[l_idx]) != dim_c:
            return dim_a * dim_b * dim_c
        u_nz = [(a, int(u_mat[l_idx][a])) for a in range(dim_a) if int(u_mat[l_idx][a]) != 0]
        v_nz = [(b, int(v_mat[l_idx][b])) for b in range(dim_b) if int(v_mat[l_idx][b]) != 0]
        w_nz = [(c, int(w_mat[l_idx][c])) for c in range(dim_c) if int(w_mat[l_idx][c]) != 0]
        if not u_nz or not v_nz or not w_nz:
            return dim_a * dim_b * dim_c
        if mod_p == 3:
            for _, val in u_nz:
                if val < -1 or val > 1:
                    return dim_a * dim_b * dim_c
            for _, val in v_nz:
                if val < -1 or val > 1:
                    return dim_a * dim_b * dim_c
            for _, val in w_nz:
                if val < -1 or val > 1:
                    return dim_a * dim_b * dim_c
        for ai, ua in u_nz:
            ba = ai * stride_a
            for bj, vb in v_nz:
                uv = ua * vb
                bab = ba + bj * dim_c
                for ck, wc in w_nz:
                    acc[bab + ck] += uv * wc
    for i in range(n):
        for j in range(m):
            a = i * m + j
            for k in range(p):
                b = j * p + k
                c = i * p + k
                acc[a * stride_a + b * dim_c + c] -= 1
    errs = 0
    if mod_p == 0:
        for val in acc:
            if val != 0:
                errs += 1
    else:
        for val in acc:
            if (val % mod_p) != 0:
                errs += 1
    return errs


def max_abs_coeff_mats(
    u_mat: Sequence[Sequence[int]],
    v_mat: Sequence[Sequence[int]],
    w_mat: Sequence[Sequence[int]],
) -> int:
    mx = 0
    for mat in (u_mat, v_mat, w_mat):
        for row in mat:
            for val in row:
                av = -val if val < 0 else val
                if av > mx:
                    mx = av
    return mx


def canonicalize_int_triples(
    u_mat: Sequence[Sequence[int]],
    v_mat: Sequence[Sequence[int]],
    w_mat: Sequence[Sequence[int]],
    mode: int,
) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """Canonicalize signs (and balanced mod-3 reduction in MODE_F3), dropping zero triples."""
    out_u: List[List[int]] = []
    out_v: List[List[int]] = []
    out_w: List[List[int]] = []
    for u_r, v_r, w_r in zip(u_mat, v_mat, w_mat):
        if mode == MODE_F3:
            u = [_balanced_mod3(int(x)) for x in u_r]
            v = [_balanced_mod3(int(x)) for x in v_r]
            w = [_balanced_mod3(int(x)) for x in w_r]
        else:
            u = [int(x) for x in u_r]
            v = [int(x) for x in v_r]
            w = [int(x) for x in w_r]
        if not any(u) or not any(v) or not any(w):
            continue
        for val in u:
            if val != 0:
                if val < 0:
                    u = [-x for x in u]
                    w = [-x for x in w]
                break
        for val in v:
            if val != 0:
                if val < 0:
                    v = [-x for x in v]
                    w = [-x for x in w]
                break
        out_u.append(u)
        out_v.append(v)
        out_w.append(w)
    return out_u, out_v, out_w


def _parse_lincomb_expr(
    expr: str, prefix: str, rows: int, cols: int
) -> List[int]:
    vec = [0] * (rows * cols)
    s = expr.strip()
    if s == "0":
        return vec
    toks = re.findall(r"([+-]?)\s*(?:(\d+)\s*\*\s*)?([a-zA-Z]+)_(\d+)", s)
    if not toks:
        raise ValueError(f"Could not parse linear combination: {expr!r}")
    for sgn_s, coeff_s, pfx, idx_s in toks:
        if pfx != prefix:
            raise ValueError(f"Unexpected prefix {pfx!r} (expected {prefix!r}) in {expr!r}")
        sgn = -1 if sgn_s == "-" else 1
        coeff = int(coeff_s) if coeff_s else 1
        if len(idx_s) == 2:
            ri = int(idx_s[0])
            cj = int(idx_s[1])
            pos = ri * cols + cj
        else:
            raise ValueError(f"Unexpected index {idx_s!r} in {expr!r}")
        if pos < 0 or pos >= rows * cols:
            raise ValueError(f"Index out of bounds {idx_s!r} for {rows}x{cols}")
        vec[pos] += sgn * coeff
    return vec


def parse_bilinear_formula_txt(
    path: Path,
) -> Dict[str, Any]:
    """Parse a Round-3.5/Round-4 verified bilinear `.txt` formula into exact integer matrices."""
    text = path.read_text(encoding="utf-8")
    n = m = p = 0
    mode = MODE_Z
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("# Shape:"):
            ms = re.search(r"<(\d+),(\d+),(\d+)>", s)
            if ms:
                n, m, p = int(ms.group(1)), int(ms.group(2)), int(ms.group(3))
        elif s.startswith("# Ring:"):
            if "F_3" in s:
                mode = MODE_F3
            else:
                mode = MODE_Z
    if n <= 0 or m <= 0 or p <= 0:
        raise ValueError(f"Missing shape header in {path}")

    u_map: Dict[int, List[int]] = {}
    v_map: Dict[int, List[int]] = {}
    c_lines: List[Tuple[int, int, str]] = []
    for line in text.splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        mm = re.match(r"^M_(\d+)\s*=\s*\(([^)]+)\)\s*\*\s*\(([^)]+)\)$", s)
        if mm:
            r_idx = int(mm.group(1))
            u_map[r_idx] = _parse_lincomb_expr(mm.group(2), "a", n, m)
            v_map[r_idx] = _parse_lincomb_expr(mm.group(3), "b", m, p)
            continue
        mc = re.match(r"^c_(\d)(\d)\s*=\s*(.+)$", s)
        if mc:
            c_lines.append((int(mc.group(1)), int(mc.group(2)), mc.group(3).strip()))

    rank = len(u_map)
    if rank == 0 or set(u_map.keys()) != set(range(1, rank + 1)):
        raise ValueError(f"Malformed M_1..M_r definitions in {path}")

    u_mat = [u_map[r_idx] for r_idx in range(1, rank + 1)]
    v_mat = [v_map[r_idx] for r_idx in range(1, rank + 1)]
    w_mat = [[0] * (n * p) for _ in range(rank)]

    for ci, ck, rhs in c_lines:
        c_pos = ci * p + ck
        if rhs == "0":
            continue
        toks = re.findall(r"([+-]?)\s*(?:(\d+)\s*\*\s*)?M_(\d+)", rhs)
        for sgn_s, coeff_s, r_s in toks:
            sgn = -1 if sgn_s == "-" else 1
            coeff = int(coeff_s) if coeff_s else 1
            r_idx = int(r_s) - 1
            w_mat[r_idx][c_pos] += sgn * coeff

    mod_p = 3 if mode == MODE_F3 else 0
    errs = verify_int_mm_tensor(n, m, p, u_mat, v_mat, w_mat, mod_p=mod_p)
    if errs != 0:
        raise ValueError(f"Parsed formula {path} failed exact verify (errs={errs}, mode={mode})")

    return {
        "path": str(path),
        "n": n,
        "m": m,
        "p": p,
        "mode": mode,
        "mode_name": "Z" if mode == MODE_Z else "F3",
        "rank": rank,
        "max_abs_coeff": max_abs_coeff_mats(u_mat, v_mat, w_mat),
        "u_mat": u_mat,
        "v_mat": v_mat,
        "w_mat": w_mat,
    }


def int_mats_to_packed(
    u_mat: Sequence[Sequence[int]],
    v_mat: Sequence[Sequence[int]],
    w_mat: Sequence[Sequence[int]],
    mode: int,
) -> List[PackedTriple]:
    """Pack exact small-integer matrices (`max|c| <= 3`) into canonical 60-bit triples."""
    out: List[PackedTriple] = []
    for u_r, v_r, w_r in zip(u_mat, v_mat, w_mat):
        tr = (vec_to_u60(u_r), vec_to_u60(v_r), vec_to_u60(w_r))
        out.append(canonicalize_packed_triple(tr, mode=mode))
    return out


# ---------------------------------------------------------------------------
# Exact Sub-Tensor Extraction & Active Subspace Compression (F_3 & Exact Z)
# ---------------------------------------------------------------------------

def _eval_subtensor(
    u_sub: Sequence[Sequence[int]],
    v_sub: Sequence[Sequence[int]],
    w_sub: Sequence[Sequence[int]],
    dim_a: int,
    dim_b: int,
    dim_c: int,
    mod_p: int,
) -> List[int]:
    stride_a = dim_b * dim_c
    acc = [0] * (dim_a * dim_b * dim_c)
    for u_r, v_r, w_r in zip(u_sub, v_sub, w_sub):
        u_nz = [(a, u_r[a]) for a in range(dim_a) if u_r[a] != 0]
        v_nz = [(b, v_r[b]) for b in range(dim_b) if v_r[b] != 0]
        w_nz = [(c, w_r[c]) for c in range(dim_c) if w_r[c] != 0]
        for ai, ua in u_nz:
            ba = ai * stride_a
            for bj, vb in v_nz:
                uv = ua * vb
                bab = ba + bj * dim_c
                for ck, wc in w_nz:
                    acc[bab + ck] += uv * wc
    if mod_p == 3:
        return [_balanced_mod3(x) for x in acc]
    return acc


def _matrix_rank_mod_p(rows: Sequence[Sequence[int]], prime: int) -> int:
    """Exact pure-integer Gaussian elimination rank over F_p."""
    if not rows:
        return 0
    n_cols = len(rows[0])
    mat = [[x % prime for x in row] for row in rows]
    rank = 0
    for col in range(n_cols):
        piv = -1
        for r in range(rank, len(mat)):
            if mat[r][col] != 0:
                piv = r
                break
        if piv < 0:
            continue
        if piv != rank:
            mat[rank], mat[piv] = mat[piv], mat[rank]
        inv = _mod_inv(mat[rank][col], prime)
        prow = mat[rank]
        for c in range(col, n_cols):
            prow[c] = (prow[c] * inv) % prime
        for r in range(rank + 1, len(mat)):
            fac = mat[r][col]
            if fac != 0:
                rrow = mat[r]
                for c in range(col, n_cols):
                    rrow[c] = (rrow[c] - fac * prow[c]) % prime
        rank += 1
    return rank


def _extract_unfolding_rows(
    tensor: Sequence[int], dim_a: int, dim_b: int, dim_c: int, axis: int
) -> List[List[int]]:
    stride_a = dim_b * dim_c
    if axis == 0:
        return [
            [tensor[a * stride_a + b * dim_c + c] for b in range(dim_b) for c in range(dim_c)]
            for a in range(dim_a)
        ]
    if axis == 1:
        return [
            [tensor[a * stride_a + b * dim_c + c] for a in range(dim_a) for c in range(dim_c)]
            for b in range(dim_b)
        ]
    return [
        [tensor[a * stride_a + b * dim_c + c] for a in range(dim_a) for b in range(dim_b)]
        for c in range(dim_c)
    ]


def _f3_row_basis_compression(
    rows: Sequence[Sequence[int]],
) -> Tuple[List[int], List[List[int]]]:
    """Exact F_3 row-basis compression: returns (pivot_indices, lift_matrix L in {-1,0,+1})
    such that rows[i] == sum_j L[i][j] * rows[pivots[j]] (mod 3) for every i.
    """
    n_rows = len(rows)
    if n_rows == 0:
        return [], []
    n_cols = len(rows[0])
    # Transpose: columns of M are original rows[0..n_rows-1]. RREF of M gives pivots and exact coordinates!
    # Keep only nonzero columns of original rows to speed up RREF
    nz_cols = [c for c in range(n_cols) if any((rows[r][c] % 3) != 0 for r in range(n_rows))]
    if not nz_cols:
        return [], [[] for _ in range(n_rows)]

    mat = [[rows[r][c] % 3 for r in range(n_rows)] for c in nz_cols]
    m_eq = len(mat)
    piv_cols: List[int] = []
    piv_rows: List[int] = []
    cur_r = 0
    for col in range(n_rows):
        if cur_r >= m_eq:
            break
        piv = -1
        for r in range(cur_r, m_eq):
            if mat[r][col] != 0:
                piv = r
                break
        if piv < 0:
            continue
        if piv != cur_r:
            mat[cur_r], mat[piv] = mat[piv], mat[cur_r]
        if mat[cur_r][col] == 2:
            mat[cur_r] = [(2 * x) % 3 for x in mat[cur_r]]
        for r in range(m_eq):
            if r != cur_r and mat[r][col] != 0:
                fac = mat[r][col]
                rrow = mat[r]
                prow = mat[cur_r]
                for j in range(col, n_rows):
                    rrow[j] = (rrow[j] - fac * prow[j]) % 3
        piv_cols.append(col)
        piv_rows.append(cur_r)
        cur_r += 1

    d = len(piv_cols)
    lift: List[List[int]] = [[0] * d for _ in range(n_rows)]
    for j, pcol in enumerate(piv_cols):
        lift[pcol][j] = 1
    piv_set = set(piv_cols)
    for orig_r in range(n_rows):
        if orig_r in piv_set:
            continue
        for j, pr in enumerate(piv_rows):
            lift[orig_r][j] = _balanced_mod3(mat[pr][orig_r])
    return piv_cols, lift


def _z_signed_slice_compression(
    rows: Sequence[Sequence[int]],
) -> Tuple[List[int], List[List[int]]]:
    """Exact Z signed-slice quotient compression: drops zero slices and merges identical/negated slices.

    Guarantees every row of L has L1-norm <= 1, so ternary {-1,0,+1} core factors lift strictly
    to ternary {-1,0,+1} full-space factors with ZERO coefficient blow-up!
    """
    n_rows = len(rows)
    pivots: List[int] = []
    canon_map: Dict[Tuple[int, ...], Tuple[int, int]] = {}
    row_ref: List[Optional[Tuple[int, int]]] = [None] * n_rows

    for idx, row in enumerate(rows):
        first_nz = 0
        for val in row:
            if val != 0:
                first_nz = val
                break
        if first_nz == 0:
            continue
        sgn = 1 if first_nz > 0 else -1
        key = tuple(sgn * val for val in row)
        if key not in canon_map:
            p_idx = len(pivots)
            pivots.append(idx)
            canon_map[key] = (p_idx, sgn)
            row_ref[idx] = (p_idx, 1)
        else:
            p_idx, piv_sgn = canon_map[key]
            # rows[idx] = (sgn * piv_sgn) * rows[pivots[p_idx]]
            row_ref[idx] = (p_idx, sgn * piv_sgn)

    d = len(pivots)
    lift: List[List[int]] = [[0] * d for _ in range(n_rows)]
    for idx, ref in enumerate(row_ref):
        if ref is not None:
            p_idx, rel_sgn = ref
            lift[idx][p_idx] = rel_sgn
    return pivots, lift


def _z_unimodular_slice_compression(
    rows: Sequence[Sequence[int]],
) -> Tuple[List[int], List[List[int]]]:
    """Exact pure-integer unimodular row compression over Z (falls back cleanly to signed-slice).

    First performs signed-slice deduplication, then attempts exact unit-pivot integer elimination
    to collapse any slice that is an exact +/-1 integer combination of pivot slices.
    """
    piv_s, lift_s = _z_signed_slice_compression(rows)
    if len(piv_s) <= 2:
        return piv_s, lift_s

    # Work on the signed-slice representatives
    rep_rows = [list(rows[i]) for i in piv_s]
    n_rep = len(rep_rows)
    n_cols = len(rep_rows[0])
    nz_cols = [c for c in range(n_cols) if any(rep_rows[r][c] != 0 for r in range(n_rep))]
    if not nz_cols:
        return piv_s, lift_s

    # Exact integer Gauss-Jordan on transposed matrix M[c][r] = rep_rows[r][c] using +/-1 pivots
    # with greedy column ordering so a single non-unit column never aborts other exact reductions!
    mat = [[rep_rows[r][c] for r in range(n_rep)] for c in nz_cols]
    m_eq = len(mat)
    piv_cols: List[int] = []
    piv_rows: List[int] = []
    used_cols: Set[int] = set()
    cur_r = 0
    for _step in range(n_rep):
        if cur_r >= m_eq:
            break
        best_col = -1
        best_row = -1
        for col in range(n_rep):
            if col in used_cols:
                continue
            for r in range(cur_r, m_eq):
                if mat[r][col] == 1 or mat[r][col] == -1:
                    best_col = col
                    best_row = r
                    break
            if best_col >= 0:
                break
        if best_col < 0:
            break
        if best_row != cur_r:
            mat[cur_r], mat[best_row] = mat[best_row], mat[cur_r]
        if mat[cur_r][best_col] == -1:
            mat[cur_r] = [-x for x in mat[cur_r]]
        prow = mat[cur_r]
        overflow = False
        for r in range(m_eq):
            if r != cur_r and mat[r][best_col] != 0:
                fac = mat[r][best_col]
                rrow = mat[r]
                for j in range(n_rep):
                    nv = rrow[j] - fac * prow[j]
                    if nv < -8 or nv > 8:
                        overflow = True
                        break
                    rrow[j] = nv
                if overflow:
                    break
        if overflow:
            return piv_s, lift_s
        used_cols.add(best_col)
        piv_cols.append(best_col)
        piv_rows.append(cur_r)
        cur_r += 1

    # Verify every remaining non-pivot row of mat is identically zero
    for r in range(cur_r, m_eq):
        if any(x != 0 for x in mat[r]):
            return piv_s, lift_s

    d = len(piv_cols)
    if d == 0 or d == n_rep:
        return piv_s, lift_s

    # Build rep_lift[rep_idx][j] so rep_rows[rep_idx] == sum_j rep_lift[rep_idx][j] * rep_rows[piv_cols[j]]
    rep_lift: List[List[int]] = [[0] * d for _ in range(n_rep)]
    piv_set = set(piv_cols)
    for j, pc in enumerate(piv_cols):
        rep_lift[pc][j] = 1
    for rep_idx in range(n_rep):
        if rep_idx in piv_set:
            continue
        for j, pr in enumerate(piv_rows):
            rep_lift[rep_idx][j] = mat[pr][rep_idx]
        # Keep L1 norm of lift rows modest (<= 3) so lifted ternary factors fit exact 3-bit Z {-3..+3}!
        if sum((-x if x < 0 else x) for x in rep_lift[rep_idx]) > 3:
            return piv_s, lift_s

    # Verify exact equality of every rep_row
    for rep_idx in range(n_rep):
        for c in nz_cols:
            got = 0
            for j, pc in enumerate(piv_cols):
                got += rep_lift[rep_idx][j] * rep_rows[pc][c]
            if got != rep_rows[rep_idx][c]:
                return piv_s, lift_s

    # Compose with signed-slice lift_s: full_lift = lift_s * rep_lift
    final_pivs = [piv_s[pc] for pc in piv_cols]
    n_orig = len(rows)
    full_lift: List[List[int]] = [[0] * d for _ in range(n_orig)]
    for orig_i in range(n_orig):
        for rep_idx in range(n_rep):
            coef = lift_s[orig_i][rep_idx]
            if coef != 0:
                for j in range(d):
                    full_lift[orig_i][j] += coef * rep_lift[rep_idx][j]
    return final_pivs, full_lift


def compress_subtensor(
    tensor: Sequence[int],
    dim_a: int,
    dim_b: int,
    dim_c: int,
    mode: int,
    allow_unimodular_z: bool = True,
) -> Dict[str, Any]:
    """Compress a sub-tensor to its exact active subspace `(dA, dB, dC)` with exact lifting matrices."""
    rows_a = _extract_unfolding_rows(tensor, dim_a, dim_b, dim_c, 0)
    rows_b = _extract_unfolding_rows(tensor, dim_a, dim_b, dim_c, 1)
    rows_c = _extract_unfolding_rows(tensor, dim_a, dim_b, dim_c, 2)

    if mode == MODE_F3:
        piv_a, lift_a = _f3_row_basis_compression(rows_a)
        piv_b, lift_b = _f3_row_basis_compression(rows_b)
        piv_c, lift_c = _f3_row_basis_compression(rows_c)
        unfold_lb = max(len(piv_a), len(piv_b), len(piv_c))
    else:
        # Exact rank lower bound via mod 1009 (Z-rank >= Q-rank >= F_1009-rank >= F_3-rank!)
        r_a = _matrix_rank_mod_p(rows_a, 1009)
        r_b = _matrix_rank_mod_p(rows_b, 1009)
        r_c = _matrix_rank_mod_p(rows_c, 1009)
        unfold_lb = max(r_a, r_b, r_c)
        if allow_unimodular_z:
            piv_a, lift_a = _z_unimodular_slice_compression(rows_a)
            piv_b, lift_b = _z_unimodular_slice_compression(rows_b)
            piv_c, lift_c = _z_unimodular_slice_compression(rows_c)
        else:
            piv_a, lift_a = _z_signed_slice_compression(rows_a)
            piv_b, lift_b = _z_signed_slice_compression(rows_b)
            piv_c, lift_c = _z_signed_slice_compression(rows_c)

    da, db, dc = len(piv_a), len(piv_b), len(piv_c)
    stride_a = dim_b * dim_c
    core: List[int] = [0] * (da * db * dc)
    for i, pa in enumerate(piv_a):
        for j, pb in enumerate(piv_b):
            for k, pc in enumerate(piv_c):
                val = tensor[pa * stride_a + pb * dim_c + pc]
                core[(i * db + j) * dc + k] = _balanced_mod3(val) if mode == MODE_F3 else val

    return {
        "da": da,
        "db": db,
        "dc": dc,
        "piv_a": piv_a,
        "piv_b": piv_b,
        "piv_c": piv_c,
        "lift_a": lift_a,
        "lift_b": lift_b,
        "lift_c": lift_c,
        "core": core,
        "unfold_lb": unfold_lb,
    }


def lift_core_solution(
    comp: Dict[str, Any],
    u_core: Sequence[Sequence[int]],
    v_core: Sequence[Sequence[int]],
    w_core: Sequence[Sequence[int]],
    mode: int,
) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """Lift a rank-R' core decomposition back into full `(dim_a, dim_b, dim_c)` coordinates."""
    lift_a = comp["lift_a"]
    lift_b = comp["lift_b"]
    lift_c = comp["lift_c"]
    dim_a = len(lift_a)
    dim_b = len(lift_b)
    dim_c = len(lift_c)
    da, db, dc = int(comp["da"]), int(comp["db"]), int(comp["dc"])

    u_full: List[List[int]] = []
    v_full: List[List[int]] = []
    w_full: List[List[int]] = []
    for ur, vr, wr in zip(u_core, v_core, w_core):
        if not any(ur) or not any(vr) or not any(wr):
            continue
        uf = [0] * dim_a
        for a in range(dim_a):
            s = 0
            la = lift_a[a]
            for i in range(da):
                if la[i] != 0 and ur[i] != 0:
                    s += la[i] * ur[i]
            uf[a] = _balanced_mod3(s) if mode == MODE_F3 else s
        vf = [0] * dim_b
        for b in range(dim_b):
            s = 0
            lb = lift_b[b]
            for j in range(db):
                if lb[j] != 0 and vr[j] != 0:
                    s += lb[j] * vr[j]
            vf[b] = _balanced_mod3(s) if mode == MODE_F3 else s
        wf = [0] * dim_c
        for c in range(dim_c):
            s = 0
            lc = lift_c[c]
            for k in range(dc):
                if lc[k] != 0 and wr[k] != 0:
                    s += lc[k] * wr[k]
            wf[c] = _balanced_mod3(s) if mode == MODE_F3 else s
        if any(uf) and any(vf) and any(wf):
            u_full.append(uf)
            v_full.append(vf)
            w_full.append(wf)
    return canonicalize_int_triples(u_full, v_full, w_full, mode=mode)


# ---------------------------------------------------------------------------
# Pure-Integer Tseitin DIMACS CNF Encoder (Exact F_3 AND Exact Z Ternary)
# ---------------------------------------------------------------------------

class _CnfBuilder:
    __slots__ = ("n_vars", "clauses", "unsat")

    def __init__(self) -> None:
        self.n_vars: int = 0
        self.clauses: List[Tuple[int, ...]] = []
        self.unsat: bool = False

    def new_var(self) -> int:
        self.n_vars += 1
        return self.n_vars

    def new_ternary(self) -> Tuple[int, int]:
        """Allocate ternary variable `(p, n)` in `{-1, 0, +1}` with mutual exclusion `(-p v -n)`."""
        p = self.new_var()
        n = self.new_var()
        self.clauses.append((-p, -n))
        return p, n

    def add_clause(self, lits: Sequence[int]) -> None:
        if not lits:
            self.unsat = True
            return
        self.clauses.append(tuple(lits))

    def neq_lits(self, tv: Tuple[int, int], val: int) -> Tuple[int, ...]:
        """Clause prefix that is TRUE iff ternary variable `tv != val`."""
        p, n = tv
        if val == 1:
            return (-p,)
        if val == -1:
            return (-n,)
        return (p, n)

    def force_ternary_eq(self, tv: Tuple[int, int], val: int) -> None:
        p, n = tv
        if val == 1:
            self.add_clause((p,))
            self.add_clause((-n,))
        elif val == -1:
            self.add_clause((-p,))
            self.add_clause((n,))
        elif val == 0:
            self.add_clause((-p,))
            self.add_clause((-n,))
        else:
            self.unsat = True

    def encode_ternary_mul(self, x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
        """Exact Tseitin product `z = x * y` over `{-1, 0, +1}` (2 vars, 13 clauses, zero aux vars)."""
        xp, xn = x
        yp, yn = y
        zp, zn = self.new_ternary()
        # zp <-> (xp & yp) | (xn & yn)
        self.add_clause((-xp, -yp, zp))
        self.add_clause((-xn, -yn, zp))
        self.add_clause((-zp, xp, xn))
        self.add_clause((-zp, yp, yn))
        self.add_clause((-zp, -xp, -yn))
        self.add_clause((-zp, -xn, -yp))
        # zn <-> (xp & yn) | (xn & yp)
        self.add_clause((-xp, -yn, zn))
        self.add_clause((-xn, -yp, zn))
        self.add_clause((-zn, xp, xn))
        self.add_clause((-zn, yp, yn))
        self.add_clause((-zn, -xp, -yp))
        self.add_clause((-zn, -xn, -yn))
        return zp, zn

    def encode_f3_add(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        """Exact Tseitin binary F_3 adder `c == a + b (mod 3)` in `{-1, 0, +1}`."""
        c = self.new_ternary()
        cp, cn = c
        for va in (-1, 0, 1):
            na = self.neq_lits(a, va)
            for vb in (-1, 0, 1):
                nb = self.neq_lits(b, vb)
                vc = _balanced_mod3(va + vb)
                if vc == 1:
                    self.add_clause(na + nb + (cp,))
                elif vc == -1:
                    self.add_clause(na + nb + (cn,))
                else:
                    self.add_clause(na + nb + (-cp,))
                    self.add_clause(na + nb + (-cn,))
        return c

    def encode_f3_sum_eq(self, terms: Sequence[Tuple[int, int]], target: int) -> None:
        """Encode `sum(terms) == target (mod 3)` for `target in {-1, 0, +1}`."""
        tgt = _balanced_mod3(target)
        k = len(terms)
        if k == 0:
            if tgt != 0:
                self.unsat = True
            return
        if k == 1:
            self.force_ternary_eq(terms[0], tgt)
            return
        cur = terms[0]
        for idx in range(1, k - 1):
            cur = self.encode_f3_add(cur, terms[idx])
        # Final step: cur + terms[k - 1] == tgt (mod 3) without allocating a final variable
        last = terms[k - 1]
        lp, ln = last
        for va in (-1, 0, 1):
            na = self.neq_lits(cur, va)
            vb = _balanced_mod3(tgt - va)
            if vb == 1:
                self.add_clause(na + (lp,))
            elif vb == -1:
                self.add_clause(na + (ln,))
            else:
                self.add_clause(na + (-lp,))
                self.add_clause(na + (-ln,))

    def encode_z_sum_eq(self, terms: Sequence[Tuple[int, int]], target: int) -> None:
        """Encode exact Z sum `sum(terms) == target` via arc-consistent one-hot DP counter."""
        k = len(terms)
        if target < -k or target > k:
            self.unsat = True
            return
        if k == 0:
            if target != 0:
                self.unsat = True
            return
        if k == 1:
            self.force_ternary_eq(terms[0], target)
            return

        # Compute reachable partial-sum sets V_r for r = 0 .. k-2
        v_sets: List[List[int]] = []
        for r in range(k - 1):
            lo = max(-(r + 1), target - (k - 1 - r))
            hi = min(r + 1, target + (k - 1 - r))
            if lo > hi:
                self.unsat = True
                return
            v_sets.append(list(range(lo, hi + 1)))

        # Step r = 0: tie state literals directly to terms[0]
        t0p, t0n = terms[0]
        prev_lits: Dict[int, int] = {}
        v0 = set(v_sets[0])
        if 1 not in v0:
            self.add_clause((-t0p,))
        else:
            prev_lits[1] = t0p
        if -1 not in v0:
            self.add_clause((-t0n,))
        else:
            prev_lits[-1] = t0n
        if 0 not in v0:
            self.add_clause((t0p, t0n))
        else:
            z0 = self.new_var()
            self.add_clause((t0p, t0n, z0))
            self.add_clause((-z0, -t0p))
            self.add_clause((-z0, -t0n))
            prev_lits[0] = z0

        # Intermediate steps r = 1 .. k - 2
        for r in range(1, k - 1):
            cur_vals = v_sets[r]
            cur_lits: Dict[int, int] = {v: self.new_var() for v in cur_vals}
            # Exactly one of cur_lits
            self.add_clause([cur_lits[v] for v in cur_vals])
            for i in range(len(cur_vals)):
                vi = cur_lits[cur_vals[i]]
                for j in range(i + 1, len(cur_vals)):
                    self.add_clause((-vi, -cur_lits[cur_vals[j]]))
            tr = terms[r]
            for u, u_lit in prev_lits.items():
                for d in (-1, 0, 1):
                    v = u + d
                    nd = self.neq_lits(tr, d)
                    if v in cur_lits:
                        self.add_clause((-u_lit,) + nd + (cur_lits[v],))
                    else:
                        self.add_clause((-u_lit,) + nd)
            prev_lits = cur_lits

        # Final step r = k - 1: sum must hit target exactly
        last = terms[k - 1]
        lp, ln = last
        for u, u_lit in prev_lits.items():
            d = target - u
            if d == 1:
                self.add_clause((-u_lit, lp))
            elif d == -1:
                self.add_clause((-u_lit, ln))
            elif d == 0:
                self.add_clause((-u_lit, -lp))
                self.add_clause((-u_lit, -ln))
            else:
                self.add_clause((-u_lit,))

    def encode_first_nz_positive(self, vec: Sequence[Tuple[int, int]]) -> None:
        """Exact sign canonicalization: first nonzero entry of `vec` MUST be `+1` (never `-1`)."""
        if not vec:
            return
        # Entry 0 cannot be -1
        self.add_clause((-vec[0][1],))
        prev_seen = 0
        for idx in range(1, len(vec)):
            seen = self.new_var()
            p_prev, n_prev = vec[idx - 1]
            # seen -> prev_seen | p_prev | n_prev
            if prev_seen == 0:
                self.add_clause((-seen, p_prev, n_prev))
            else:
                self.add_clause((-seen, prev_seen, p_prev, n_prev))
            # If vec[idx] == -1, must have seen a nonzero before idx
            self.add_clause((-vec[idx][1], seen))
            prev_seen = seen

    def encode_lex_le(self, bits_a: Sequence[int], bits_b: Sequence[int]) -> None:
        """Exact lexicographic constraint `bits_a <= bits_b` (MSB first) via Tseitin equality chain."""
        assert len(bits_a) == len(bits_b)
        if not bits_a:
            return
        # eq_prev holds if bits_a[0..t-1] == bits_b[0..t-1]
        # At t = 0: must satisfy (a0 -> b0), i.e., (-a0 v b0)
        self.add_clause((-bits_a[0], bits_b[0]))
        if len(bits_a) == 1:
            return
        eq_prev = self.new_var()
        # eq_prev <- (a0 == b0) (we only need equality-holds implies next step, so (a0==b0) -> eq_prev!)
        self.add_clause((-bits_a[0], -bits_b[0], eq_prev))
        self.add_clause((bits_a[0], bits_b[0], eq_prev))
        for t in range(1, len(bits_a)):
            at = bits_a[t]
            bt = bits_b[t]
            # eq_prev -> (at -> bt)
            self.add_clause((-eq_prev, -at, bt))
            if t + 1 < len(bits_a):
                eq_next = self.new_var()
                # (eq_prev & (at == bt)) -> eq_next
                self.add_clause((-eq_prev, -at, -bt, eq_next))
                self.add_clause((-eq_prev, at, bt, eq_next))
                eq_prev = eq_next

    def to_dimacs(self) -> str:
        if self.unsat:
            return "p cnf 1 2\n1 0\n-1 0\n"
        lines = [f"p cnf {self.n_vars} {len(self.clauses)}"]
        for cl in self.clauses:
            lines.append(" ".join(str(lit) for lit in cl) + " 0")
        return "\n".join(lines) + "\n"


def encode_subtensor_rank_cnf(
    core: Sequence[int],
    da: int,
    db: int,
    dc: int,
    target_rank: int,
    mode: int,
    symmetry_break: bool = True,
) -> Tuple[_CnfBuilder, Dict[str, Any]]:
    """Build exact Tseitin CNF asking whether `core[da x db x dc]` has rank `<= target_rank`."""
    cnf = _CnfBuilder()
    if target_rank < 0 or da <= 0 or db <= 0 or dc <= 0:
        cnf.unsat = True
        return cnf, {}

    # Quick Z range bound check
    if mode == MODE_Z:
        for val in core:
            if val < -target_rank or val > target_rank:
                cnf.unsat = True
                return cnf, {}

    # Allocate ternary factor variables u[r][i], v[r][j], w[r][k]
    u_vars: List[List[Tuple[int, int]]] = [
        [cnf.new_ternary() for _ in range(da)] for _ in range(target_rank)
    ]
    v_vars: List[List[Tuple[int, int]]] = [
        [cnf.new_ternary() for _ in range(db)] for _ in range(target_rank)
    ]
    w_vars: List[List[Tuple[int, int]]] = [
        [cnf.new_ternary() for _ in range(dc)] for _ in range(target_rank)
    ]

    if symmetry_break and target_rank > 0:
        for r in range(target_rank):
            cnf.encode_first_nz_positive(u_vars[r])
            cnf.encode_first_nz_positive(v_vars[r])
        # Lexicographic order on (u_r, v_r) bit keys across r = 0 .. target_rank - 1
        keys: List[List[int]] = []
        for r in range(target_rank):
            bits: List[int] = []
            for p_v, n_v in u_vars[r]:
                bits.append(p_v)
                bits.append(n_v)
            for p_v, n_v in v_vars[r]:
                bits.append(p_v)
                bits.append(n_v)
            keys.append(bits)
        for r in range(target_rank - 1):
            cnf.encode_lex_le(keys[r], keys[r + 1])

    # Pair the two smallest dimensions for shared intermediate products `q`!
    dims = (da, db, dc)
    # pair_mode: 0 -> pair (A,B)*C, 1 -> pair (A,C)*B, 2 -> pair (B,C)*A
    prod_ab = da * db
    prod_ac = da * dc
    prod_bc = db * dc
    if prod_ab <= prod_ac and prod_ab <= prod_bc:
        pair_mode = 0
        q_vars_ab = [
            [[cnf.encode_ternary_mul(u_vars[r][i], v_vars[r][j]) for j in range(db)] for i in range(da)]
            for r in range(target_rank)
        ]
    elif prod_ac <= prod_bc:
        pair_mode = 1
        q_vars_ac = [
            [[cnf.encode_ternary_mul(u_vars[r][i], w_vars[r][k]) for k in range(dc)] for i in range(da)]
            for r in range(target_rank)
        ]
    else:
        pair_mode = 2
        q_vars_bc = [
            [[cnf.encode_ternary_mul(v_vars[r][j], w_vars[r][k]) for k in range(dc)] for j in range(db)]
            for r in range(target_rank)
        ]

    # Encode scalar entry equations for all (i, j, k)
    for i in range(da):
        for j in range(db):
            for k in range(dc):
                terms: List[Tuple[int, int]] = []
                for r in range(target_rank):
                    if pair_mode == 0:
                        t_r = cnf.encode_ternary_mul(q_vars_ab[r][i][j], w_vars[r][k])
                    elif pair_mode == 1:
                        t_r = cnf.encode_ternary_mul(q_vars_ac[r][i][k], v_vars[r][j])
                    else:
                        t_r = cnf.encode_ternary_mul(q_vars_bc[r][j][k], u_vars[r][i])
                    terms.append(t_r)
                tgt = int(core[(i * db + j) * dc + k])
                if mode == MODE_F3:
                    cnf.encode_f3_sum_eq(terms, tgt)
                else:
                    cnf.encode_z_sum_eq(terms, tgt)

    meta = {
        "da": da,
        "db": db,
        "dc": dc,
        "target_rank": target_rank,
        "u_vars": u_vars,
        "v_vars": v_vars,
        "w_vars": w_vars,
        "dims": dims,
    }
    return cnf, meta


def _decode_ternary_model(
    model_true: Set[int], var_grid: Sequence[Sequence[Tuple[int, int]]]
) -> List[List[int]]:
    out: List[List[int]] = []
    for row in var_grid:
        vals: List[int] = []
        for p_v, n_v in row:
            pv = 1 if p_v in model_true else 0
            nv = 1 if n_v in model_true else 0
            if pv and nv:
                raise ValueError("Invalid SAT model: both +1 and -1 set")
            vals.append(1 if pv else (-1 if nv else 0))
        out.append(vals)
    return out


def solve_cnf_cadical(
    cnf: _CnfBuilder,
    meta: Dict[str, Any],
    *,
    cadical_exe: Path = DEFAULT_CADICAL_EXE,
    conflict_limit: int = 25000,
    timeout_sec: int = 5,
    seed: int = 1,
) -> Dict[str, Any]:
    """Invoke pure-integer CaDiCaL 2.1.2 on `cnf` with bounded conflict budget."""
    t0 = time.perf_counter_ns()
    if cnf.unsat:
        return {
            "status": "UNSAT",
            "wall_ns": time.perf_counter_ns() - t0,
            "n_vars": cnf.n_vars,
            "n_clauses": len(cnf.clauses),
        }

    dimacs = cnf.to_dimacs()
    with tempfile.TemporaryDirectory() as td:
        cnf_path = Path(td).joinpath("subtensor.cnf")
        cnf_path.write_text(dimacs, encoding="utf-8")
        cmd = [
            str(cadical_exe),
            "-q",
            "-c",
            str(int(conflict_limit)),
            f"--seed={int(seed)}",
            str(cnf_path),
        ]
        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=max(1, int(timeout_sec)),
                check=False,
            )
        except subprocess.TimeoutExpired:
            return {
                "status": "TIMEOUT",
                "wall_ns": time.perf_counter_ns() - t0,
                "n_vars": cnf.n_vars,
                "n_clauses": len(cnf.clauses),
            }

    wall_ns = time.perf_counter_ns() - t0
    rc = int(proc.returncode)
    if rc == 20:
        return {
            "status": "UNSAT",
            "wall_ns": wall_ns,
            "n_vars": cnf.n_vars,
            "n_clauses": len(cnf.clauses),
        }
    if rc == 10:
        model_true: Set[int] = set()
        for line in proc.stdout.splitlines():
            s = line.strip()
            if s.startswith("v ") or s == "v":
                for tok in s.split()[1:]:
                    lit = int(tok)
                    if lit > 0:
                        model_true.add(lit)
        u_core = _decode_ternary_model(model_true, meta["u_vars"])
        v_core = _decode_ternary_model(model_true, meta["v_vars"])
        w_core = _decode_ternary_model(model_true, meta["w_vars"])
        return {
            "status": "SAT",
            "wall_ns": wall_ns,
            "n_vars": cnf.n_vars,
            "n_clauses": len(cnf.clauses),
            "u_core": u_core,
            "v_core": v_core,
            "w_core": w_core,
        }
    return {
        "status": "UNKNOWN",
        "rc": rc,
        "wall_ns": wall_ns,
        "n_vars": cnf.n_vars,
        "n_clauses": len(cnf.clauses),
    }


# ---------------------------------------------------------------------------
# Overlap-Guided Subset Selection & Local Rank-Reduction Driver
# ---------------------------------------------------------------------------

def _vec_supp_mask(vec: Sequence[int]) -> int:
    m = 0
    for idx, val in enumerate(vec):
        if val != 0:
            m |= 1 << idx
    return m


def _canon_key_tuple(vec: Sequence[int], mode: int) -> Tuple[int, ...]:
    vals = [_balanced_mod3(x) for x in vec] if mode == MODE_F3 else [int(x) for x in vec]
    sgn = 1
    for x in vals:
        if x != 0:
            sgn = 1 if x > 0 else -1
            break
    return tuple(sgn * x for x in vals)


def _vec_in_span_mod_p(basis: Sequence[Tuple[int, List[int]]], vec: Sequence[int], prime: int) -> bool:
    """Return True iff `vec (mod prime)` lies in the span of echelon `basis`."""
    v = [int(x) % prime for x in vec]
    for pcol, brow in basis:
        c = v[pcol]
        if c != 0:
            for idx in range(pcol, len(v)):
                v[idx] = (v[idx] - c * brow[idx]) % prime
    return not any(v)


def _add_to_span_mod_p(basis: List[Tuple[int, List[int]]], vec: Sequence[int], prime: int) -> bool:
    """Insert `vec (mod prime)` into echelon `basis`; returns True iff rank increased."""
    v = [int(x) % prime for x in vec]
    for pcol, brow in basis:
        c = v[pcol]
        if c != 0:
            for idx in range(pcol, len(v)):
                v[idx] = (v[idx] - c * brow[idx]) % prime
    pcol = -1
    for idx, val in enumerate(v):
        if val != 0:
            pcol = idx
            break
    if pcol < 0:
        return False
    inv = _mod_inv(v[pcol], prime)
    for idx in range(pcol, len(v)):
        v[idx] = (v[idx] * inv) % prime
    basis.append((pcol, v))
    return True


def generate_overlap_subsets(
    u_mat: Sequence[Sequence[int]],
    v_mat: Sequence[Sequence[int]],
    w_mat: Sequence[Sequence[int]],
    mode: int,
    k_values: Sequence[int] = (4, 5, 6, 7),
    max_candidates: int = 120,
) -> List[Tuple[int, ...]]:
    """Generate diverse high-overlap & low-span-rank `k`-triple subsets prioritized by U/V/W structure."""
    rank = len(u_mat)
    if rank < 2:
        return []
    prime = 3 if mode == MODE_F3 else 1009
    u_supp = [_vec_supp_mask(row) for row in u_mat]
    v_supp = [_vec_supp_mask(row) for row in v_mat]
    w_supp = [_vec_supp_mask(row) for row in w_mat]
    u_key = [_canon_key_tuple(row, mode) for row in u_mat]
    v_key = [_canon_key_tuple(row, mode) for row in v_mat]
    w_key = [_canon_key_tuple(row, mode) for row in w_mat]

    # Precompute pairwise affinity scores (pure integer)
    pair_score: List[List[int]] = [[0] * rank for _ in range(rank)]
    for i in range(rank):
        for j in range(i + 1, rank):
            eq_bonus = (
                (80 if u_key[i] == u_key[j] else 0)
                + (80 if v_key[i] == v_key[j] else 0)
                + (80 if w_key[i] == w_key[j] else 0)
            )
            ov = (
                (u_supp[i] & u_supp[j]).bit_count()
                + (v_supp[i] & v_supp[j]).bit_count()
                + (w_supp[i] & w_supp[j]).bit_count()
            )
            un = (
                (u_supp[i] | u_supp[j]).bit_count()
                + (v_supp[i] | v_supp[j]).bit_count()
                + (w_supp[i] | w_supp[j]).bit_count()
            )
            sc = eq_bonus + (6 * ov) - un
            pair_score[i][j] = sc
            pair_score[j][i] = sc

    seen: Set[Tuple[int, ...]] = set()
    scored: List[Tuple[int, Tuple[int, ...]]] = []
    max_k = min(rank, max(k_values))

    # Phase A: Span-membership-guided cluster growth (directly targets max(dA, dB, dC) <= k - 1!)
    for strat in range(5):
        for seed_i in range(rank):
            cur: List[int] = [seed_i]
            cur_set: Set[int] = {seed_i}
            su, sv, sw = u_supp[seed_i], v_supp[seed_i], w_supp[seed_i]
            bu: List[Tuple[int, List[int]]] = []
            bv: List[Tuple[int, List[int]]] = []
            bw: List[Tuple[int, List[int]]] = []
            _add_to_span_mod_p(bu, u_mat[seed_i], prime)
            _add_to_span_mod_p(bv, v_mat[seed_i], prime)
            _add_to_span_mod_p(bw, w_mat[seed_i], prime)

            for step_sz in range(2, max_k + 1):
                best_j = -1
                best_sc = -1_000_000
                for j in range(rank):
                    if j in cur_set:
                        continue
                    in_u = 1 if _vec_in_span_mod_p(bu, u_mat[j], prime) else 0
                    in_v = 1 if _vec_in_span_mod_p(bv, v_mat[j], prime) else 0
                    in_w = 1 if _vec_in_span_mod_p(bw, w_mat[j], prime) else 0
                    add_u = (u_supp[j] & (~su)).bit_count()
                    add_v = (v_supp[j] & (~sv)).bit_count()
                    add_w = (w_supp[j] & (~sw)).bit_count()
                    ov_u = (u_supp[j] & su).bit_count()
                    ov_v = (v_supp[j] & sv).bit_count()
                    ov_w = (w_supp[j] & sw).bit_count()
                    # Extra bonus if adding j keeps ALL 3 span dimensions strictly below step_sz!
                    du_n = len(bu) + (0 if in_u else 1)
                    dv_n = len(bv) + (0 if in_v else 1)
                    dw_n = len(bw) + (0 if in_w else 1)
                    all_dep = 1 if (du_n < step_sz and dv_n < step_sz and dw_n < step_sz) else 0
                    if strat == 0:
                        sc = (160 * all_dep) + (110 * in_u) + (70 * (in_v + in_w)) + (5 * ov_u) - (4 * add_u) - (2 * (add_v + add_w))
                    elif strat == 1:
                        sc = (160 * all_dep) + (110 * in_v) + (70 * (in_u + in_w)) + (5 * ov_v) - (4 * add_v) - (2 * (add_u + add_w))
                    elif strat == 2:
                        sc = (160 * all_dep) + (110 * in_w) + (70 * (in_u + in_v)) + (5 * ov_w) - (4 * add_w) - (2 * (add_u + add_v))
                    elif strat == 3:
                        # Pure span-volume minimizer
                        sc = (220 * all_dep) + (90 * (in_u + in_v + in_w)) - (du_n * dv_n * dw_n) - (add_u + add_v + add_w)
                    else:
                        sc = (140 * all_dep) + (60 * (in_u + in_v + in_w)) + (4 * (ov_u + ov_v + ov_w)) - (3 * (add_u + add_v + add_w))
                    sc += sum(pair_score[j][x] for x in cur) // max(1, len(cur))
                    if sc > best_sc:
                        best_sc = sc
                        best_j = j
                if best_j < 0:
                    break
                cur.append(best_j)
                cur_set.add(best_j)
                su |= u_supp[best_j]
                sv |= v_supp[best_j]
                sw |= w_supp[best_j]
                _add_to_span_mod_p(bu, u_mat[best_j], prime)
                _add_to_span_mod_p(bv, v_mat[best_j], prime)
                _add_to_span_mod_p(bw, w_mat[best_j], prime)
                if step_sz in k_values:
                    key_t = tuple(sorted(cur))
                    if key_t not in seen:
                        seen.add(key_t)
                        span_max = max(len(bu), len(bv), len(bw))
                        span_slack = (step_sz - span_max) * 400
                        span_vol = len(bu) * len(bv) * len(bw)
                        prio = span_slack - (span_vol * 2) - (su.bit_count() + sv.bit_count() + sw.bit_count())
                        scored.append((prio, key_t))

    # Phase B: Top collinear-pair seeded clusters (seed from pairs sharing U, V, or W vector!)
    collinear_pairs: List[Tuple[int, int, int]] = []
    for i in range(rank):
        for j in range(i + 1, rank):
            eq_cnt = (
                (1 if u_key[i] == u_key[j] else 0)
                + (1 if v_key[i] == v_key[j] else 0)
                + (1 if w_key[i] == w_key[j] else 0)
            )
            if eq_cnt > 0:
                collinear_pairs.append((pair_score[i][j], i, j))
    collinear_pairs.sort(reverse=True)
    for _ps, si, sj in collinear_pairs[:48]:
        cur = [si, sj]
        cur_set = {si, sj}
        su = u_supp[si] | u_supp[sj]
        sv = v_supp[si] | v_supp[sj]
        sw = w_supp[si] | w_supp[sj]
        bu = []
        bv = []
        bw = []
        for idx in (si, sj):
            _add_to_span_mod_p(bu, u_mat[idx], prime)
            _add_to_span_mod_p(bv, v_mat[idx], prime)
            _add_to_span_mod_p(bw, w_mat[idx], prime)
        for step_sz in range(3, max_k + 1):
            best_j = -1
            best_sc = -1_000_000
            for j in range(rank):
                if j in cur_set:
                    continue
                in_u = 1 if _vec_in_span_mod_p(bu, u_mat[j], prime) else 0
                in_v = 1 if _vec_in_span_mod_p(bv, v_mat[j], prime) else 0
                in_w = 1 if _vec_in_span_mod_p(bw, w_mat[j], prime) else 0
                du_n = len(bu) + (0 if in_u else 1)
                dv_n = len(bv) + (0 if in_v else 1)
                dw_n = len(bw) + (0 if in_w else 1)
                all_dep = 1 if (du_n < step_sz and dv_n < step_sz and dw_n < step_sz) else 0
                sc = (240 * all_dep) + (100 * (in_u + in_v + in_w)) - (du_n * dv_n * dw_n)
                sc += sum(pair_score[j][x] for x in cur) // max(1, len(cur))
                if sc > best_sc:
                    best_sc = sc
                    best_j = j
            if best_j < 0:
                break
            cur.append(best_j)
            cur_set.add(best_j)
            su |= u_supp[best_j]
            sv |= v_supp[best_j]
            sw |= w_supp[best_j]
            _add_to_span_mod_p(bu, u_mat[best_j], prime)
            _add_to_span_mod_p(bv, v_mat[best_j], prime)
            _add_to_span_mod_p(bw, w_mat[best_j], prime)
            if step_sz in k_values:
                key_t = tuple(sorted(cur))
                if key_t not in seen:
                    seen.add(key_t)
                    span_max = max(len(bu), len(bv), len(bw))
                    span_slack = (step_sz - span_max) * 400
                    span_vol = len(bu) * len(bv) * len(bw)
                    prio = span_slack - (span_vol * 2) - (su.bit_count() + sv.bit_count() + sw.bit_count())
                    scored.append((prio, key_t))

    scored.sort(key=lambda item: (-item[0], len(item[1]), item[1]))
    return [t for _, t in scored[:max_candidates]]


def try_reduce_subset_sat(
    n: int,
    m: int,
    p: int,
    u_mat: Sequence[Sequence[int]],
    v_mat: Sequence[Sequence[int]],
    w_mat: Sequence[Sequence[int]],
    subset: Sequence[int],
    mode: int,
    *,
    cadical_exe: Path = DEFAULT_CADICAL_EXE,
    conflict_limit: int = 25000,
    timeout_sec: int = 4,
    max_core_vol: int = 180,
    max_lifted_abs_z: int = 3,
    seed: int = 1,
) -> Dict[str, Any]:
    """Test whether `subset` of `k` triples admits a rank `k - 1` replacement via CaDiCaL 2.1.2."""
    k = len(subset)
    dim_a, dim_b, dim_c = n * m, m * p, n * p
    mod_p = 3 if mode == MODE_F3 else 0
    u_sub = [u_mat[i] for i in subset]
    v_sub = [v_mat[i] for i in subset]
    w_sub = [w_mat[i] for i in subset]

    sub_t = _eval_subtensor(u_sub, v_sub, w_sub, dim_a, dim_b, dim_c, mod_p)
    comp = compress_subtensor(sub_t, dim_a, dim_b, dim_c, mode=mode, allow_unimodular_z=True)
    da, db, dc = int(comp["da"]), int(comp["db"]), int(comp["dc"])
    vol = da * db * dc

    # Instant algebraic pruning: if any unfolding rank >= k, rank <= k-1 is IMPOSSIBLE!
    if int(comp["unfold_lb"]) >= k:
        return {
            "reduced": False,
            "status": "PRUNED_UNFOLDING_RANK",
            "k": k,
            "da": da,
            "db": db,
            "dc": dc,
            "unfold_lb": int(comp["unfold_lb"]),
        }

    # Trivial zero sub-tensor -> drops ALL k triples immediately!
    if vol == 0:
        keep_set = set(subset)
        new_u = [list(u_mat[i]) for i in range(len(u_mat)) if i not in keep_set]
        new_v = [list(v_mat[i]) for i in range(len(v_mat)) if i not in keep_set]
        new_w = [list(w_mat[i]) for i in range(len(w_mat)) if i not in keep_set]
        errs = verify_int_mm_tensor(n, m, p, new_u, new_v, new_w, mod_p=mod_p)
        if errs == 0:
            return {
                "reduced": True,
                "status": "TRIVIAL_ZERO_SUBTENSOR",
                "k": k,
                "new_sub_rank": 0,
                "new_total_rank": len(new_u),
                "da": 0,
                "db": 0,
                "dc": 0,
                "u_mat": new_u,
                "v_mat": new_v,
                "w_mat": new_w,
            }

    if vol > max_core_vol:
        return {
            "reduced": False,
            "status": "SKIPPED_LARGE_CORE",
            "k": k,
            "da": da,
            "db": db,
            "dc": dc,
            "core_vol": vol,
        }

    target_r = k - 1
    cnf, meta = encode_subtensor_rank_cnf(
        comp["core"], da, db, dc, target_r, mode=mode, symmetry_break=True
    )
    res = solve_cnf_cadical(
        cnf,
        meta,
        cadical_exe=cadical_exe,
        conflict_limit=conflict_limit,
        timeout_sec=timeout_sec,
        seed=seed,
    )
    if res["status"] != "SAT":
        return {
            "reduced": False,
            "status": res["status"],
            "k": k,
            "da": da,
            "db": db,
            "dc": dc,
            "n_vars": res["n_vars"],
            "n_clauses": res["n_clauses"],
            "wall_ns": res["wall_ns"],
        }

    # Decode, lift back, splice, and exhaustively verify!
    rep_u, rep_v, rep_w = lift_core_solution(comp, res["u_core"], res["v_core"], res["w_core"], mode=mode)
    if mode == MODE_Z and max_abs_coeff_mats(rep_u, rep_v, rep_w) > max_lifted_abs_z:
        return {
            "reduced": False,
            "status": "SAT_COEFF_EXCEEDS_CAP",
            "k": k,
            "da": da,
            "db": db,
            "dc": dc,
            "max_abs": max_abs_coeff_mats(rep_u, rep_v, rep_w),
            "wall_ns": res["wall_ns"],
        }

    drop_set = set(subset)
    new_u = [list(u_mat[i]) for i in range(len(u_mat)) if i not in drop_set] + rep_u
    new_v = [list(v_mat[i]) for i in range(len(v_mat)) if i not in drop_set] + rep_v
    new_w = [list(w_mat[i]) for i in range(len(w_mat)) if i not in drop_set] + rep_w
    new_u, new_v, new_w = canonicalize_int_triples(new_u, new_v, new_w, mode=mode)

    errs = verify_int_mm_tensor(n, m, p, new_u, new_v, new_w, mod_p=mod_p)
    if errs != 0 or len(new_u) >= len(u_mat):
        return {
            "reduced": False,
            "status": f"VERIFY_FAILED_errs_{errs}",
            "k": k,
            "da": da,
            "db": db,
            "dc": dc,
            "wall_ns": res["wall_ns"],
        }

    return {
        "reduced": True,
        "status": "SAT_REDUCED",
        "k": k,
        "new_sub_rank": len(rep_u),
        "old_total_rank": len(u_mat),
        "new_total_rank": len(new_u),
        "da": da,
        "db": db,
        "dc": dc,
        "n_vars": res["n_vars"],
        "n_clauses": res["n_clauses"],
        "wall_ns": res["wall_ns"],
        "max_abs_coeff": max_abs_coeff_mats(new_u, new_v, new_w),
        "u_mat": new_u,
        "v_mat": new_v,
        "w_mat": new_w,
    }


def sat_local_reduce_scheme(
    n: int,
    m: int,
    p: int,
    u_mat: Sequence[Sequence[int]],
    v_mat: Sequence[Sequence[int]],
    w_mat: Sequence[Sequence[int]],
    mode: int,
    *,
    cadical_exe: Path = DEFAULT_CADICAL_EXE,
    k_values: Sequence[int] = (4, 5, 6, 7),
    max_candidates: int = 240,
    conflict_limit: int = 25000,
    max_wall_ms: int = 10000,
    max_core_vol: int = 180,
    max_lifted_abs_z: int = 7,
    max_rounds: int = 4,
) -> Dict[str, Any]:
    """Iteratively attempt pure-integer CaDiCaL local `k -> k-1` reduction within a wall-time budget."""
    t_start = time.perf_counter_ns()
    budget_ns = max(1, int(max_wall_ms)) * 1_000_000
    cur_u = [list(row) for row in u_mat]
    cur_v = [list(row) for row in v_mat]
    cur_w = [list(row) for row in w_mat]
    init_rank = len(cur_u)
    mod_p = 3 if mode == MODE_F3 else 0

    if not cadical_exe.is_file():
        return {
            "improved": False,
            "error": f"cadical_not_found: {cadical_exe}",
            "init_rank": init_rank,
            "final_rank": init_rank,
            "u_mat": cur_u,
            "v_mat": cur_v,
            "w_mat": cur_w,
        }

    total_candidates = 0
    pruned_unfolding = 0
    skipped_large_core = 0
    sat_queries = 0
    unsat_count = 0
    unknown_count = 0
    drops: List[Dict[str, Any]] = []

    for rnd in range(max_rounds):
        if (time.perf_counter_ns() - t_start) >= budget_ns:
            break
        subsets = generate_overlap_subsets(
            cur_u, cur_v, cur_w, mode=mode, k_values=k_values, max_candidates=max_candidates
        )
        # Pre-filter by unfolding rank and sort smallest core volume first!
        promising: List[Tuple[int, int, Tuple[int, ...]]] = []
        dim_a, dim_b, dim_c = n * m, m * p, n * p
        for sub in subsets:
            total_candidates += 1
            k = len(sub)
            u_sub = [cur_u[i] for i in sub]
            v_sub = [cur_v[i] for i in sub]
            w_sub = [cur_w[i] for i in sub]
            sub_t = _eval_subtensor(u_sub, v_sub, w_sub, dim_a, dim_b, dim_c, mod_p)
            comp = compress_subtensor(sub_t, dim_a, dim_b, dim_c, mode=mode, allow_unimodular_z=True)
            if int(comp["unfold_lb"]) >= k:
                pruned_unfolding += 1
                continue
            vol = int(comp["da"]) * int(comp["db"]) * int(comp["dc"])
            if vol > max_core_vol:
                skipped_large_core += 1
                continue
            promising.append((vol, k, sub))

        promising.sort(key=lambda item: (item[0], item[1], item[2]))
        round_dropped = False
        for q_idx, (_vol, _k, sub) in enumerate(promising):
            rem_ns = budget_ns - (time.perf_counter_ns() - t_start)
            if rem_ns <= 0:
                break
            rem_sec = max(1, (rem_ns + 999_999_999) // 1_000_000_000)
            sat_queries += 1
            res = try_reduce_subset_sat(
                n,
                m,
                p,
                cur_u,
                cur_v,
                cur_w,
                sub,
                mode=mode,
                cadical_exe=cadical_exe,
                conflict_limit=conflict_limit,
                timeout_sec=min(4, rem_sec),
                max_core_vol=max_core_vol,
                max_lifted_abs_z=max_lifted_abs_z,
                seed=(rnd * 1009 + q_idx + 1),
            )
            if res["reduced"]:
                cur_u = res["u_mat"]
                cur_v = res["v_mat"]
                cur_w = res["w_mat"]
                drops.append(
                    {
                        "round": rnd,
                        "k": res["k"],
                        "old_rank": res.get("old_total_rank", len(cur_u) + 1),
                        "new_rank": len(cur_u),
                        "da": res["da"],
                        "db": res["db"],
                        "dc": res["dc"],
                        "status": res["status"],
                        "wall_ns": int(res.get("wall_ns", 0)),
                    }
                )
                round_dropped = True
                break
            elif res["status"] == "UNSAT":
                unsat_count += 1
            else:
                unknown_count += 1
        if not round_dropped:
            break

    final_errs = verify_int_mm_tensor(n, m, p, cur_u, cur_v, cur_w, mod_p=mod_p)
    assert final_errs == 0, f"SAT local reducer invariant failed: errs={final_errs}"
    return {
        "improved": len(cur_u) < init_rank,
        "init_rank": init_rank,
        "final_rank": len(cur_u),
        "mode": "Z" if mode == MODE_Z else "F3",
        "max_abs_coeff": max_abs_coeff_mats(cur_u, cur_v, cur_w),
        "mm_errs": final_errs,
        "total_candidates": total_candidates,
        "pruned_unfolding": pruned_unfolding,
        "skipped_large_core": skipped_large_core,
        "sat_queries": sat_queries,
        "unsat_count": unsat_count,
        "unknown_count": unknown_count,
        "drops": drops,
        "wall_ns": time.perf_counter_ns() - t_start,
        "u_mat": cur_u,
        "v_mat": cur_v,
        "w_mat": cur_w,
    }


# ---------------------------------------------------------------------------
# Comprehensive CPU Self-Test Suite (Exact Z & Exact F_3 Synthetic k -> k-1)
# ---------------------------------------------------------------------------

def run_self_test(cadical_exe: Path = DEFAULT_CADICAL_EXE) -> Dict[str, Any]:
    """Verify exact Tseitin F_3 & Z encoders + synthetic redundant k -> k-1 drops for BOTH rings."""
    assert cadical_exe.is_file(), f"CaDiCaL binary missing: {cadical_exe}"

    # 1. Build <2,2,2> schoolbook (rank 8 -> Strassen rank 7 over BOTH Z and F_3)
    #    AND build synthetic redundant rank-5 sub-tensors inside <2,2,2> / <3,3,3> that MUST drop k -> k-1!
    sb_u: List[List[int]] = []
    sb_v: List[List[int]] = []
    sb_w: List[List[int]] = []
    for i in range(2):
        for j in range(2):
            for k in range(2):
                u = [0] * 4
                v = [0] * 4
                w = [0] * 4
                u[i * 2 + j] = 1
                v[j * 2 + k] = 1
                w[i * 2 + k] = 1
                sb_u.append(u)
                sb_v.append(v)
                sb_w.append(w)

    # Create a genuinely non-trivial rank-5 redundant block (replacing 4 schoolbook terms with 5 split/flipped terms!)
    # Replace indices 0,1,2,3 (all terms with i=0: e0*e0*e0 + e0*e1*e1 + e1*e2*e0 + e1*e3*e1) by a rank-5 obfuscated version:
    # Actually: take Strassen-7 <2,2,2> and split ONE triple via exact Kauers-Moosbauer plus (rank 7 -> rank 8)
    # OR split 3 triples into 5 non-collinear triples (so greedy merge cannot reduce it, ONLY SAT reduces 5 -> 4)!
    # Let's construct an exact 5-triple sub-tensor of true rank 4 (zero collinear pairs!) over Z:
    #   True rank 4: sum_{r=0..3} u_r (x) v_r (x) w_r on indices 0..3 of <2,2,2>:
    #     t0 = (a0, b0, c0), t1 = (a0, b1, c1), t2 = (a1, b2, c0), t3 = (a1, b3, c1)
    #   Apply two exact non-trivial KM-plus/flip transforms so NO two triples share 2 axes, rank = 5:
    #     Original t0 + t2 = (a0)b0 c0 + (a1)b2 c0 -> plus gives:
    #       (a0) (b0 + b2) (c0) + (a1 - a0) (b2) (c0) [still rank 2]
    #     Apply KM-plus to t0=(a0,b0,c0) and t3=(a1,b3,c1):
    #       (a0, b0+b3, c0) + (a1, b3, c1-c0) + (a1-a0, b3, c0)  [3 terms replacing 2, rank +1!]
    #     Now flip (t1=(a0,b1,c1) with new_0=(a0,b0+b3,c0)):
    #       t1' = (a0, b1 - b0 - b3, c1) + (a0, b0+b3, c0+c1)
    #   Check: 5 terms total, NO two share >= 2 axes (not trivially mergeable!), exact Z rank-5 -> true rank 4!
    syn_z_u = [
        [1, 0, 0, 0],   # a0
        [1, 0, 0, 0],   # a0
        [0, 1, 0, 0],   # a1
        [-1, 1, 0, 0],  # a1 - a0
        [0, 1, 0, 0],   # a1
    ] + sb_u[4:]
    syn_z_v = [
        [1, 0, 0, 1],    # b0 + b3
        [-1, 1, 0, -1],  # b1 - b0 - b3
        [0, 0, 0, 1],    # b3
        [0, 0, 0, 1],    # b3
        [0, 0, 1, 0],    # b2
    ] + sb_v[4:]
    syn_z_w = [
        [1, 1, 0, 0],    # c0 + c1
        [0, 1, 0, 0],    # c1
        [-1, 1, 0, 0],   # c1 - c0
        [1, 0, 0, 0],    # c0
        [1, 0, 0, 0],    # c0
    ] + sb_w[4:]
    assert len(syn_z_u) == 9
    assert verify_int_mm_tensor(2, 2, 2, syn_z_u, syn_z_v, syn_z_w, mod_p=0) == 0

    # Test 1: Exact Z synthetic 5 -> 4 sub-tensor reduction via CaDiCaL 2.1.2!
    res_z_sub = try_reduce_subset_sat(
        2, 2, 2, syn_z_u, syn_z_v, syn_z_w, (0, 1, 2, 3, 4), mode=MODE_Z,
        cadical_exe=cadical_exe, conflict_limit=25000, timeout_sec=5,
    )
    assert res_z_sub["reduced"] is True, f"Exact Z 5->4 synthetic failed: {res_z_sub}"
    assert res_z_sub["new_total_rank"] == 8
    assert verify_int_mm_tensor(2, 2, 2, res_z_sub["u_mat"], res_z_sub["v_mat"], res_z_sub["w_mat"], mod_p=0) == 0

    # Test 2: Exact Z full-driver reduction on rank-8 <2,2,2> -> wait: can SAT reduce 7->6? Must be UNSAT!
    # First test full driver on synthetic rank-9 <2,2,2> -> drops to <= 8 (or even 7 via Strassen!)
    res_z_drv = sat_local_reduce_scheme(
        2, 2, 2, syn_z_u, syn_z_v, syn_z_w, mode=MODE_Z,
        cadical_exe=cadical_exe, k_values=(4, 5, 6), max_candidates=60, conflict_limit=25000, max_wall_ms=5000,
    )
    assert res_z_drv["improved"] is True and res_z_drv["final_rank"] <= 8
    assert res_z_drv["mm_errs"] == 0

    # Test 3: Exact Z negative/soundness test — <2,2,2> irreducible 4-term sub-tensor (rank 4 -> 3 MUST be UNSAT!)
    # Take the 4 independent terms (a0,b0,c0), (a0,b1,c1), (a1,b2,c0), (a1,b3,c1): unfolding rank on B is 4!
    # Also test a rank-3 irreducible core with da=db=dc=2: <2,2,2> has rank 7, check 2x2x2 sub-tensor of rank 3 -> 2 UNSAT:
    # T = e0(e0)e0 + e0(e1)e1 + e1(e0)e1 (2x2x2, unfolding ranks all 2, true border/tensor rank = 3 -> rank 2 MUST be UNSAT!)
    core_r3 = [0] * 8
    core_r3[(0 * 2 + 0) * 2 + 0] = 1
    core_r3[(0 * 2 + 1) * 2 + 1] = 1
    core_r3[(1 * 2 + 0) * 2 + 1] = 1
    cnf_u_z, meta_u_z = encode_subtensor_rank_cnf(core_r3, 2, 2, 2, 2, mode=MODE_Z, symmetry_break=True)
    res_u_z = solve_cnf_cadical(cnf_u_z, meta_u_z, cadical_exe=cadical_exe, conflict_limit=20000, timeout_sec=5)
    assert res_u_z["status"] == "UNSAT", f"Expected UNSAT for rank-3 2x2x2 over Z at r=2, got {res_u_z}"
    cnf_u_f3, meta_u_f3 = encode_subtensor_rank_cnf(core_r3, 2, 2, 2, 2, mode=MODE_F3, symmetry_break=True)
    res_u_f3 = solve_cnf_cadical(cnf_u_f3, meta_u_f3, cadical_exe=cadical_exe, conflict_limit=20000, timeout_sec=5)
    assert res_u_f3["status"] == "UNSAT", f"Expected UNSAT for rank-3 2x2x2 over F_3 at r=2, got {res_u_f3}"

    # Test 4: Exact F_3 genuinely mod-3-only synthetic 5 -> 4 sub-tensor reduction!
    # Replace t0, t1 in sb with mod-3-only representation (-2 == +1 mod 3):
    #   (a0, b0+b1, -c0-c1) + (a0, b0-b1, -c0+c1) == (a0,b0,c0) + (a0,b1,c1) (mod 3, exact_z_errs = 2!)
    # Then apply a mod-3 KM-plus with t3 = (a1, b3, c1) -> 5 terms valid ONLY over F_3, true F_3 rank 4!
    f3_u = [
        [1, 0, 0, 0],   # a0
        [1, 0, 0, 0],   # a0
        [0, 1, 0, 0],   # a1
        [-1, 1, 0, 0],  # a1 - a0
        [0, 1, 0, 0],   # a1
    ] + sb_u[4:]
    f3_v = [
        [1, 1, 0, 1],   # (b0 + b1) + b3
        [1, -1, 0, 0],  # b0 - b1
        [0, 0, 0, 1],   # b3
        [0, 0, 0, 1],   # b3
        [0, 0, 1, 0],   # b2
    ] + sb_v[4:]
    f3_w = [
        [-1, -1, 0, 0],  # -c0 - c1
        [-1, 1, 0, 0],   # -c0 + c1
        [1, -1, 0, 0],   # c1 - (-c0 - c1) = c0 + 2*c1 = c0 - c1 (mod 3!)
        [-1, -1, 0, 0],  # -c0 - c1
        [1, 0, 0, 0],    # c0
    ] + sb_w[4:]
    assert verify_int_mm_tensor(2, 2, 2, f3_u, f3_v, f3_w, mod_p=3) == 0
    assert verify_int_mm_tensor(2, 2, 2, f3_u, f3_v, f3_w, mod_p=0) > 0  # Strictly F_3-only!

    res_f3_sub = try_reduce_subset_sat(
        2, 2, 2, f3_u, f3_v, f3_w, (0, 1, 2, 3, 4), mode=MODE_F3,
        cadical_exe=cadical_exe, conflict_limit=25000, timeout_sec=5,
    )
    assert res_f3_sub["reduced"] is True, f"Exact F_3 5->4 synthetic failed: {res_f3_sub}"
    assert res_f3_sub["new_total_rank"] == 8
    assert verify_int_mm_tensor(2, 2, 2, res_f3_sub["u_mat"], res_f3_sub["v_mat"], res_f3_sub["w_mat"], mod_p=3) == 0

    # Test 5: Exact F_3 full-driver reduction on synthetic rank-9 F_3-only <2,2,2> -> drops to <= 8!
    res_f3_drv = sat_local_reduce_scheme(
        2, 2, 2, f3_u, f3_v, f3_w, mode=MODE_F3,
        cadical_exe=cadical_exe, k_values=(4, 5, 6), max_candidates=60, conflict_limit=25000, max_wall_ms=5000,
    )
    assert res_f3_drv["improved"] is True and res_f3_drv["final_rank"] <= 8
    assert res_f3_drv["mm_errs"] == 0

    # Test 6: Exact Z with +/-2 core target entry (`2 * e0(e0)e0 + e0(e1)e1 + e1(e0)e1` -> rank 3 ternary Z!)
    # Verify exact-Z counter handles target == +2 and target == -2 accurately!
    core_pm2 = [0] * 8
    core_pm2[(0 * 2 + 0) * 2 + 0] = 2
    core_pm2[(0 * 2 + 1) * 2 + 1] = -2
    cnf_pm2, meta_pm2 = encode_subtensor_rank_cnf(core_pm2, 2, 2, 2, 4, mode=MODE_Z, symmetry_break=True)
    res_pm2 = solve_cnf_cadical(cnf_pm2, meta_pm2, cadical_exe=cadical_exe, conflict_limit=20000, timeout_sec=5)
    assert res_pm2["status"] == "SAT", f"Expected SAT for +/-2 core at rank 4 over ternary Z: {res_pm2}"
    # Verify decoded core reproduces +2 and -2 exactly over Z!
    got_pm2 = _eval_subtensor(res_pm2["u_core"], res_pm2["v_core"], res_pm2["w_core"], 2, 2, 2, mod_p=0)
    assert got_pm2 == core_pm2, f"Decoded +/-2 core mismatch: {got_pm2} != {core_pm2}"
    # And rank 3 MUST be UNSAT because two rank-1 terms on (0,0,0) and (0,1,1) each need sum=2 -> wait:
    # (1,0)x(1,1)x(1,-1) gives +1 at (0,0,0) and -1 at (0,1,1) PLUS cross terms (0,0,1)=-1, (0,1,0)=+1;
    # Check rank 1 MUST be UNSAT because |2| > 1!
    cnf_pm2_u, meta_pm2_u = encode_subtensor_rank_cnf(core_pm2, 2, 2, 2, 1, mode=MODE_Z, symmetry_break=True)
    res_pm2_u = solve_cnf_cadical(cnf_pm2_u, meta_pm2_u, cadical_exe=cadical_exe, conflict_limit=1000, timeout_sec=2)
    assert res_pm2_u["status"] == "UNSAT"

    return {
        "self_test": "PASS",
        "tests_passed": 6,
        "cadical_exe": str(cadical_exe),
        "test1_z_5_to_4_reduced": res_z_sub["new_total_rank"],
        "test2_z_driver_final_rank": res_z_drv["final_rank"],
        "test3_irreducible_r3_unsat_z_and_f3": True,
        "test4_f3_only_5_to_4_reduced": res_f3_sub["new_total_rank"],
        "test5_f3_driver_final_rank": res_f3_drv["final_rank"],
        "test6_z_pm2_target_sat_and_bound_unsat": True,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Pure-Integer CaDiCaL 2.1.2 Local Sub-Tensor Reducer (Z & F_3)")
    ap.add_argument("--self-test", action="store_true", help="Run synthetic Z & F_3 SAT reduction tests")
    ap.add_argument("--probe-formula", type=Path, action="append", default=[], help="Formula .txt file(s) to probe")
    ap.add_argument("--cadical", type=Path, default=DEFAULT_CADICAL_EXE)
    ap.add_argument("--max-wall-ms", type=int, default=10000)
    ap.add_argument("--conflict-limit", type=int, default=25000)
    ap.add_argument("--max-candidates", type=int, default=300)
    ap.add_argument("--max-core-vol", type=int, default=180)
    args = ap.parse_args(argv)

    if args.self_test:
        res = run_self_test(cadical_exe=args.cadical)
        print(json.dumps(res, indent=2))
        return 0 if res.get("self_test") == "PASS" else 1

    if args.probe_formula:
        out_list: List[Dict[str, Any]] = []
        for fpath in args.probe_formula:
            parsed = parse_bilinear_formula_txt(fpath)
            res = sat_local_reduce_scheme(
                parsed["n"],
                parsed["m"],
                parsed["p"],
                parsed["u_mat"],
                parsed["v_mat"],
                parsed["w_mat"],
                mode=parsed["mode"],
                cadical_exe=args.cadical,
                k_values=(4, 5, 6, 7),
                max_candidates=args.max_candidates,
                conflict_limit=args.conflict_limit,
                max_wall_ms=args.max_wall_ms,
                max_core_vol=args.max_core_vol,
                max_lifted_abs_z=7,
            )
            summary = {k: v for k, v in res.items() if k not in ("u_mat", "v_mat", "w_mat")}
            summary["formula"] = str(fpath)
            summary["shape"] = f"<{parsed['n']},{parsed['m']},{parsed['p']}>"
            out_list.append(summary)
        print(json.dumps(out_list, indent=2))
        return 0

    print("Usage: python -B sat_local_reduce_z.py --self-test | --probe-formula <file.txt>")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
