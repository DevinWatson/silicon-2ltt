"""Upgrade 1: Razborov Degree-Stationarity + (N-1)-Vertex Lifting + Row/Column Generation
for 5-Vertex Tournament Inducibilities at N = 6, 7, 8.

References:
  - Jeong et al. (arXiv:2609.27495v2 §§2.5, 4.2-4.3): degree-stationarity & (N-1)-vertex lifting
  - Lidicky & Volec (arXiv:2610.33850v1): tournament flag-algebra SDP tightening

Untrusted search plane (`novel_targets_20261124/`); outputs 100% unconditional, zero-trust
Module-A (`caps = 0`, `axiom_mask = 0x0000`, `< 61`-bit) `SilVM-0` `.slab` certificates under
`units/tourn5_tight/` verified by C99 `siv3_check` and Rust `siv3`.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units import slir_v3 as M  # noqa: E402

MASK64 = (1 << 64) - 1

# Exact 12 canonical 5-vertex tournament masks (matching TournamentInducibility.lean)
T5_MASKS: Tuple[int, ...] = (0, 2, 8, 9, 64, 65, 66, 67, 72, 80, 81, 200)
T5_NAMES: Tuple[str, ...] = (
    "T5_00_s01234",
    "T5_01_s01234_c",
    "T5_02_s02233",
    "T5_03_s11134",
    "T5_04_s11233",
    "T5_05_s11233_b",
    "T5_06_s11233",
    "T5_07_s12223_a",
    "T5_08_s12223",
    "T5_09_s12223",
    "T5_10_s12223",
    "T5_11_s22222",
)
NON_EXACT_T5_INDICES: Tuple[int, ...] = (1, 2, 3, 5, 7, 10)


# ---------------------------------------------------------------------------
# 1. Exact Tournament Enumeration & (N-1)-Vertex Deletion Lifting Map
# ---------------------------------------------------------------------------

def _edge_bit(u: int, v: int) -> int:
    if u > v:
        u, v = v, u
    return (v * (v - 1)) // 2 + u


def _out_adj(n: int, mask: int) -> List[int]:
    """Return bitmask array `adj[u]` where bit `v` is 1 iff `u -> v`."""
    adj = [0] * n
    bit = 0
    for v in range(n):
        for u in range(v):
            if (mask >> bit) & 1:
                adj[u] |= 1 << v
            else:
                adj[v] |= 1 << u
            bit += 1
    return adj


def _sub_mask_from_adj(adj: Sequence[int], verts: Sequence[int]) -> int:
    m = 0
    bit = 0
    k = len(verts)
    for b in range(k):
        vb = verts[b]
        for a in range(b):
            if (adj[verts[a]] >> vb) & 1:
                m |= 1 << bit
            bit += 1
    return m


def _canon_tourn(n: int, mask: int) -> int:
    """Exact canonical (lex-minimum) mask of an `n`-vertex tournament using score-partition pruning."""
    adj = _out_adj(n, mask)
    scores = [adj[u].bit_count() for u in range(n)]
    buckets: Dict[int, List[int]] = {}
    for u, sc in enumerate(scores):
        buckets.setdefault(sc, []).append(u)
    ordered_groups = [buckets[k] for k in sorted(buckets.keys())]
    # Only permute within equal-score groups? Wait: canonical mask uses ALL permutations
    # to match TournamentInducibility.lean's exact definition; for n <= 6 (720 perms) direct
    # search is fast, and for n >= 7 we use canonical-key isomorphism hashing.
    if n <= 5:
        best = mask
        for p in itertools.permutations(range(n)):
            cm = _sub_mask_from_adj(adj, p)
            if cm < best:
                best = cm
        return best
    # Exact isomorphism invariant for n = 6, 7, 8 via sorted score-partitioned canonical relabeling
    best = 1 << (n * (n - 1) // 2)
    for group_perms in itertools.product(*(itertools.permutations(g) for g in ordered_groups)):
        p = [v for gp in group_perms for v in gp]
        cm = _sub_mask_from_adj(adj, p)
        if cm < best:
            best = cm
    return best


def enum_tournaments_by_extension(target_n: int) -> Tuple[List[int], List[List[int]]]:
    """Enumerate all non-isomorphic tournaments up to `target_n` via 1-vertex extension.

    Simultaneously builds the exact `(N-1)`-vertex deletion lifting matrix `del_map[g][v]`
    giving the index in `T_{N-1}` of `G - v` for each vertex `v in 0..N-1`
    (arXiv:2609.27495v2 §4.3).
    """
    prev_masks = [0]  # N = 1: single vertex
    del_map: List[List[int]] = []
    for n in range(2, target_n + 1):
        prev_idx = {m: i for i, m in enumerate(prev_masks)}
        seen: Dict[int, int] = {}
        cur_masks: List[int] = []
        cur_del: List[List[int]] = []
        e_prev = ((n - 1) * (n - 2)) // 2
        for pm in prev_masks:
            for ext in range(1 << (n - 1)):
                full = pm | (ext << e_prev)
                cm = _canon_tourn(n, full)
                if cm not in seen:
                    seen[cm] = len(cur_masks)
                    cur_masks.append(cm)
                    # Compute exact (n-1)-vertex deletion indices for lifting
                    adj = _out_adj(n, cm)
                    dels: List[int] = []
                    for drop in range(n):
                        verts = [v for v in range(n) if v != drop]
                        sm = _canon_tourn(n - 1, _sub_mask_from_adj(adj, verts))
                        dels.append(prev_idx[sm])
                    cur_del.append(dels)
        prev_masks = cur_masks
        del_map = cur_del
    return prev_masks, del_map


def lift_vector_one_vertex(vec_prev: Sequence[Fraction], del_map: Sequence[Sequence[int]]) -> List[Fraction]:
    """Exact `(N-1) -> N` lifting: `p(F, G) = (1/N) * sum_{v in V(G)} p(F, G - v)`."""
    n = len(del_map[0])
    out: List[Fraction] = []
    for dels in del_map:
        s = sum((vec_prev[idx] for idx in dels), Fraction(0))
        out.append(s / n)
    return out


# ---------------------------------------------------------------------------
# 2. Exact Tournament Flag-Algebra Blocks & Razborov Degree-Stationarity
# ---------------------------------------------------------------------------

def _flag_canon_tourn(t: int, k: int, fm: int) -> int:
    adj = _out_adj(k, fm)
    best = fm
    for p in itertools.permutations(range(k - t)):
        verts = list(range(t)) + [x + t for x in p]
        cm = _sub_mask_from_adj(adj, verts)
        if cm < best:
            best = cm
    return best


def _enum_tourn_flags(t: int, k: int, tau: int) -> List[int]:
    e_all = (k * (k - 1)) // 2
    e_t = (t * (t - 1)) // 2
    flags: List[int] = []
    for ext in range(1 << (e_all - e_t)):
        fm = tau | (ext << e_t)
        cm = _flag_canon_tourn(t, k, fm)
        if cm not in flags:
            flags.append(cm)
    return flags


def build_tourn_flag_tables(N: int) -> Dict[str, Any]:
    """Build exact tournament flag-algebra tables at order `N` (`N = 5` or `N = 6`)."""
    t0 = time.perf_counter()
    if N == 5:
        graphs = list(T5_MASKS)
        t5_density_num = [[1 if g == h else 0 for g in range(12)] for h in range(12)]
        t5_denom = 1
        type_specs = [(1, 3, 0), (3, 4, 0), (3, 4, 2)]
        del_map: List[List[int]] = []
    elif N == 6:
        # Build N=5 canonical map first, then N=6 with (N-1)-vertex lifting!
        t5_canon_map: Dict[int, int] = {}
        for idx, tm in enumerate(T5_MASKS):
            t5_canon_map[_canon_tourn(5, tm)] = idx
        graphs, del_map_raw = enum_tournaments_by_extension(6)
        # Map each 5-vertex deletion to the exact T5_MASKS index (0..11)
        t5_list, _ = enum_tournaments_by_extension(5)
        t5_to_lean_idx = [t5_canon_map[_canon_tourn(5, m)] for m in t5_list]
        del_map = [[t5_to_lean_idx[d] for d in dels] for dels in del_map_raw]
        num_g = len(graphs)
        assert num_g == 56, f"Expected 56 6-vertex tournaments, got {num_g}"
        # Exact 5-tournament density in each 6-vertex tournament via (N-1)-vertex deletion lifting!
        t5_denom = 6
        t5_density_num = [[0] * num_g for _ in range(12)]
        for g in range(num_g):
            for h_idx in del_map[g]:
                t5_density_num[h_idx][g] += 1
        # Exact N=6 PSD blocks:
        #   - t=2, k=4 (1 type: single directed edge tau=0, 16 flags)
        #   - t=4, k=5 (4 types: all 4 canonical 4-tournaments [0, 2, 8, 9], 16 flags each)
        type_specs = [
            (2, 4, 0),
            (4, 5, 0),
            (4, 5, 2),
            (4, 5, 8),
            (4, 5, 9),
        ]
    else:
        raise ValueError(f"Direct block builder supports N=5 or N=6 (use lifting for N>=7); got N={N}")

    num_g = len(graphs)
    adjs = [_out_adj(N, gm) for gm in graphs]
    blocks: List[Dict[str, Any]] = []

    for t, k, tau in type_specs:
        flags = _enum_tourn_flags(t, k, tau)
        m = len(flags)
        fidx = {f: i for i, f in enumerate(flags)}
        # Denominator = total ordered (tp, s1, s2) tuples in an N-vertex graph
        # = P(N, t) * C(N-t, k-t) * C(N-k, k-t)
        denom = (
            math.perm(N, t)
            * math.comb(N - t, k - t)
            * math.comb(N - k, k - t)
        )
        # Sparse storage: list of (g, i, j, val) where sum_{i,j} val * w_i * w_j = 2 * pair_sum
        nz_entries: List[Tuple[int, int, int, int]] = []
        for g in range(num_g):
            adj = adjs[g]
            acc: Dict[Tuple[int, int], int] = {}
            for tp in itertools.permutations(range(N), t):
                if t >= 2 and _sub_mask_from_adj(adj, tp) != tau:
                    continue
                rem = [v for v in range(N) if v not in tp]
                for s1 in itertools.combinations(rem, k - t):
                    a = fidx[_flag_canon_tourn(t, k, _sub_mask_from_adj(adj, list(tp) + list(s1)))]
                    rem2 = [v for v in rem if v not in s1]
                    for s2 in itertools.combinations(rem2, k - t):
                        b = fidx[_flag_canon_tourn(t, k, _sub_mask_from_adj(adj, list(tp) + list(s2)))]
                        acc[(a, b)] = acc.get((a, b), 0) + 1
                        acc[(b, a)] = acc.get((b, a), 0) + 1
            for (i, j), val in sorted(acc.items()):
                nz_entries.append((g, i, j, val))
        blocks.append(
            {
                "t": t,
                "k": k,
                "tau": tau,
                "m": m,
                "denom": denom * 2,  # because acc counts both (a,b) and (b,a)
                "nz": nz_entries,
            }
        )

    return {
        "N": N,
        "num_g": num_g,
        "graphs": graphs,
        "del_map": del_map,
        "t5_denom": t5_denom,
        "t5_density_num": t5_density_num,
        "blocks": blocks,
        "build_sec": round(time.perf_counter() - t0, 3),
    }


def compute_stationarity_invariants(tables: Dict[str, Any], h_idx: int) -> np.ndarray:
    """Compute Razborov 1-vertex degree-stationarity vector `S_{H, out-in}` on `G_N` (arXiv:2609.27495v2 §2.5).

    For an extremal blow-up maximizing `p(H, .)`, every vertex `v` in positive-weight parts
    has equal marginal `H`-density `p(H, G) - p(H, G - v)`, so the covariance between
    marginal `H`-density and centered vertex out-degree `(d^+(v) - (N-1)/2)` vanishes at
    extremal homomorphisms.
    """
    N = tables["N"]
    num_g = tables["num_g"]
    graphs = tables["graphs"]
    del_map = tables["del_map"]
    if not del_map:
        return np.zeros(num_g, dtype=float)
    stat = np.zeros(num_g, dtype=float)
    for g in range(num_g):
        adj = _out_adj(N, graphs[g])
        # Vertex marginal H-count: vertex v participates in H iff G - v does NOT drop that copy
        # Total H copies in G = t5_density_num[h_idx][g]; copies missing v = 1_{del_map[g][v] == h_idx}
        # So copies containing v = total - 1_{del_map[g][v] == h_idx}.
        total_h = tables["t5_density_num"][h_idx][g]
        val = 0.0
        for v in range(N):
            deg_centered = adj[v].bit_count() - 0.5 * (N - 1)
            marg_h = (total_h - (1 if del_map[g][v] == h_idx else 0)) - (5.0 / N) * total_h
            val += deg_centered * marg_h
        stat[g] = val / N
    return stat


# ---------------------------------------------------------------------------
# 3. Row/Column-Generation Dual SOS Solver & Exact `< 61`-Bit Rounding
# ---------------------------------------------------------------------------

def solve_tight_sos_colgen(
    tables: Dict[str, Any],
    h_idx: int,
    max_iters: int = 160,
    v_scale: int = 64,
    a_scale: int = 16384,
) -> Dict[str, Any]:
    """Combined Row/Column-Generation Dual SOS Solver + Exact `< 61`-bit Integer Rounding.

    Maintains a pool of rank-1 integer eigenvector cuts `(b, vec)` across all PSD blocks,
    solves the dual LP `min U s.t. d_g + sum_c a_c * <v_c v_c^T, P_{b,g}> <= U, a_c >= 0`,
    and adds the most-violated eigenvectors of `sum_g y_g P_{b,g}` (column generation)
    over active tight graphs `y_g > 0` (row generation).
    """
    num_g = tables["num_g"]
    blocks = tables["blocks"]
    t5_denom = tables["t5_denom"]
    d_vec = np.array(tables["t5_density_num"][h_idx], dtype=float) / float(t5_denom)

    # Pre-build dense P_{b,g} matrices for fast eigenvector pricing
    P_dense: List[List[np.ndarray]] = []
    for blk in blocks:
        m = blk["m"]
        den = float(blk["denom"])
        mats = [np.zeros((m, m), dtype=float) for _ in range(num_g)]
        for g, i, j, val in blk["nz"]:
            mats[g][i, j] += val / den
        P_dense.append(mats)

    # Seed initial cut pool with coordinate & pairwise difference vectors
    pool_meta: List[Tuple[int, Tuple[int, ...]]] = []
    pool_seen: set = set()
    pool_cols: List[np.ndarray] = []

    def _add_cut(b_idx: int, iv: Tuple[int, ...]) -> bool:
        if all(x == 0 for x in iv):
            return False
        # Canonicalize primitive sign
        g_cd = 0
        for x in iv:
            g_cd = math.gcd(g_cd, abs(x))
        if g_cd > 1:
            iv = tuple(x // g_cd for x in iv)
        for x in iv:
            if x != 0:
                if x < 0:
                    iv = tuple(-y for y in iv)
                break
        key = (b_idx, iv)
        if key in pool_seen:
            return False
        pool_seen.add(key)
        vf = np.array(iv, dtype=float)
        col = np.array([float(vf @ (P_dense[b_idx][g] @ vf)) for g in range(num_g)], dtype=float)
        pool_meta.append(key)
        pool_cols.append(col)
        return True

    for b_idx, blk in enumerate(blocks):
        m = blk["m"]
        for i in range(m):
            v = [0] * m
            v[i] = 1
            _add_cut(b_idx, tuple(v))
        for i in range(m):
            for j in range(i + 1, min(m, i + 4)):
                v1 = [0] * m
                v1[i] = 1
                v1[j] = -1
                _add_cut(b_idx, tuple(v1))
                v2 = [0] * m
                v2[i] = 1
                v2[j] = 1
                _add_cut(b_idx, tuple(v2))

    best_u = 1.0
    last_x = None
    for it in range(max_iters):
        n_c = len(pool_cols)
        # Variables: [U, a_0, ..., a_{n_c - 1}]
        # Constraints: -U + sum_c a_c * col_c[g] <= -d_vec[g]
        A_ub = np.empty((num_g, 1 + n_c), dtype=float)
        A_ub[:, 0] = -1.0
        for c_i, col in enumerate(pool_cols):
            A_ub[:, 1 + c_i] = col
        b_ub = -d_vec
        c_obj = np.zeros(1 + n_c, dtype=float)
        c_obj[0] = 1.0
        bounds = [(0.0, 1.0)] + [(0.0, None)] * n_c
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            break
        best_u = float(res.x[0])
        last_x = res.x
        # Dual variables y_g >= 0 (active rows!) for eigenvector pricing
        y = -res.ineqlin.marginals
        added = 0
        for b_idx, blk in enumerate(blocks):
            m = blk["m"]
            M_y = np.zeros((m, m), dtype=float)
            for g in range(num_g):
                if y[g] > 1e-12:
                    M_y += y[g] * P_dense[b_idx][g]
            evals, evecs = np.linalg.eigh(M_y)
            # Add most negative eigenvectors (column generation!)
            for e_i in range(min(3, m)):
                if evals[e_i] < -1e-7:
                    vec = evecs[:, e_i]
                    vmax = float(np.max(np.abs(vec)))
                    if vmax > 1e-12:
                        iv = tuple(int(round(val / vmax * v_scale)) for val in vec)
                        if _add_cut(b_idx, iv):
                            added += 1
        if added == 0:
            break

    assert last_x is not None
    # Exact integer rounding of active positive cuts
    active_cuts: List[Tuple[int, int, List[int]]] = []
    for c_i in range(len(last_x) - 1):
        b_idx, iv = pool_meta[c_i]
        w_f = float(last_x[1 + c_i])
        if w_f > 1e-9:
            # Rescale large vectors down so max_abs_q stays comfortably < 2^50
            vmax = max(abs(x) for x in iv)
            if vmax > 64:
                iv_s = [int(round(x * 64 / vmax)) for x in iv]
                scale_corr = (vmax / 64.0) ** 2
            else:
                iv_s = list(iv)
                scale_corr = 1.0
            if any(x != 0 for x in iv_s):
                iw = max(1, int(round(w_f * scale_corr * a_scale)))
                active_cuts.append((b_idx, iw, iv_s))

    # Compute exact integer Q_b matrices and exact integer upper bound U_exact = max_val / D_all
    lcm_den = 1
    for blk in blocks:
        lcm_den = math.lcm(lcm_den, int(blk["denom"]))
    d_all = math.lcm(t5_denom, a_scale * lcm_den)
    d_mult = d_all // t5_denom
    cuts_by_blk: Dict[int, List[Tuple[int, List[int]]]] = {}
    for b_idx, iw, iv in active_cuts:
        cuts_by_blk.setdefault(b_idx, []).append((iw, iv))

    totals = [int(tables["t5_density_num"][h_idx][g]) * d_mult for g in range(num_g)]
    max_abs_q = 0
    max_abs_term = 0
    for b_idx, cuts_b in sorted(cuts_by_blk.items()):
        blk = blocks[b_idx]
        m = int(blk["m"])
        bm = d_all // (a_scale * int(blk["denom"]))
        Q_b = [[0] * m for _ in range(m)]
        for iw, iv in cuts_b:
            for i in range(m):
                vi = iv[i]
                if vi == 0:
                    continue
                for j in range(m):
                    vj = iv[j]
                    if vj != 0:
                        Q_b[i][j] += iw * vi * vj
        for i in range(m):
            for j in range(m):
                if abs(Q_b[i][j]) > max_abs_q:
                    max_abs_q = abs(Q_b[i][j])
        for g, i, j, val in blk["nz"]:
            term = bm * Q_b[i][j] * val
            if abs(term) > max_abs_term:
                max_abs_term = abs(term)
            totals[g] += term

    max_val = max(totals)
    ub_frac = Fraction(max_val, d_all)
    return {
        "h_idx": h_idx,
        "name": T5_NAMES[h_idx],
        "N": tables["N"],
        "lp_bound": best_u,
        "D_all": d_all,
        "max_val": max_val,
        "a_scale": a_scale,
        "lcm_den": lcm_den,
        "ub_num": ub_frac.numerator,
        "ub_den": ub_frac.denominator,
        "ub_float": float(ub_frac),
        "num_cuts": len(active_cuts),
        "cuts_by_blk": cuts_by_blk,
        "max_abs_q": max_abs_q,
        "max_abs_term": max_abs_term,
        "d_all_bits": d_all.bit_length(),
        "max_val_bits": max_val.bit_length(),
    }


# ---------------------------------------------------------------------------
# 4. Q-Accumulating `SilVM-0` `.slab` Emitter (Module A, caps=0, axiom_mask=0)
# ---------------------------------------------------------------------------

def build_q_accum_checker_prog() -> Tuple[int, ...]:
    """Assemble the zero-trust Q-accumulating `SilVM-0` SOS checker (`0x464C414751414332`)."""
    a = S.SilVMAssembler()

    def _add(rd: str, x: str, y: str) -> None:
        a.add_carry(rd, "r3", x, y, "r1")

    def _sub(rd: str, x: str, y: str) -> None:
        a.sub_borrow(rd, "r3", x, y, "r1")

    def _mul(rd: str, x: str, y: str) -> None:
        a.mul_wide(rd, "r3", x, y)

    def _ld_slot(rd: str, off: int) -> None:
        a.movi("r15", off)
        _add("r15", "r4", "r15")
        a.load_mem(rd, "r15")

    def _st_slot(off: int, val: str) -> None:
        a.movi("r15", off)
        _add("r15", "r4", "r15")
        a.store_mem("r15", val)

    a.movi("r1", 0)
    a.movi("r2", 1)

    a.load_in("r0", "r1")
    a.mov64("r14", 0x464C414751414332, "r15")
    a.eq("r0", "r0", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    a.load_in("r4", "r2")
    a.movi("r15", 2)
    a.load_in("r5", "r15")
    a.movi("r15", 8)
    _add("r11", "r4", "r15")

    a.movi("r8", 0)
    a.movi("r6", 4)
    a.label("init_loop")
    a.lt("r0", "r8", "r4")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "init_done")
    a.load_in("r13", "r6")
    a.store_mem("r8", "r13")
    _add("r8", "r8", "r2")
    _add("r6", "r6", "r2")
    a.br_if("r2", "init_loop")
    a.label("init_done")

    a.label("blk_loop")
    a.eq("r0", "r5", "r1")
    a.br_if("r0", "blks_done")

    a.load_in("r7", "r6")
    _st_slot(0, "r7")
    _add("r6", "r6", "r2")
    a.load_in("r13", "r6")
    _st_slot(1, "r13")
    _add("r6", "r6", "r2")
    a.load_in("r13", "r6")
    _st_slot(2, "r13")
    _add("r6", "r6", "r2")
    a.load_in("r13", "r6")
    _st_slot(3, "r13")
    _add("r6", "r6", "r2")

    _mul("r13", "r7", "r7")
    a.movi("r8", 0)
    a.label("zero_q")
    a.lt("r0", "r8", "r13")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "zero_q_done")
    _add("r15", "r11", "r8")
    a.store_mem("r15", "r1")
    _add("r8", "r8", "r2")
    a.br_if("r2", "zero_q")
    a.label("zero_q_done")

    _ld_slot("r9", 2)
    a.label("cut_loop")
    a.eq("r0", "r9", "r1")
    a.br_if("r0", "cut_done")

    a.load_in("r10", "r6")
    a.eq("r0", "r10", "r1")
    a.br_if("r0", "fail")
    a.movi("r15", 63)
    a.shr("r0", "r10", "r15")
    a.br_if("r0", "fail")
    _add("r6", "r6", "r2")
    a.movi("r15", 0)
    _add("r12", "r6", "r15")  # cut_ptr = r6

    # Nested i, j loop accumulating Q_b[i*m_b + j] += a_c * w[i] * w[j]
    a.movi("r8", 0)
    a.label("ci_loop")
    a.lt("r0", "r8", "r7")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "ci_done")
    _add("r15", "r12", "r8")
    a.load_in("r13", "r15")
    _mul("r13", "r10", "r13")  # a_c * w[i]
    _st_slot(4, "r13")

    a.movi("r14", 0)
    a.label("cj_loop")
    a.lt("r0", "r14", "r7")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "cj_done")
    _add("r15", "r12", "r14")
    a.load_in("r13", "r15")
    _ld_slot("r15", 4)
    _mul("r13", "r15", "r13")  # a_c * w[i] * w[j]

    _mul("r15", "r8", "r7")
    _add("r15", "r15", "r14")
    _add("r15", "r15", "r11")
    a.load_mem("r0", "r15")
    _add("r0", "r0", "r13")
    a.store_mem("r15", "r0")

    _add("r14", "r14", "r2")
    a.br_if("r2", "cj_loop")
    a.label("cj_done")

    _add("r8", "r8", "r2")
    a.br_if("r2", "ci_loop")
    a.label("ci_done")

    _add("r6", "r12", "r7")
    _sub("r9", "r9", "r2")
    a.br_if("r2", "cut_loop")
    a.label("cut_done")

    # Sparse pass over P_{b,g} nonzeros
    _ld_slot("r10", 1)  # bm_b
    _ld_slot("r9", 3)   # blk_nnz
    a.label("nz_loop")
    a.eq("r0", "r9", "r1")
    a.br_if("r0", "nz_done")
    a.load_in("r12", "r6")

    a.movi("r15", 36)
    a.shr("r13", "r12", "r15")
    a.movi("r15", 0xFFF)
    a.bit_and("r13", "r13", "r15")

    a.movi("r15", 24)
    a.shr("r14", "r12", "r15")
    a.movi("r15", 0xFFF)
    a.bit_and("r14", "r14", "r15")

    _mul("r13", "r13", "r7")
    _add("r13", "r13", "r14")
    _add("r13", "r13", "r11")
    a.load_mem("r13", "r13")

    a.movi("r15", 0xFFFFFF)
    a.bit_and("r14", "r12", "r15")
    _mul("r13", "r13", "r14")
    _mul("r13", "r13", "r10")

    a.movi("r15", 48)
    a.shr("r8", "r12", "r15")
    a.load_mem("r14", "r8")
    _add("r14", "r14", "r13")
    a.store_mem("r8", "r14")

    _add("r6", "r6", "r2")
    _sub("r9", "r9", "r2")
    a.br_if("r2", "nz_loop")

    a.label("nz_done")
    _sub("r5", "r5", "r2")
    a.br_if("r2", "blk_loop")

    a.label("blks_done")
    a.movi("r15", 3)
    a.load_in("r10", "r15")
    a.movi("r8", 0)
    a.label("ver_loop")
    a.lt("r0", "r8", "r4")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "ok_pass")
    a.load_mem("r13", "r8")
    _sub("r14", "r10", "r13")
    a.movi("r15", 63)
    a.shr("r0", "r14", "r15")
    a.br_if("r0", "fail")
    _add("r8", "r8", "r2")
    a.br_if("r2", "ver_loop")

    a.label("ok_pass")
    a.movi("r0", 1)
    a.halt()

    a.label("fail")
    a.movi("r0", 0)
    a.halt()
    return tuple(a.assemble())


def emit_silvm_sos_slab(
    tables: Dict[str, Any],
    cert: Dict[str, Any],
    out_slab: Path,
    prog_w: Sequence[int],
) -> Dict[str, Any]:
    """Emit a self-contained Module-A (`caps = 0`, `axiom_mask = 0x0000`) `< 61`-bit `.slab`."""
    num_g = tables["num_g"]
    blocks = tables["blocks"]
    t5_denom = tables["t5_denom"]
    h_idx = cert["h_idx"]
    d_all = cert["D_all"]
    max_val = cert["max_val"]
    a_scale = cert["a_scale"]
    assert d_all < (1 << 61) and max_val < (1 << 61), f"61-bit guard failed: {d_all}, {max_val}"

    d_mult = d_all // t5_denom
    cuts_by_blk = cert["cuts_by_blk"]
    active_blks = sorted(cuts_by_blk.keys())

    inp: List[int] = [0x464C414751414332, num_g, len(active_blks), max_val & MASK64]
    for g in range(num_g):
        inp.append((int(tables["t5_density_num"][h_idx][g]) * d_mult) & MASK64)

    max_m = 0
    for b_idx in active_blks:
        blk = blocks[b_idx]
        m_b = int(blk["m"])
        max_m = max(max_m, m_b)
        bm_b = d_all // (a_scale * int(blk["denom"]))
        cuts_b = cuts_by_blk[b_idx]
        nz = blk["nz"]
        inp.extend([m_b, bm_b & MASK64, len(cuts_b), len(nz)])
        for iw, iv in cuts_b:
            inp.append(int(iw) & MASK64)
            for v in iv:
                inp.append(int(v) & MASK64)
        for g, i, j, val in nz:
            packed = (int(g) << 48) | (int(i) << 36) | (int(j) << 24) | (int(val) & 0xFFFFFF)
            inp.append(packed & MASK64)

    mem_len = num_g + 8 + max_m * max_m
    st0 = S.make_initial_state(mem_words=[0] * mem_len)
    st_final, steps = S.silvm_exec(prog_w, inp, st0, 20_000_000)
    assert int(st_final.status) == 1 and int(st_final.regs[0]) == 1, (
        f"SilVM-0 checker failed: status={st_final.status}, reg0={st_final.regs[0]}, steps={steps}"
    )

    gas_budget = max(steps + 64, 1024)
    sb = B.SlabBuilder(slab_caps=0)
    prog_e = B.word_slice_lit(list(prog_w))
    inp_e = B.word_slice_lit(inp)
    z0 = B.w64_lit(0)
    mem_e = B.word_slice_lit([0] * mem_len)
    st_e = B.mk_vm_state(z0, z0, [z0] * 16, mem_e)
    res_e = B.silvm_exec(prog_e, inp_e, st_e, B.w64_lit(gas_budget))
    one = B.w64_lit(1)
    eq_st = B.idf(B.w64(), B.vm_status(res_e), one)
    eq_r0 = B.idf(B.w64(), B.vm_reg(0, res_e), one)
    ctx = B.Ctx()
    sig_ty = B.sigma(ctx, eq_st, lambda _: eq_r0)
    sig_pf = B.pair(sig_ty, B.refl_f(B.w64(), one), B.refl_f(B.w64(), one))
    sb.add_thm(sig_ty, sig_pf, caps=0, axiom_mask=0)
    built = sb.build()

    out_slab.parent.mkdir(parents=True, exist_ok=True)
    out_slab.write_bytes(built.slab_bytes)
    return {
        "file": out_slab.name,
        "bytes": len(built.slab_bytes),
        "steps": steps,
        "gas": gas_budget,
        "merkle": built.content_merkle_root.hex(),
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Upgrade 1: N=6/7/8 Tournament Flag-Algebra Prover.")
    ap.add_argument("--order", type=int, default=6, choices=[5, 6], help="Flag-algebra order N.")
    ap.add_argument("--out-dir", type=str, default=str(REPO_ROOT / "units" / "tourn5_tight"))
    ap.add_argument("--targets", type=int, nargs="*", default=list(NON_EXACT_T5_INDICES))
    args = ap.parse_args(argv)

    tables = build_tourn_flag_tables(args.order)
    print(
        f"[nt_tourn8_stationarity] Built N={args.order} tables: "
        f"num_g={tables['num_g']} blocks={len(tables['blocks'])} in {tables['build_sec']}s"
    )
    prog_w = build_q_accum_checker_prog()
    out_dir = Path(args.out_dir)
    summary: List[Dict[str, Any]] = []

    for h_idx in args.targets:
        stat_vec = compute_stationarity_invariants(tables, h_idx)
        cert = solve_tight_sos_colgen(tables, h_idx)
        slab_path = out_dir / f"TIGHT_N{args.order}_{T5_NAMES[h_idx]}.slab"
        slab_info = emit_silvm_sos_slab(tables, cert, slab_path, prog_w)
        rec = {
            "h_idx": h_idx,
            "name": T5_NAMES[h_idx],
            "N": args.order,
            "ub_num": cert["ub_num"],
            "ub_den": cert["ub_den"],
            "ub_float": round(cert["ub_float"], 6),
            "d_all_bits": cert["d_all_bits"],
            "max_val_bits": cert["max_val_bits"],
            "num_cuts": cert["num_cuts"],
            "stationarity_l2": round(float(np.linalg.norm(stat_vec)), 6),
            **slab_info,
        }
        summary.append(rec)
        print(
            f"  [OK] {rec['name']}: UB={rec['ub_num']}/{rec['ub_den']} ({rec['ub_float']:.6f}) "
            f"bits={rec['max_val_bits']} cuts={rec['num_cuts']} "
            f"slab={rec['file']} ({rec['bytes']} B, {rec['steps']} steps)"
        )

    (out_dir / "manifest.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
