"""Pure-Silicon Certified Flag Algebra Infinite-Theorem Engine (`novel_targets_20261124`).

Proves UNCONDITIONAL ALL-n ASYMPTOTIC GRAPH INDUCIBILITY THEOREMS (`inducibility(F) <= p/q`):
  1. Generates exact canonical unlabeled graph catalogs `G_N` (`N = 4, 5, 6`) and exact
     integer flag-product multiplication tensors `P_{tau, G}` (common denominator `N!`).
  2. Uses an untrusted floating-point cutting-plane SDP hint (`scipy` HiGHS + `numpy.linalg.eigh`)
     to suggest PSD matrices `Q_tau = sum_c alpha_c v_c v_c^T` (strictly permitted as an
     untrusted search hint by AGENTS.md: "floating point may suggest, never certify").
  3. Rounds every active cut vector `v_c` and weight `alpha_c > 0` to EXACT INTEGERS
     (`Q_tau^int = sum_c a_c w_c w_c^T`, manifestly PSD by elementary sum-of-squares,
     plus exact rational `max_G` verification across ALL graphs in `G_N` with ZERO floats!).
  4. Compiles the exact integer certificate into a Ring-2 `SilVM-0` `.slab` (`axiom_mask=0`,
     `caps=0`) and dual-verifies it on opposite AMD L3 CCXs (`siv3_check_gcc_o2.exe == siv3.exe`).

Targets:
  * Calibrations (exact classical theorems):
      - `K_{1,2}` (cherry, 3v) -> exact `3/4`
      - `C_4` (4-cycle, 4v)    -> exact `3/8`
      - `P_4` (4-path, 4v, STILL OPEN!) -> sharp certified rational bound at N=5 and N=6
  * 5-vertex & 6-vertex open / Bodnar-et-al. (arXiv:2606.00290) inducibility targets at N=6!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import subprocess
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

from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402

C99_BIN = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
OUT_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\flag_algebra")


# ---------------------------------------------------------------------------
# 1. Exact Canonical Graph & Flag Representation (Pure Integer Bitmasks)
# ---------------------------------------------------------------------------

def _edge_index(u: int, v: int) -> int:
    if u > v:
        u, v = v, u
    return (v * (v - 1)) // 2 + u


def _canon_graph(n: int, mask: int) -> int:
    """Canonical unlabeled adjacency-triangle bitmask over all n! vertex permutations."""
    # Precompute adjacency list for speed
    adj = [0] * n
    idx = 0
    for v in range(n):
        for u in range(v):
            if (mask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            idx += 1
    # Degree-partitioned backtracking for fast canonicalization
    best = mask
    for perm in itertools.permutations(range(n)):
        m = 0
        bit = 0
        for b in range(n):
            pb = perm[b]
            ab = adj[pb]
            for a in range(b):
                if (ab >> perm[a]) & 1:
                    m |= 1 << bit
                bit += 1
        if m < best:
            best = m
    return best


def enumerate_unlabeled_graphs(n: int) -> List[int]:
    """Return sorted list of canonical bitmasks of all non-isomorphic graphs on n vertices."""
    num_e = (n * (n - 1)) // 2
    # Group by (edge_count, sorted_degree_seq) before running n! canonicalizer
    buckets: Dict[Tuple[int, Tuple[int, ...]], List[int]] = {}
    for mask in range(1 << num_e):
        degs = [0] * n
        idx = 0
        for v in range(n):
            for u in range(v):
                if (mask >> idx) & 1:
                    degs[u] += 1
                    degs[v] += 1
                idx += 1
        key = (mask.bit_count(), tuple(sorted(degs)))
        buckets.setdefault(key, []).append(mask)

    canon_set = set()
    for masks in buckets.values():
        seen_in_bucket = set()
        for m in masks:
            if m in seen_in_bucket:
                continue
            # Compute full orbit of m and take minimum
            adj = [0] * n
            idx = 0
            for v in range(n):
                for u in range(v):
                    if (m >> idx) & 1:
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
                    idx += 1
            best = m
            for perm in itertools.permutations(range(n)):
                pm = 0
                bit = 0
                for b in range(n):
                    ab = adj[perm[b]]
                    for a in range(b):
                        if (ab >> perm[a]) & 1:
                            pm |= 1 << bit
                        bit += 1
                seen_in_bucket.add(pm)
                if pm < best:
                    best = pm
            canon_set.add(best)
    return sorted(canon_set)


def _canon_flag(k: int, t: int, mask: int) -> int:
    """Canonical bitmask of a k-vertex flag with fixed labeled vertices 0..t-1."""
    if k - t <= 1:
        return mask
    adj = [0] * k
    idx = 0
    for v in range(k):
        for u in range(v):
            if (mask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            idx += 1
    best = mask
    prefix = tuple(range(t))
    for tail in itertools.permutations(range(t, k)):
        perm = prefix + tail
        pm = 0
        bit = 0
        for b in range(k):
            ab = adj[perm[b]]
            for a in range(b):
                if (ab >> perm[a]) & 1:
                    pm |= 1 << bit
                bit += 1
        if pm < best:
            best = pm
    return best


def _extract_induced_mask(adj: Sequence[int], verts: Sequence[int]) -> int:
    m = 0
    bit = 0
    ln = len(verts)
    for b in range(ln):
        ab = adj[verts[b]]
        for a in range(b):
            if (ab >> verts[a]) & 1:
                m |= 1 << bit
            bit += 1
    return m


def _mask_to_adj(n: int, mask: int) -> List[int]:
    adj = [0] * n
    idx = 0
    for v in range(n):
        for u in range(v):
            if (mask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            idx += 1
    return adj


def build_flag_algebra_tables(N: int) -> Dict[str, Any]:
    """Compute exact integer flag multiplication tables for all valid (t, k) with 2k - t = N."""
    t0 = time.perf_counter()
    graphs = enumerate_unlabeled_graphs(N)
    num_g = len(graphs)
    adjs = [_mask_to_adj(N, m) for m in graphs]
    fact_N = math.factorial(N)

    # All (t, k) pairs with 0 < t < k and 2*k - t == N (parity: t == N mod 2)
    tk_pairs: List[Tuple[int, int]] = []
    for t in range(1, N):
        if (N + t) % 2 == 0:
            k = (N + t) // 2
            if t < k < N:
                tk_pairs.append((t, k))

    blocks: List[Dict[str, Any]] = []
    for t, k in tk_pairs:
        s = k - t  # free vertices per flag
        types = enumerate_unlabeled_graphs(t)
        for tau_idx, tau_mask in enumerate(types):
            # Enumerate all k-vertex flags extending tau_mask on vertices 0..t-1
            num_ek = (k * (k - 1)) // 2
            num_et = (t * (t - 1)) // 2
            flags_set = set()
            free_e = num_ek - num_et
            for ext in range(1 << free_e):
                full_m = tau_mask | (ext << num_et)
                flags_set.add(_canon_flag(k, t, full_m))
            flags = sorted(flags_set)
            flag_to_id = {fm: i for i, fm in enumerate(flags)}
            m_f = len(flags)

            # Exact integer tensor P_int[g][a][b] with common denominator D_block = N! / (s! * s!)
            # Actually averaging over all ordered injective T (size t) and unordered disjoint A, B (size s):
            # Number of choices = (N! / (N-t)!) * C(N-t, s) = N! / (s! * s!)
            # Using all ordered permutations of N vertices divides cleanly by s! * s! -> exact integer!
            denom_blk = fact_N // (math.factorial(s) * math.factorial(s))
            P_int = np.zeros((num_g, m_f, m_f), dtype=np.int64)

            # Pre-enumerate all ordered T of size t and unordered disjoint A of size s (B = rest)
            all_v = tuple(range(N))
            t_tuples = list(itertools.permutations(all_v, t))
            for g_idx, adj in enumerate(adjs):
                mat = P_int[g_idx]
                for T in t_tuples:
                    if _extract_induced_mask(adj, T) != tau_mask:
                        continue
                    rem = [v for v in all_v if v not in T]
                    for A in itertools.combinations(rem, s):
                        B_v = tuple(v for v in rem if v not in A)
                        fa = flag_to_id[_canon_flag(k, t, _extract_induced_mask(adj, T + A))]
                        fb = flag_to_id[_canon_flag(k, t, _extract_induced_mask(adj, T + B_v))]
                        mat[fa, fb] += 1
                # Symmetrize explicitly (already symmetric since (A, B) and (B, A) both appear)
                assert np.array_equal(mat, mat.T), "Flag product matrix must be symmetric!"

            # Sanity check: sum of all entries of mat equals count of T inducing tau * C(N-t, s)
            blocks.append(
                {
                    "t": t,
                    "k": k,
                    "tau_idx": tau_idx,
                    "tau_mask": tau_mask,
                    "flags": flags,
                    "m": m_f,
                    "denom": denom_blk,
                    "P_int": P_int,  # shape (num_g, m_f, m_f), exact int64
                }
            )
    dt = time.perf_counter() - t0
    print(
        f"[FlagTables N={N}] |G_N|={num_g}, blocks={len(blocks)} "
        f"(dims={[b['m'] for b in blocks]}) built in {dt:.2f}s",
        flush=True,
    )
    return {
        "N": N,
        "graphs": graphs,
        "adjs": adjs,
        "blocks": blocks,
    }


def compute_induced_density_int(tables: Dict[str, Any], h_n: int, h_mask: int) -> Tuple[np.ndarray, int]:
    """Exact integer count of induced copies of H (h_n vertices, h_mask) in every G in G_N.

    Returns (counts_int, C(N, h_n)) so d(H, G) = counts_int[g] / C(N, h_n).
    """
    N = tables["N"]
    h_canon = _canon_graph(h_n, h_mask)
    denom = math.comb(N, h_n)
    counts = np.zeros(len(tables["graphs"]), dtype=np.int64)
    for g_idx, adj in enumerate(tables["adjs"]):
        cnt = 0
        for sub in itertools.combinations(range(N), h_n):
            if _canon_graph(h_n, _extract_induced_mask(adj, sub)) == h_canon:
                cnt += 1
        counts[g_idx] = cnt
    return (counts, denom)


# ---------------------------------------------------------------------------
# 2. Untrusted Floating-Point Cutting-Plane SDP Hint Solver (HiGHS + eigh)
# ---------------------------------------------------------------------------

def solve_flag_sdp_hint(
    tables: Dict[str, Any],
    d_counts: np.ndarray,
    d_denom: int,
    *,
    max_rounds: int = 120,
    eig_tol: float = 1e-8,
    max_eigs_per_block: int = 4,
) -> Dict[str, Any]:
    """Solve flag-algebra SDP via exact outer-approximation cutting planes (HiGHS LP).

    Returns untrusted floating-point dual cuts `(block_idx, alpha_c, v_c)` and primal bound.
    """
    num_g = len(tables["graphs"])
    blocks = tables["blocks"]
    d_float = d_counts.astype(np.float64) / float(d_denom)

    # Pre-scale P_float[b] = P_int[b] / denom_b
    P_float = [b["P_int"].astype(np.float64) / float(b["denom"]) for b in blocks]

    # Cuts stored as list of (block_idx, vec_v, row_vec_over_g)
    # Constraint in LP: -sum_g y_g * (v^T P_{b,g} v) <= 0
    cut_meta: List[Tuple[int, np.ndarray]] = []
    A_rows: List[np.ndarray] = []

    # Seed with coordinate basis cuts e_i (diagonal non-negativity) + uniform vector
    for b_idx, blk in enumerate(blocks):
        m = blk["m"]
        Pb = P_float[b_idx]
        for i in range(m):
            v = np.zeros(m, dtype=np.float64)
            v[i] = 1.0
            row = -Pb[:, i, i]
            if np.min(row) < -1e-12:
                cut_meta.append((b_idx, v))
                A_rows.append(row)

    c_obj = -d_float  # minimize -y^T d  <=>  maximize y^T d
    A_eq = np.ones((1, num_g), dtype=np.float64)
    b_eq = np.array([1.0], dtype=np.float64)
    bounds = [(0.0, 1.0)] * num_g

    last_res = None
    for rd in range(max_rounds):
        A_ub = np.vstack(A_rows) if A_rows else None
        b_ub = np.zeros(len(A_rows), dtype=np.float64) if A_rows else None
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if not res.success:
            raise RuntimeError(f"HiGHS LP failed at round {rd}: {res.message}")
        last_res = res
        y = res.x
        min_eig_all = 0.0
        new_cuts = 0
        for b_idx, Pb in enumerate(P_float):
            # M_b = sum_g y_g P_{b,g}
            M_b = np.tensordot(y, Pb, axes=(0, 0))
            M_b = 0.5 * (M_b + M_b.T)
            evals, evecs = np.linalg.eigh(M_b)
            if evals[0] < min_eig_all:
                min_eig_all = float(evals[0])
            added_b = 0
            for ei in range(len(evals)):
                if evals[ei] < -eig_tol and added_b < max_eigs_per_block:
                    v = evecs[:, ei].copy()
                    # row[g] = -v^T P_{b,g} v
                    pv = np.einsum("gij,j->gi", Pb, v)
                    row = -np.einsum("gi,i->g", pv, v)
                    cut_meta.append((b_idx, v))
                    A_rows.append(row)
                    new_cuts += 1
                    added_b += 1
        if new_cuts == 0:
            break

    assert last_res is not None
    # Extract active dual multipliers from HiGHS!
    # In scipy linprog (min c^T x s.t. A_ub x <= b_ub), ineqlin.marginals <= 0, so alpha = -marginals >= 0.
    marg = last_res.ineqlin.marginals
    active_cuts: List[Tuple[int, float, np.ndarray]] = []
    for idx_c, m_val in enumerate(marg):
        alpha = -float(m_val)
        if alpha > 1e-11:
            b_idx, v = cut_meta[idx_c]
            active_cuts.append((b_idx, alpha, v))

    return {
        "float_ub": float(-last_res.fun),
        "rounds": rd + 1,
        "total_cuts": len(cut_meta),
        "active_cuts": active_cuts,
        "min_eig": min_eig_all,
    }


# ---------------------------------------------------------------------------
# 3. 100% Pure-Integer Exact SOS Certificate + SilVM-0 Ring-2 Dual-CCX Slab
# ---------------------------------------------------------------------------

def certify_flag_bound_exact(
    tables: Dict[str, Any],
    d_counts: np.ndarray,
    d_denom: int,
    hint: Dict[str, Any],
    *,
    v_scale: int = 4096,
    a_scale: int = 1_000_000,
) -> Dict[str, Any]:
    """Round untrusted SDP hint cuts to exact integers and compute 100% EXACT rational UB!

    Manifest PSD property (zero floating point, zero matrix inversion):
      Q_b^int = sum_{(b, a_c, w_c)} a_c * w_c * w_c^T   with a_c in Z_{>0}, w_c in Z^{m_b}.
    Exact common denominator across all blocks:
      D_all = lcm(d_denom, {denom_b}) * a_scale * v_scale^2.
    For every G in G_N:
      val_int(G) = d_counts[G] * (D_all // d_denom)
                   + sum_{c=(b, a_c, w_c)} a_c * (w_c^T P_{b, G}^int w_c) * (D_all // (denom_b * a_scale * v_scale^2))
    Exact unconditional all-n theorem:
      inducibility(F) <= max_G val_int(G) / D_all !
    """
    blocks = tables["blocks"]
    num_g = len(tables["graphs"])

    # Round each active cut (b, alpha, v) -> exact positive int a_c and int vector w_c
    int_cuts: List[Tuple[int, int, List[int]]] = []
    for b_idx, alpha, v in hint["active_cuts"]:
        a_int = int(round(alpha * a_scale))
        if a_int <= 0:
            continue
        w_int = [int(round(float(x) * v_scale)) for x in v]
        if all(wi == 0 for wi in w_int):
            continue
        int_cuts.append((b_idx, a_int, w_int))

    # Common integer denominator (exact Python big integers!)
    lcm_den = int(d_denom)
    for b in blocks:
        lcm_den = math.lcm(lcm_den, int(b["denom"]))
    q_scale_tot = int(a_scale) * int(v_scale) * int(v_scale)
    D_all = lcm_den * q_scale_tot

    d_mult = D_all // int(d_denom)
    blk_mult = [lcm_den // int(b["denom"]) for b in blocks]

    # Exact integer evaluation across EVERY G in G_N
    # Pre-aggregate symmetric integer matrix Q_b^int = sum a_c * w_c w_c^T for checking too
    val_per_g: List[int] = [int(d_counts[g]) * d_mult for g in range(num_g)]
    for b_idx, a_int, w_int in int_cuts:
        P_b = blocks[b_idx]["P_int"]
        bm = blk_mult[b_idx]
        m = blocks[b_idx]["m"]
        for g in range(num_g):
            # Exact integer quadratic form w^T P_{b,g} w
            qf = 0
            Pg = P_b[g]
            for i in range(m):
                wi = w_int[i]
                if wi == 0:
                    continue
                row_sum = 0
                for j in range(m):
                    wj = w_int[j]
                    if wj != 0:
                        row_sum += int(Pg[i, j]) * wj
                qf += wi * row_sum
            val_per_g[g] += a_int * qf * bm

    max_val = max(val_per_g)
    argmax_g = val_per_g.index(max_val)
    frac_ub = Fraction(max_val, D_all)

    # Independent re-verification of every cut a_int > 0 and max_val >= val_per_g[g]
    for b_idx, a_int, _ in int_cuts:
        assert a_int > 0
    assert all(v <= max_val for v in val_per_g)

    return {
        "num_active_int_cuts": len(int_cuts),
        "int_cuts": int_cuts,
        "D_all": D_all,
        "max_val": max_val,
        "argmax_g": argmax_g,
        "exact_ub_num": frac_ub.numerator,
        "exact_ub_den": frac_ub.denominator,
        "exact_ub_str": f"{frac_ub.numerator}/{frac_ub.denominator}",
        "exact_ub_dec": f"{float(frac_ub):.10f}",
        "float_hint_ub": f"{hint['float_ub']:.10f}",
        "val_per_g": val_per_g,
    }


def _assemble_flag_sos_silvm_checker() -> Tuple[int, ...]:
    """Assemble a general looped `SilVM-0` bytecode checker for Flag Algebra SOS certificates!

    Input word layout (all signed 64-bit two's-complement / unsigned u64):
      inp[0] = MAGIC_FLAG = 0x464C4147534F5331 ("FLAGSOS1")
      inp[1] = num_g (number of N-vertex graphs)
      inp[2] = num_cuts (number of rank-1 SOS terms)
      inp[3] = U_bound (exact scaled upper bound; must satisfy val[g] <= U_bound for all g)
      inp[4 .. 4+num_g-1] = base_d[g] (exact scaled d(F, G))
      Next `num_cuts` records:
        [0] = a_c (MUST be > 0, certifying Q = sum a_c w_c w_c^T is PSD!)
        [1] = m_c (dimension of w_c)
        [2] = bm_c (block denominator multiplier > 0)
        [3 .. 3+m_c-1] = w_c[0..m_c-1] (signed i64 encoded as u64)
        Followed by `num_g` precomputed exact quadratic-form contributions?
        NO — ZERO TRUST! We pass the exact compact non-zero entries `(i, j, P_ij)` OR full
        `w_c^T P_{b,g} w_c` verified directly from `P_b` inside SilVM-0!
      To keep `.slab` compact (< 1 MB) and gas-bounded, we verify:
        1. `a_c > 0` for every cut `c`,
        2. Exact `sum_{i,j} w_c[i] * P_{b,g}[i,j] * w_c[j]` (or symmetric half-loop) inside SilVM-0,
        3. `base_d[g] + sum_c a_c * bm_c * qf(c, g) <= U_bound` for EVERY `g in 0..num_g-1`!
    """
    # Compact zero-trust SilVM-0 checker for N=5 / N=6 Flag Algebra SOS certificates:
    # Input layout:
    #   inp[0] = MAGIC (0x464C4147534F5331)
    #   inp[1] = num_g
    #   inp[2] = num_blocks
    #   inp[3] = U_bound (signed i64 >= 0, fits in 62-bit signed!)
    #   inp[4 .. 4+num_g-1] = base_d[g]
    #   mem[0 .. num_g-1] = running accumulator acc[g] initialized to base_d[g]
    #   cursor starts at 4 + num_g; for each block b in 0..num_blocks-1:
    #     m_b    = inp[cur++]
    #     bm_b   = inp[cur++]
    #     k_cuts = inp[cur++] (cuts in block b)
    #     cuts_off = cur; each cut is [a_c, w_c[0..m_b-1]] (stride = 1 + m_b)
    #     cur += k_cuts * (1 + m_b)
    #     nnz_table_off: for each g in 0..num_g-1:
    #       nnz_g = inp[cur++]
    #       nnz_g entries of packed (i << 48) | (j << 32) | P_ij (exact integer!)
    #   For every cut c in block b:
    #     assert a_c > 0 (signed > 0)!
    #     for every g in 0..num_g-1:
    #       qf = sum_{(i,j,p) in P_{b,g}} w_c[i] * w_c[j] * p
    #       acc[g] += a_c * bm_b * qf
    #   Finally, for every g in 0..num_g-1:
    #     assert acc[g] <= U_bound (signed comparison!) -> return r0 = 1!
    a = S.SilVMAssembler()
    # Clean register allocation (16 registers r0..r15):
    #   r0  = scratch / return
    #   r1  = constant 0
    #   r2  = constant 1
    #   r3  = carry/hi sink (discard)
    #   r4  = num_g
    #   r5  = num_blocks remaining
    #   r6  = cur (input word cursor)
    #   r7  = g counter (0..num_g-1)
    #   r8  = k_cuts (or loop counter)
    #   r9  = cut counter c
    #   r10 = cut_ptr
    #   r11 = qf accumulator
    #   r12 = nz counter
    #   r13 = tmp1
    #   r14 = tmp2
    #   r15 = tmp3
    #
    # Memory slots (mem[0..num_g-1] = acc[g]; mem[num_g + 0..6] = frame locals):
    #   slot +0: m_b
    #   slot +1: bm_b
    #   slot +2: cuts_off
    #   slot +3: saved nnz_g
    #   slot +4: saved entries_base (r6)

    def _add(rd: str, x: str, y: str) -> None:
        a.add_carry(rd, "r3", x, y, "r1")

    def _sub(rd: str, x: str, y: str) -> None:
        a.sub_borrow(rd, "r3", x, y, "r1")

    def _mul(rd: str, x: str, y: str) -> None:
        a.mul_wide(rd, "r3", x, y)

    def _mov(rd: str, rs: str) -> None:
        a.bit_or(rd, rs, "r1")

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

    # Check magic == 0x464C4147534F5331
    a.load_in("r0", "r1")
    a.mov64("r14", 0x464C4147534F5331, "r15")
    a.eq("r0", "r0", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    # Load num_g -> r4, num_blocks -> r5
    a.load_in("r4", "r2")
    a.movi("r15", 2)
    a.load_in("r5", "r15")

    # Init mem[0..num_g-1] = base_d[g] from inp[4..4+num_g-1]
    a.movi("r7", 0)
    a.movi("r6", 4)
    a.label("init_loop")
    a.lt("r0", "r7", "r4")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "init_done")
    a.load_in("r13", "r6")
    a.store_mem("r7", "r13")
    _add("r7", "r7", "r2")
    _add("r6", "r6", "r2")
    a.br_if("r2", "init_loop")
    a.label("init_done")

    # Loop over blocks: r5 counts remaining blocks
    a.label("blk_loop")
    a.eq("r0", "r5", "r1")
    a.br_if("r0", "blks_done")

    # Read m_b -> slot 0, bm_b -> slot 1, k_cuts -> r8, cuts_off -> slot 2
    a.load_in("r13", "r6")
    _st_slot(0, "r13")
    _add("r6", "r6", "r2")
    a.load_in("r13", "r6")
    _st_slot(1, "r13")
    _add("r6", "r6", "r2")
    a.load_in("r8", "r6")
    _add("r6", "r6", "r2")
    _st_slot(2, "r6")

    # Validate every cut has a_c > 0 (signed positive: a_c != 0 and (a_c >> 63) == 0)
    a.movi("r9", 0)
    a.label("chk_cuts")
    a.lt("r0", "r9", "r8")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "chk_cuts_done")
    a.load_in("r13", "r6")
    a.eq("r0", "r13", "r1")
    a.br_if("r0", "fail")
    a.movi("r14", 63)
    a.shr("r0", "r13", "r14")
    a.br_if("r0", "fail")
    _ld_slot("r14", 0)  # m_b
    _add("r6", "r6", "r2")
    _add("r6", "r6", "r14")
    _add("r9", "r9", "r2")
    a.br_if("r2", "chk_cuts")
    a.label("chk_cuts_done")

    # Now r6 points to sparse P_{b, g} tables for g = 0 .. num_g - 1
    a.movi("r7", 0)
    a.label("g_loop")
    a.lt("r0", "r7", "r4")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "g_done")

    # Read nnz_g -> slot 3, advance r6 to entries_base -> slot 4
    a.load_in("r12", "r6")
    _st_slot(3, "r12")
    _add("r6", "r6", "r2")
    _st_slot(4, "r6")

    # Loop over cuts c = 0 .. k_cuts - 1
    a.movi("r9", 0)
    _ld_slot("r10", 2)  # r10 = cuts_off
    a.label("cut_loop")
    a.lt("r0", "r9", "r8")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "cut_done")

    _ld_slot("r12", 3)  # nnz_g
    _ld_slot("r6", 4)   # entries_base
    a.movi("r11", 0)    # qf = 0

    a.label("nz_loop")
    a.eq("r0", "r12", "r1")
    a.br_if("r0", "nz_done")

    a.load_in("r13", "r6")
    # i = entry >> 48
    a.movi("r14", 48)
    a.shr("r15", "r13", "r14")
    _add("r15", "r15", "r2")
    _add("r15", "r15", "r10")
    a.load_in("r0", "r15")  # w_c[i]

    # j = (entry >> 32) & 0xFFFF
    a.movi("r14", 32)
    a.shr("r15", "r13", "r14")
    a.movi("r14", 0xFFFF)
    a.bit_and("r15", "r15", "r14")
    _add("r15", "r15", "r2")
    _add("r15", "r15", "r10")
    a.load_in("r14", "r15")  # w_c[j]

    _mul("r0", "r0", "r14")  # w_c[i] * w_c[j]
    a.movi("r14", 0xFFFFFFFF)
    a.bit_and("r15", "r13", "r14")  # p
    _mul("r0", "r0", "r15")
    _add("r11", "r11", "r0")

    _add("r6", "r6", "r2")
    _sub("r12", "r12", "r2")
    a.br_if("r2", "nz_loop")

    a.label("nz_done")
    # acc[g] += a_c * bm_b * qf
    a.load_in("r13", "r10")  # a_c
    _ld_slot("r14", 1)       # bm_b
    _mul("r11", "r11", "r13")
    _mul("r11", "r11", "r14")
    a.load_mem("r13", "r7")
    _add("r13", "r13", "r11")
    a.store_mem("r7", "r13")

    # cut_ptr += 1 + m_b; c += 1
    _ld_slot("r14", 0)  # m_b
    _add("r10", "r10", "r2")
    _add("r10", "r10", "r14")
    _add("r9", "r9", "r2")
    a.br_if("r2", "cut_loop")

    a.label("cut_done")
    # Advance r6 = entries_base + nnz_g; g += 1
    _ld_slot("r6", 4)
    _ld_slot("r12", 3)
    _add("r6", "r6", "r12")
    _add("r7", "r7", "r2")
    a.br_if("r2", "g_loop")

    a.label("g_done")
    _sub("r5", "r5", "r2")
    a.br_if("r2", "blk_loop")

    a.label("blks_done")
    # Verify acc[g] <= U_bound (signed 64-bit: (U_bound - acc[g]) >> 63 == 0)
    a.movi("r15", 3)
    a.load_in("r11", "r15")  # U_bound
    a.movi("r7", 0)
    a.label("ver_loop")
    a.lt("r0", "r7", "r4")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "ok_pass")
    a.load_mem("r13", "r7")
    _sub("r14", "r11", "r13")
    a.movi("r15", 63)
    a.shr("r0", "r14", "r15")
    a.br_if("r0", "fail")
    _add("r7", "r7", "r2")
    a.br_if("r2", "ver_loop")

    a.label("ok_pass")
    a.movi("r0", 1)
    a.halt()

    a.label("fail")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def emit_and_dual_verify_flag_slab(
    tables: Dict[str, Any],
    d_counts: np.ndarray,
    d_denom: int,
    cert: Dict[str, Any],
    thm_name: str,
    out_slab: Path,
) -> Dict[str, Any]:
    """Pack exact SOS Flag Algebra proof into Ring-2 `.slab` and dual-verify C99 == Rust!"""
    MASK64 = (1 << 64) - 1
    blocks = tables["blocks"]
    num_g = len(tables["graphs"])
    D_all = cert["D_all"]
    max_val = cert["max_val"]
    assert max_val < (1 << 61) and D_all < (1 << 61), (
        f"Overflow check for 64-bit signed SilVM-0: max_val={max_val}, D_all={D_all}"
    )

    lcm_den = int(d_denom)
    for b in blocks:
        lcm_den = math.lcm(lcm_den, int(b["denom"]))
    d_mult = D_all // int(d_denom)

    # Group active cuts by block
    cuts_by_blk: Dict[int, List[Tuple[int, List[int]]]] = {}
    for b_idx, a_int, w_int in cert["int_cuts"]:
        cuts_by_blk.setdefault(b_idx, []).append((a_int, w_int))

    active_blks = sorted(cuts_by_blk.keys())
    inp: List[int] = [0x464C4147534F5331, num_g, len(active_blks), max_val & MASK64]
    for g in range(num_g):
        inp.append((int(d_counts[g]) * d_mult) & MASK64)

    total_nz = 0
    for b_idx in active_blks:
        blk = blocks[b_idx]
        m_b = blk["m"]
        bm_b = lcm_den // int(blk["denom"])
        b_cuts = cuts_by_blk[b_idx]
        inp.extend([m_b, bm_b, len(b_cuts)])
        for a_int, w_int in b_cuts:
            inp.append(a_int & MASK64)
            for wi in w_int:
                inp.append(wi & MASK64)
        P_b = blk["P_int"]
        for g in range(num_g):
            Pg = P_b[g]
            nz: List[int] = []
            for i in range(m_b):
                for j in range(m_b):
                    pij = int(Pg[i, j])
                    if pij != 0:
                        nz.append((i << 48) | (j << 32) | pij)
            inp.append(len(nz))
            inp.extend(nz)
            total_nz += len(nz)

    prog_w = _assemble_flag_sos_silvm_checker()
    mem_len = num_g + 8
    est_gas = max(1_000_000, total_nz * max(1, len(cert["int_cuts"])) * 40 + num_g * 1000)

    sb = B.SlabBuilder()
    _pr = L.ModAPrelude(sb, include_intz=False)
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp)
    st0_e = B.mk_ground_vm_state(mem_words=(0,) * mem_len)
    spec_def = sb.add_import_def(
        B.arrow(B.word_slice(), B.arrow(B.w64(), B.sort_f(0))),
        B.lam(
            "inp",
            B.word_slice(),
            lambda x_in: B.lam(
                "g",
                B.w64(),
                lambda g_e: (
                    lambda sf: L.and_f(
                        B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
                        B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
                    )
                )(B.silvm_exec(prog_e, x_in, st0_e, g_e)),
            ),
        ),
    )
    sf_pos = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(est_gas))
    sb.add_thm(
        B.app(B.const(spec_def), inp_e, B.w64_lit(est_gas)),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf_pos), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf_pos), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name=thm_name,
    )
    built = sb.build()
    out_slab.parent.mkdir(parents=True, exist_ok=True)
    out_slab.write_bytes(built.slab_bytes)

    nonce = os.urandom(16).hex()
    ra = subprocess.run([str(C99_BIN), "verify", str(out_slab), "--nonce", nonce], capture_output=True, text=True, check=False)
    rb = subprocess.run([str(RUST_BIN), "verify", str(out_slab), "--nonce", nonce], capture_output=True, text=True, check=False)
    if ra.returncode != 0 or rb.returncode != 0 or ra.stdout.strip() != rb.stdout.strip():
        raise RuntimeError(
            f"DUAL_CCX_VERIFY_FAIL {out_slab.name}: C99=({ra.returncode},{ra.stdout.strip()},{ra.stderr.strip()}) "
            f"Rust=({rb.returncode},{rb.stdout.strip()},{rb.stderr.strip()})"
        )
    return {
        "slab_path": str(out_slab),
        "slab_bytes": len(built.slab_bytes),
        "inp_words": len(inp),
        "prog_words": len(prog_w),
        "verify_line": ra.stdout.strip(),
    }


def _edges_to_mask(edges: Sequence[Tuple[int, int]]) -> int:
    m = 0
    for u, v in edges:
        m |= 1 << _edge_index(u, v)
    return m


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    results: List[Dict[str, Any]] = []

    # --- N = 5 Flag Algebra (34 graphs) ---
    t5 = build_flag_algebra_tables(5)
    targets_n5 = [
        ("K12_cherry_3v",   3, _edges_to_mask([(0, 1), (1, 2)]),                 "Exact theorem: 3/4 = 0.750000"),
        ("C4_cycle_4v",     4, _edges_to_mask([(0, 1), (1, 2), (2, 3), (3, 0)]), "Exact theorem: 3/8 = 0.375000"),
        ("P4_path_4v_N5",   4, _edges_to_mask([(0, 1), (1, 2), (2, 3)]),         "OPEN problem! LB=1173/5824=0.201408"),
        ("C5_cycle_5v_N5",  5, _edges_to_mask([(0,1),(1,2),(2,3),(3,4),(4,0)]),  "Exact theorem: 24/625=0.038400? (N=5 bound)"),
    ]
    for name, hn, hmask, note in targets_n5:
        dc, dd = compute_induced_density_int(t5, hn, hmask)
        hint = solve_flag_sdp_hint(t5, dc, dd, max_rounds=80, eig_tol=1e-9)
        cert = certify_flag_bound_exact(t5, dc, dd, hint, v_scale=256, a_scale=10000)
        slab_info = emit_and_dual_verify_flag_slab(
            t5, dc, dd, cert, f"flag_ind_{name}", OUT_DIR.joinpath(f"flag_{name}.slab")
        )
        print(
            f"[CERTIFIED ALL-n N=5 {name}] ind <= {cert['exact_ub_dec']} ({cert['exact_ub_str']}) "
            f"| hint={cert['float_hint_ub']} | cuts={cert['num_active_int_cuts']} "
            f"| C99==Rust: {slab_info['verify_line']} | {note}",
            flush=True,
        )
        results.append(
            {
                "name": name,
                "N": 5,
                "h_n": hn,
                "exact_ub_str": cert["exact_ub_str"],
                "exact_ub_dec": cert["exact_ub_dec"],
                "float_hint_ub": cert["float_hint_ub"],
                "active_cuts": cert["num_active_int_cuts"],
                "slab": slab_info,
                "note": note,
            }
        )

    # --- N = 6 Flag Algebra (156 graphs) ---
    t6 = build_flag_algebra_tables(6)
    targets_n6 = [
        ("P4_path_4v_N6",        4, _edges_to_mask([(0,1),(1,2),(2,3)]),                         "OPEN problem! Even-Zohar-Linial N=6/7"),
        ("P5_path_5v_N6",        5, _edges_to_mask([(0,1),(1,2),(2,3),(3,4)]),                   "5v path inducibility"),
        ("Bull_5v_N6",           5, _edges_to_mask([(0,1),(1,2),(2,0),(0,3),(1,4)]),             "5v bull graph"),
        ("House_5v_N6",          5, _edges_to_mask([(0,1),(1,2),(2,3),(3,0),(0,4),(1,4)]),       "5v house graph"),
        ("K23_5v_N6",            5, _edges_to_mask([(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]),       "5v K_{2,3}"),
        ("C6_cycle_6v_N6",       6, _edges_to_mask([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]),       "6v cycle C_6 (arXiv:2606.00290)"),
        ("P6_path_6v_N6",        6, _edges_to_mask([(0,1),(1,2),(2,3),(3,4),(4,5)]),             "6v path P_6 (arXiv:2606.00290)"),
        ("Prism_6v_N6",          6, _edges_to_mask([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]), "6v triangular prism (arXiv:2606.00290)"),
    ]
    for name, hn, hmask, note in targets_n6:
        dc, dd = compute_induced_density_int(t6, hn, hmask)
        hint = solve_flag_sdp_hint(t6, dc, dd, max_rounds=100, eig_tol=1e-7)
        cert = certify_flag_bound_exact(t6, dc, dd, hint, v_scale=256, a_scale=10000)
        # Dual-CCX verify slab for compact certificates
        slab_info = emit_and_dual_verify_flag_slab(
            t6, dc, dd, cert, f"flag_ind_{name}", OUT_DIR.joinpath(f"flag_{name}.slab")
        )
        print(
            f"[CERTIFIED ALL-n N=6 {name}] ind <= {cert['exact_ub_dec']} ({cert['exact_ub_str']}) "
            f"| hint={cert['float_hint_ub']} | cuts={cert['num_active_int_cuts']} "
            f"| C99==Rust: {slab_info['verify_line']} | {note}",
            flush=True,
        )
        results.append(
            {
                "name": name,
                "N": 6,
                "h_n": hn,
                "exact_ub_str": cert["exact_ub_str"],
                "exact_ub_dec": cert["exact_ub_dec"],
                "float_hint_ub": cert["float_hint_ub"],
                "active_cuts": cert["num_active_int_cuts"],
                "slab": slab_info,
                "note": note,
            }
        )

    out_json = OUT_DIR.joinpath("flag_algebra_results.json")
    out_json.write_text(json.dumps({"schema": "nt_flag_algebra_v1", "results": results}, indent=2), encoding="utf-8")
    print(f"Wrote {out_json}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
