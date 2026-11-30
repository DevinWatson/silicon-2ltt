"""Hybrid Pure-Integer CaDiCaL 2.1.2 Partial-Graph CEGAR SAT Repair (`hunts_r5/ramsey_wr`).

Given a low-energy Ramsey graph `G` on `n` vertices avoiding (or nearly avoiding) `K_s` and
`comp(K_t)`, selects a compact active defect vertex set `D` (containing a greedy minimum hitting
set `H` of all current defects), freezes all clean edges outside the active edge set `F`, encodes
**flip variables** `f_e = x_e XOR G[e]` (`f_e = 0` keeps `G`'s clean edge, `f_e = 1` flips it)
into DIMACS CNF, and runs an exact lazy CEGAR loop with `CaDiCaL 2.1.2`:
  1. Solve with `CaDiCaL 2.1.2` (`--phase=false` on flip variables stays maximally close to `G`'s
     already-clean structure, flipping only minimal edges to eliminate defects!).
  2. Independently check exact `K_s(cand)` and `K_t(comp(cand))` on the SAT model in pure integers.
  3. If `#K_s == 0` AND `#K_t(comp) == 0`: exact `E == 0` witness found! Re-verify from scratch.
  4. Otherwise add exact blocking clauses for every found `K_s` and `K_t(comp)` and iterate.

Strictly ZERO floats, ZERO float literals, ZERO `/` true division, ZERO `time.monotonic()`.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

THIS_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = THIS_DIR.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import verify_v3  # noqa: E402
from build_const_r5_ramsey import (  # noqa: E402
    MASK64,
    R4_CHAMP_R310_E9,
    comp_adj,
    count_cliques_exact,
    has_clique_in_mask,
    sm64_mix,
    validate_graph,
)

DEFAULT_CADICAL_BIN: Path = Path(
    r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.36.0\bin\cadical.exe"
)

# Verified Round-4 calibration E=0 witness for R(4,5)>=25 (used ONLY in `--self-test`
# after synthetic perturbation to E>=3 to confirm exact E>=3 -> E=0 CEGAR SAT repair!).
_SELFTEST_R45_E0: Tuple[int, ...] = (
    0x00000000001bc590, 0x0000000000278f20, 0x00000000004f1ac0, 0x0000000000de3480,
    0x0000000000bc7901, 0x000000000078f602, 0x0000000000b1ac04, 0x0000000000e3c80d,
    0x0000000000c79013, 0x00000000008f6026, 0x00000000001e406b, 0x00000000003c80d6,
    0x00000000006b013c, 0x0000000000f20278, 0x0000000000e406b1, 0x0000000000c809e3,
    0x00000000009013c7, 0x000000000020378f, 0x0000000000404f1e, 0x0000000000809e3d,
    0x0000000000012c79, 0x00000000000278f2, 0x000000000004f1ac, 0x000000000009e3d8,
)


def _edge_key(u: int, v: int) -> Tuple[int, int]:
    return (u, v) if u < v else (v, u)


def find_cliques_capped(
    adj: Sequence[int],
    n: int,
    k: int,
    max_cliques: int,
    rot_shift: int = 0,
) -> List[Tuple[int, ...]]:
    """Find up to `max_cliques` exact `K_k` cliques using bitmask DFS with rotated order."""
    out: List[Tuple[int, ...]] = []
    if max_cliques <= 0 or k < 2 or k > n:
        return out

    if rot_shift % n == 0:
        order = list(range(n))
        radj = list(adj)
    else:
        sh = rot_shift % n
        order = [(i + sh) % n for i in range(n)]
        inv = [0] * n
        for pos, orig in enumerate(order):
            inv[orig] = pos
        radj = [0] * n
        for pos, orig in enumerate(order):
            m = adj[orig]
            nm = 0
            while m:
                lsb = m & -m
                nb = lsb.bit_length() - 1
                m ^= lsb
                nm |= 1 << inv[nb]
            radj[pos] = nm

    path: List[int] = []
    full = (1 << n) - 1

    def _rec(mask: int, rem: int) -> None:
        if len(out) >= max_cliques:
            return
        if rem == 1:
            m = mask
            while m and len(out) < max_cliques:
                lsb = m & -m
                v = lsb.bit_length() - 1
                m ^= lsb
                out.append(tuple(sorted(order[x] for x in (path + [v]))))
            return
        if rem == 2:
            m = mask
            while m and len(out) < max_cliques:
                lsb = m & -m
                v = lsb.bit_length() - 1
                m ^= lsb
                m2 = radj[v] & m
                while m2 and len(out) < max_cliques:
                    l2 = m2 & -m2
                    w = l2.bit_length() - 1
                    m2 ^= l2
                    out.append(tuple(sorted(order[x] for x in (path + [v, w]))))
            return
        if mask.bit_count() < rem:
            return
        m = mask
        while m.bit_count() >= rem and len(out) < max_cliques:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            nxt = m & radj[v]
            if nxt.bit_count() >= rem - 1:
                path.append(v)
                _rec(nxt, rem - 1)
                path.pop()

    _rec(full, k)
    return out


def compute_defect_hitting_and_set(
    adj: Sequence[int],
    n: int,
    s: int,
    t: int,
    target_d_size: int,
) -> Tuple[List[int], List[int], List[Tuple[int, ...]], List[Tuple[int, ...]]]:
    """Identify defect cliques, greedy hitting set `H`, and expanded defect vertex set `D`."""
    ks_cliques = find_cliques_capped(adj, n, s, 256, 0)
    kt_cliques = find_cliques_capped(comp_adj(adj, n), n, t, 256, 0)
    all_defects: List[Tuple[int, ...]] = list(ks_cliques) + list(kt_cliques)

    uncovered = list(range(len(all_defects)))
    hit_set: List[int] = []
    hit_seen: Set[int] = set()
    while uncovered:
        counts: Dict[int, int] = {}
        for idx in uncovered:
            for v in all_defects[idx]:
                if v not in hit_seen:
                    counts[v] = counts.get(v, 0) + 1
        if not counts:
            break
        best_v = min(counts.keys(), key=lambda v: (-counts[v], v))
        hit_set.append(best_v)
        hit_seen.add(best_v)
        uncovered = [idx for idx in uncovered if best_v not in all_defects[idx]]

    mult = [0] * n
    for clq in all_defects:
        for v in clq:
            mult[v] += 1

    d_list: List[int] = list(hit_set)
    d_seen: Set[int] = set(hit_set)
    for v in sorted(range(n), key=lambda x: (-mult[x], x)):
        if len(d_list) >= target_d_size:
            break
        if mult[v] > 0 and v not in d_seen:
            d_list.append(v)
            d_seen.add(v)

    if len(d_list) < target_d_size:
        h_adj_cnt = [0] * n
        for u in hit_set:
            m = adj[u]
            while m:
                lsb = m & -m
                nb = lsb.bit_length() - 1
                m ^= lsb
                h_adj_cnt[nb] += 1
        for v in sorted(range(n), key=lambda x: (-h_adj_cnt[x], x)):
            if len(d_list) >= target_d_size:
                break
            if v not in d_seen:
                d_list.append(v)
                d_seen.add(v)

    d_list.sort()
    return sorted(hit_set), d_list, ks_cliques, kt_cliques


def select_free_edges(
    adj: Sequence[int],
    n: int,
    s: int,
    hit_set: Sequence[int],
    d_set: Sequence[int],
    ks_cliques: Sequence[Tuple[int, ...]],
    kt_cliques: Sequence[Tuple[int, ...]],
    mode: str,
    buffer_k: int,
) -> List[Tuple[int, int]]:
    """Select active free edges `F` covering every current defect plus localized rewiring buffer."""
    free: Set[Tuple[int, int]] = set()
    d_s = set(d_set)
    h_s = set(hit_set)

    # Always include every edge inside every K_s defect and every hitting edge in K_t defects
    for clq in ks_cliques:
        for i in range(len(clq)):
            for j in range(i + 1, len(clq)):
                free.add(_edge_key(clq[i], clq[j]))
    for clq in kt_cliques:
        added_any = False
        for i in range(len(clq)):
            for j in range(i + 1, len(clq)):
                if clq[i] in h_s or clq[j] in h_s or (clq[i] in d_s and clq[j] in d_s):
                    free.add(_edge_key(clq[i], clq[j]))
                    added_any = True
        if not added_any and len(clq) >= 2:
            free.add(_edge_key(clq[0], clq[1]))

    if mode == "tight_defects":
        # Ultra-tight: ONLY defect edges + top `buffer_k` incident edges/non-edges touching H!
        ext_cands: List[Tuple[int, int, int]] = []
        for u in hit_set:
            au = adj[u]
            for v in range(n):
                if v == u:
                    continue
                ek = _edge_key(u, v)
                if ek in free:
                    continue
                has_e = (au >> v) & 1
                cn = (au & adj[v]).bit_count()
                if not has_e and cn == 0:
                    prio = 0
                elif has_e:
                    prio = 1 + cn
                else:
                    prio = 10 + cn
                ext_cands.append((prio, ek[0], ek[1]))
        ext_cands.sort()
        for _, u, v in ext_cands[: max(0, int(buffer_k))]:
            free.add((u, v))
        return sorted(free)

    if mode == "incident_H":
        # Free ALL pairs incident to hitting set H + induced pairs inside D
        for u in hit_set:
            for v in range(n):
                if v != u:
                    free.add(_edge_key(u, v))
        for i in range(len(d_set)):
            for j in range(i + 1, len(d_set)):
                free.add(_edge_key(d_set[i], d_set[j]))
        return sorted(free)

    # Default "induced_plus_buf": all pairs inside D + prioritized external buffer touching H/D
    for i in range(len(d_set)):
        for j in range(i + 1, len(d_set)):
            free.add(_edge_key(d_set[i], d_set[j]))
    ext_cands = []
    for u in d_set:
        in_h = 1 if u in h_s else 0
        au = adj[u]
        for v in range(n):
            if v in d_s:
                continue
            ek = _edge_key(u, v)
            if ek in free:
                continue
            has_e = (au >> v) & 1
            cn = (au & adj[v]).bit_count()
            if in_h and not has_e and (s == 3 and cn == 0):
                prio = 0
            elif in_h and has_e:
                prio = 1
            elif in_h:
                prio = 2 + cn
            elif not has_e and cn == 0:
                prio = 20
            else:
                prio = 30 + cn
            ext_cands.append((prio, ek[0], ek[1]))
    ext_cands.sort()
    for _, u, v in ext_cands[: max(0, int(buffer_k))]:
        free.add((u, v))
    return sorted(free)


def _lit_on(e: Tuple[int, int], var_of: Dict[Tuple[int, int], int], init_on: Dict[Tuple[int, int], int], flip_enc: bool) -> int:
    """DIMACS literal asserting edge `e` is PRESENT (`x_e == 1`)."""
    v = var_of[e]
    if flip_enc and init_on[e] == 1:
        return -v
    return v


def _lit_off(e: Tuple[int, int], var_of: Dict[Tuple[int, int], int], init_on: Dict[Tuple[int, int], int], flip_enc: bool) -> int:
    """DIMACS literal asserting edge `e` is ABSENT (`x_e == 0`)."""
    return -_lit_on(e, var_of, init_on, flip_enc)


def _build_base_ks_clauses(
    adj: Sequence[int],
    n: int,
    s: int,
    free_edges: Sequence[Tuple[int, int]],
    var_of: Dict[Tuple[int, int], int],
    init_on: Dict[Tuple[int, int], int],
    flip_enc: bool,
) -> Tuple[bool, List[Tuple[int, ...]]]:
    """Encode exact base `K_s`-free clauses over `free_edges` (supports flip or direct encoding)."""
    clauses: List[Tuple[int, ...]] = []
    seen_cl: Set[Tuple[int, ...]] = set()

    def _add_clause(lits: Sequence[int]) -> bool:
        cl = tuple(sorted(set(lits)))
        if not cl:
            return False
        if cl not in seen_cl:
            seen_cl.add(cl)
            clauses.append(cl)
        return True

    frozen1 = [int(adj[i]) for i in range(n)]
    free_adj = [0] * n
    for u, v in free_edges:
        frozen1[u] &= ~(1 << v)
        frozen1[v] &= ~(1 << u)
        free_adj[u] |= 1 << v
        free_adj[v] |= 1 << u

    if count_cliques_exact(frozen1, n, s) > 0:
        return False, []

    if s == 3:
        for u, v in free_edges:
            lo_uv = _lit_off((u, v), var_of, init_on, flip_enc)
            if (frozen1[u] & frozen1[v]) != 0:
                _add_clause((lo_uv,))
                continue
            m1 = free_adj[u] & frozen1[v]
            while m1:
                lsb = m1 & -m1
                w = lsb.bit_length() - 1
                m1 ^= lsb
                _add_clause((lo_uv, _lit_off(_edge_key(u, w), var_of, init_on, flip_enc)))
            m2 = frozen1[u] & free_adj[v]
            while m2:
                lsb = m2 & -m2
                w = lsb.bit_length() - 1
                m2 ^= lsb
                _add_clause((lo_uv, _lit_off(_edge_key(v, w), var_of, init_on, flip_enc)))
            m3 = (free_adj[u] & free_adj[v]) >> (v + 1)
            w = v + 1
            while m3:
                if m3 & 1:
                    _add_clause(
                        (
                            lo_uv,
                            _lit_off(_edge_key(u, w), var_of, init_on, flip_enc),
                            _lit_off(_edge_key(v, w), var_of, init_on, flip_enc),
                        )
                    )
                m3 >>= 1
                w += 1
        return True, clauses

    # For s == 4 or s == 5: encode 1-free unit & 2-free binary frozen extensions + current K_s cliques
    for u, v in free_edges:
        lo_uv = _lit_off((u, v), var_of, init_on, flip_enc)
        cn = frozen1[u] & frozen1[v]
        if cn.bit_count() >= s - 2 and has_clique_in_mask(frozen1, cn, s - 2):
            _add_clause((lo_uv,))
            continue
        if s == 4:
            m1 = free_adj[u] & frozen1[v]
            while m1:
                lsb = m1 & -m1
                w = lsb.bit_length() - 1
                m1 ^= lsb
                if (frozen1[u] & frozen1[v] & frozen1[w]) != 0:
                    _add_clause((lo_uv, _lit_off(_edge_key(u, w), var_of, init_on, flip_enc)))
            m2 = frozen1[u] & free_adj[v]
            while m2:
                lsb = m2 & -m2
                w = lsb.bit_length() - 1
                m2 ^= lsb
                if (frozen1[u] & frozen1[v] & frozen1[w]) != 0:
                    _add_clause((lo_uv, _lit_off(_edge_key(v, w), var_of, init_on, flip_enc)))

    for clq in find_cliques_capped(adj, n, s, 256, 0):
        lits = [
            _lit_off(_edge_key(clq[i], clq[j]), var_of, init_on, flip_enc)
            for i in range(len(clq))
            for j in range(i + 1, len(clq))
            if _edge_key(clq[i], clq[j]) in var_of
        ]
        if not _add_clause(lits):
            return False, []

    return True, clauses


def _run_cadical_once(
    cadical_bin: Path,
    num_vars: int,
    clauses: Sequence[Tuple[int, ...]],
    timeout_sec: int,
    seed: int,
    phase_true: bool,
) -> Tuple[str, Optional[Set[int]]]:
    """Run CaDiCaL 2.1.2 on DIMACS via stdin. Returns `(status, true_vars_set)`."""
    lines: List[str] = [f"p cnf {num_vars} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0")
    dimacs = "\n".join(lines) + "\n"

    cmd = [
        str(cadical_bin),
        "-q",
        f"--seed={int(seed) & 0x7FFFFFFF}",
        f"--phase={'true' if phase_true else 'false'}",
    ]
    try:
        res = subprocess.run(
            cmd,
            input=dimacs,
            capture_output=True,
            text=True,
            timeout=max(1, int(timeout_sec)),
            check=False,
        )
    except subprocess.TimeoutExpired:
        return "TIMEOUT", None

    if res.returncode == 20:
        return "UNSAT", None
    if res.returncode != 10:
        return f"UNKNOWN_RC_{res.returncode}", None

    true_vars: Set[int] = set()
    for ln in res.stdout.splitlines():
        if ln.startswith("v ") or ln.startswith("V "):
            for tok in ln[2:].split():
                val = int(tok)
                if val > 0:
                    true_vars.add(val)
    return "SAT", true_vars


def _solve_subproblem_cegar(
    adj: Sequence[int],
    n: int,
    s: int,
    t: int,
    w_s: int,
    w_t: int,
    free_edges: Sequence[Tuple[int, int]],
    cadical_bin: Path,
    deadline_ns: int,
    max_iters: int,
    seed_base: int,
    flip_enc: bool,
    phase_true: bool,
) -> Dict[str, Any]:
    """Run one bounded CEGAR subproblem over `free_edges` using CaDiCaL 2.1.2."""
    t0_ns = time.monotonic_ns()
    num_vars = len(free_edges)
    if num_vars == 0:
        return {
            "status": "NO_FREE_EDGES",
            "repaired": False,
            "cegar_iters": 0,
            "clauses_final": 0,
            "wall_ms": 0,
            "best_E": None,
            "best_adj": None,
        }

    var_of: Dict[Tuple[int, int], int] = {e: idx + 1 for idx, e in enumerate(free_edges)}
    init_on: Dict[Tuple[int, int], int] = {
        (u, v): ((int(adj[u]) >> v) & 1) for (u, v) in free_edges
    }

    feasible, clauses = _build_base_ks_clauses(
        adj, n, s, free_edges, var_of, init_on, flip_enc=flip_enc
    )
    if not feasible:
        return {
            "status": "FROZEN_CORE_UNSAT",
            "repaired": False,
            "cegar_iters": 0,
            "clauses_final": 0,
            "wall_ms": (time.monotonic_ns() - t0_ns) // 1_000_000,
            "best_E": None,
            "best_adj": None,
        }

    seen_clauses: Set[Tuple[int, ...]] = set(clauses)
    base_frozen = [int(adj[i]) for i in range(n)]
    for u, v in free_edges:
        base_frozen[u] &= ~(1 << v)
        base_frozen[v] &= ~(1 << u)

    def _add_blocking(lits: Sequence[int]) -> bool:
        cl = tuple(sorted(set(lits)))
        if not cl:
            return False
        if cl not in seen_clauses:
            seen_clauses.add(cl)
            clauses.append(cl)
        return True

    # Pre-seed current comp(K_t) cliques in `adj` + up to 24 exposed by deleting free edges
    pre_kt = find_cliques_capped(comp_adj(adj, n), n, t, 32, 0) + find_cliques_capped(
        comp_adj(base_frozen, n), n, t, 24, 0
    )
    for clq in pre_kt:
        lits_t = [
            _lit_on(_edge_key(clq[i], clq[j]), var_of, init_on, flip_enc)
            for i in range(len(clq))
            for j in range(i + 1, len(clq))
            if _edge_key(clq[i], clq[j]) in var_of
        ]
        if not _add_blocking(lits_t):
            return {
                "status": "FROZEN_COMP_UNSAT",
                "repaired": False,
                "cegar_iters": 0,
                "clauses_final": len(clauses),
                "wall_ms": (time.monotonic_ns() - t0_ns) // 1_000_000,
                "best_E": None,
                "best_adj": None,
            }

    best_E: Optional[int] = None
    best_adj: Optional[List[int]] = None
    cegar_iters = 0
    final_status = "BUDGET_EXHAUSTED"

    for it in range(int(max_iters)):
        now_ns = time.monotonic_ns()
        if now_ns >= deadline_ns:
            final_status = "TIMEOUT"
            break
        rem_ms = (deadline_ns - now_ns) // 1_000_000
        per_call_sec = max(1, min(5, (rem_ms + 999) // 1000))
        cegar_iters += 1

        st, true_vars = _run_cadical_once(
            cadical_bin,
            num_vars,
            clauses,
            timeout_sec=per_call_sec,
            seed=sm64_mix((seed_base ^ (it * 0x9E3779B97F4A7C15)) & MASK64) & 0x7FFFFFFF,
            phase_true=phase_true,
        )
        if st == "UNSAT":
            final_status = "UNSAT"
            break
        if st != "SAT" or true_vars is None:
            final_status = st
            break

        cand = list(base_frozen)
        for idx, (u, v) in enumerate(free_edges):
            v_is_true = 1 if ((idx + 1) in true_vars) else 0
            edge_on = (init_on[(u, v)] ^ v_is_true) if flip_enc else v_is_true
            if edge_on:
                cand[u] |= 1 << v
                cand[v] |= 1 << u

        rot = (it * 7) % n
        ks_list = [] if s == 3 else find_cliques_capped(cand, n, s, 48, rot)
        kt_list = find_cliques_capped(comp_adj(cand, n), n, t, 48, rot)

        if len(ks_list) == 0 and len(kt_list) == 0:
            validate_graph(cand, n)
            ex_ks = count_cliques_exact(cand, n, s)
            ex_kt = count_cliques_exact(comp_adj(cand, n), n, t)
            if ex_ks == 0 and ex_kt == 0:
                return {
                    "status": "REPAIRED_E0",
                    "repaired": True,
                    "cegar_iters": cegar_iters,
                    "clauses_final": len(clauses),
                    "wall_ms": (time.monotonic_ns() - t0_ns) // 1_000_000,
                    "best_E": 0,
                    "best_ks": 0,
                    "best_kt": 0,
                    "best_adj": cand,
                }
            ks_list = find_cliques_capped(cand, n, s, 48, 0)
            kt_list = find_cliques_capped(comp_adj(cand, n), n, t, 48, 0)

        if len(ks_list) < 48 and len(kt_list) < 48:
            cand_e = w_s * len(ks_list) + w_t * len(kt_list)
            if best_E is None or cand_e < best_E:
                best_E = cand_e
                best_adj = list(cand)

        added_here = 0
        for clq in ks_list:
            lits_s = [
                _lit_off(_edge_key(clq[i], clq[j]), var_of, init_on, flip_enc)
                for i in range(len(clq))
                for j in range(i + 1, len(clq))
                if _edge_key(clq[i], clq[j]) in var_of
            ]
            if not lits_s:
                final_status = "UNSAT"
                break
            prev_n = len(clauses)
            _add_blocking(lits_s)
            if len(clauses) > prev_n:
                added_here += 1
        if final_status == "UNSAT":
            break

        for clq in kt_list:
            lits_t = [
                _lit_on(_edge_key(clq[i], clq[j]), var_of, init_on, flip_enc)
                for i in range(len(clq))
                for j in range(i + 1, len(clq))
                if _edge_key(clq[i], clq[j]) in var_of
            ]
            if not lits_t:
                final_status = "UNSAT"
                break
            prev_n = len(clauses)
            _add_blocking(lits_t)
            if len(clauses) > prev_n:
                added_here += 1
        if final_status == "UNSAT":
            break
        if added_here == 0:
            final_status = "NO_NEW_CLAUSES"
            break

    return {
        "status": final_status,
        "repaired": False,
        "cegar_iters": cegar_iters,
        "clauses_final": len(clauses),
        "wall_ms": (time.monotonic_ns() - t0_ns) // 1_000_000,
        "best_E": best_E,
        "best_adj": best_adj,
    }


def repair_ramsey_cegar(
    adj: Sequence[int],
    n: int,
    s: int,
    t: int,
    w_s: int = 1,
    w_t: int = 1,
    *,
    time_budget_ms: int = 5000,
    max_iters_per_stage: int = 120,
    cadical_bin: Path = DEFAULT_CADICAL_BIN,
    seed_u64: int = 0x5235534154524550,
) -> Dict[str, Any]:
    """Multi-stage escalating partial-graph CEGAR SAT repair using `CaDiCaL 2.1.2`.

    Starts with flip-encoded minimal-perturbation stages (`f_e = 0` keeps clean edges of `G`)
    over compact defect neighborhoods, escalating to full hitting-set incident rewiring
    (`incident_H`) and dense exploration within `time_budget_ms`.
    """
    t0_ns = time.monotonic_ns()
    deadline_ns = t0_ns + int(time_budget_ms) * 1_000_000

    init_adj = [int(x) & MASK64 for x in adj]
    validate_graph(init_adj, n)
    init_ks = count_cliques_exact(init_adj, n, s)
    init_kt = count_cliques_exact(comp_adj(init_adj, n), n, t)
    init_E = w_s * init_ks + w_t * init_kt

    if init_E == 0:
        return {
            "repaired": True,
            "improved": False,
            "status": "ALREADY_E0",
            "n": n,
            "s": s,
            "t": t,
            "init_E": 0,
            "final_E": 0,
            "final_ks": 0,
            "final_kt": 0,
            "adj": init_adj,
            "stages_tried": 0,
            "total_cegar_iters": 0,
            "wall_ms": 0,
        }

    if not cadical_bin.is_file():
        return {
            "repaired": False,
            "improved": False,
            "status": "CADICAL_MISSING",
            "n": n,
            "s": s,
            "t": t,
            "init_E": init_E,
            "final_E": init_E,
            "final_ks": init_ks,
            "final_kt": init_kt,
            "adj": init_adj,
            "stages_tried": 0,
            "total_cegar_iters": 0,
            "wall_ms": 0,
        }

    # Escalating stage schedule: (d_extra, mode, buffer_k, flip_enc, phase_true, frac_num, frac_den)
    # Stages 0..3 use flip-variable encoding with phase_true=False (minimal perturbation of G!),
    # Stage 4 adds direct dense maximal-K_s-free search (`flip_enc=False, phase_true=True`).
    stages: Tuple[Tuple[int, str, int, bool, bool, int, int], ...] = (
        (2, "tight_defects", 16, True, False, 1, 6),
        (3, "induced_plus_buf", 28, True, False, 1, 5),
        (2, "incident_H", 0, True, False, 1, 3),
        (5, "incident_H", 0, True, False, 1, 2),
        (2, "incident_H", 0, False, True, 1, 1),
    )

    best_E = init_E
    best_ks = init_ks
    best_kt = init_kt
    best_adj = list(init_adj)
    total_iters = 0
    stage_logs: List[Dict[str, Any]] = []
    seen_cfgs: Set[Tuple[bool, bool, Tuple[Tuple[int, int], ...]]] = set()
    all_unsat = True

    for st_idx, (d_extra, mode, buf_k, flip_enc, phase_true, f_num, f_den) in enumerate(stages):
        now_ns = time.monotonic_ns()
        if now_ns >= deadline_ns:
            all_unsat = False
            break
        rem_ns = deadline_ns - now_ns
        stage_slice_ns = (rem_ns * f_num) // f_den
        if st_idx + 1 == len(stages) or stage_slice_ns < 500_000_000:
            stage_deadline_ns = deadline_ns
        else:
            stage_deadline_ns = now_ns + stage_slice_ns

        hit_set, d_set, ks_clq, kt_clq = compute_defect_hitting_and_set(
            best_adj, n, s, t, target_d_size=min(n, max(8, 8 + d_extra))
        )
        d_target = min(n, max(len(hit_set) + d_extra, min(16, 8 + d_extra)))
        if len(d_set) != d_target:
            hit_set, d_set, ks_clq, kt_clq = compute_defect_hitting_and_set(
                best_adj, n, s, t, target_d_size=d_target
            )

        free_edges = select_free_edges(
            best_adj, n, s, hit_set, d_set, ks_clq, kt_clq, mode=mode, buffer_k=buf_k
        )
        cfg_key = (flip_enc, phase_true, tuple(free_edges))
        if cfg_key in seen_cfgs:
            continue
        seen_cfgs.add(cfg_key)

        sub = _solve_subproblem_cegar(
            best_adj,
            n,
            s,
            t,
            w_s,
            w_t,
            free_edges,
            cadical_bin=cadical_bin,
            deadline_ns=stage_deadline_ns,
            max_iters=max_iters_per_stage,
            seed_base=sm64_mix((seed_u64 ^ (st_idx * 0x517CC1B727220A95)) & MASK64),
            flip_enc=flip_enc,
            phase_true=phase_true,
        )
        total_iters += int(sub["cegar_iters"])
        stage_logs.append(
            {
                "stage": st_idx,
                "mode": mode,
                "flip_enc": flip_enc,
                "phase_true": phase_true,
                "hit_size": len(hit_set),
                "d_size": len(d_set),
                "free_edges": len(free_edges),
                "status": sub["status"],
                "cegar_iters": sub["cegar_iters"],
                "clauses_final": sub["clauses_final"],
                "wall_ms": sub["wall_ms"],
                "stage_best_E": sub["best_E"],
            }
        )
        if sub["status"] not in ("UNSAT", "FROZEN_CORE_UNSAT", "FROZEN_COMP_UNSAT"):
            all_unsat = False

        if sub["repaired"] and sub["best_adj"] is not None:
            cand = list(sub["best_adj"])
            validate_graph(cand, n)
            v_ks = count_cliques_exact(cand, n, s)
            v_kt = count_cliques_exact(comp_adj(cand, n), n, t)
            if v_ks == 0 and v_kt == 0:
                return {
                    "repaired": True,
                    "improved": True,
                    "status": "REPAIRED_E0",
                    "n": n,
                    "s": s,
                    "t": t,
                    "init_E": init_E,
                    "final_E": 0,
                    "final_ks": 0,
                    "final_kt": 0,
                    "adj": cand,
                    "stages_tried": len(stage_logs),
                    "total_cegar_iters": total_iters,
                    "wall_ms": (time.monotonic_ns() - t0_ns) // 1_000_000,
                    "stages": stage_logs,
                }

        if sub["best_adj"] is not None and sub["best_E"] is not None and int(sub["best_E"]) < best_E:
            cand = list(sub["best_adj"])
            validate_graph(cand, n)
            v_ks = count_cliques_exact(cand, n, s)
            v_kt = count_cliques_exact(comp_adj(cand, n), n, t)
            v_e = w_s * v_ks + w_t * v_kt
            if v_e < best_E:
                best_E = v_e
                best_ks = v_ks
                best_kt = v_kt
                best_adj = cand

    return {
        "repaired": (best_E == 0),
        "improved": (best_E < init_E),
        "status": (
            "UNSAT_ALL_STAGES"
            if (all_unsat and best_E == init_E)
            else ("IMPROVED" if best_E < init_E else "BOUNDED_NO_E0")
        ),
        "n": n,
        "s": s,
        "t": t,
        "init_E": init_E,
        "final_E": best_E,
        "final_ks": best_ks,
        "final_kt": best_kt,
        "adj": best_adj,
        "stages_tried": len(stage_logs),
        "total_cegar_iters": total_iters,
        "wall_ms": (time.monotonic_ns() - t0_ns) // 1_000_000,
        "stages": stage_logs,
    }


def make_synthetic_perturbed_r45() -> Tuple[List[int], int, int, int]:
    """Perturb verified E=0 R(4,5)>=25 graph to a deterministic synthetic E>=3 defect graph."""
    base = list(_SELFTEST_R45_E0)
    assert count_cliques_exact(base, 24, 4) == 0
    assert count_cliques_exact(comp_adj(base, 24), 24, 5) == 0
    for u in range(24):
        for v in range(u + 1, 24):
            g = list(base)
            g[u] ^= 1 << v
            g[v] ^= 1 << u
            u2, v2 = (u + 1) % 24, (v + 1) % 24
            if u2 != v2 and _edge_key(u2, v2) != (u, v):
                g[u2] ^= 1 << v2
                g[v2] ^= 1 << u2
                ks = count_cliques_exact(g, 24, 4)
                kt = count_cliques_exact(comp_adj(g, 24), 24, 5)
                if 3 <= ks + kt <= 6:
                    return g, ks, kt, ks + kt
    raise RuntimeError("Failed to construct synthetic E>=3 perturbed R(4,5) graph")


def run_self_test(cadical_bin: Path = DEFAULT_CADICAL_BIN) -> Dict[str, Any]:
    """Pure-integer self-test: repairs synthetic perturbed R(4,5;24) E>=3 -> E=0 + UNSAT R(3,3;6) canary."""
    pert_adj, p_ks, p_kt, p_e = make_synthetic_perturbed_r45()
    rep = repair_ramsey_cegar(
        pert_adj,
        24,
        4,
        5,
        w_s=1,
        w_t=1,
        time_budget_ms=10_000,
        max_iters_per_stage=80,
        cadical_bin=cadical_bin,
    )
    ok_r45 = (
        bool(rep["repaired"])
        and int(rep["final_E"]) == 0
        and count_cliques_exact(rep["adj"], 24, 4) == 0
        and count_cliques_exact(comp_adj(rep["adj"], 24), 24, 5) == 0
    )

    k6_empty = [0] * 6
    rep_unsat = repair_ramsey_cegar(
        k6_empty,
        6,
        3,
        3,
        w_s=1,
        w_t=1,
        time_budget_ms=5_000,
        max_iters_per_stage=80,
        cadical_bin=cadical_bin,
    )
    ok_unsat = (not bool(rep_unsat["repaired"])) and str(rep_unsat["status"]) == "UNSAT_ALL_STAGES"

    c5_bad = [0b10110, 0b00101, 0b01011, 0b10100, 0b01001]
    assert count_cliques_exact(c5_bad, 5, 3) == 1
    rep_c5 = repair_ramsey_cegar(
        c5_bad,
        5,
        3,
        3,
        w_s=1,
        w_t=1,
        time_budget_ms=5_000,
        max_iters_per_stage=40,
        cadical_bin=cadical_bin,
    )
    ok_c5 = (
        bool(rep_c5["repaired"])
        and int(rep_c5["final_E"]) == 0
        and count_cliques_exact(rep_c5["adj"], 5, 3) == 0
        and count_cliques_exact(comp_adj(rep_c5["adj"], 5), 5, 3) == 0
    )

    checks = {
        "r45_synthetic_perturbed_repair_to_e0": ok_r45,
        "r33_n6_impossible_unsat_canary": ok_unsat,
        "r33_c5_perturbed_repair_to_e0": ok_c5,
    }
    return {
        "schema": "r5_ramsey_sat_repair_selftest_v1",
        "verdict": "PASS" if all(checks.values()) else "FAIL",
        "checks_passed": sum(1 for v in checks.values() if v),
        "checks_total": len(checks),
        "checks": checks,
        "r45_init_E": p_e,
        "r45_init_ks": p_ks,
        "r45_init_kt": p_kt,
        "r45_final_E": int(rep["final_E"]),
        "r45_cegar_iters": int(rep["total_cegar_iters"]),
        "r45_wall_ms": int(rep["wall_ms"]),
        "r33_n6_status": str(rep_unsat["status"]),
        "c5_cegar_iters": int(rep_c5["total_cegar_iters"]),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="CaDiCaL 2.1.2 Partial-Graph CEGAR SAT Repair for Ramsey.")
    ap.add_argument("--cadical", type=Path, default=DEFAULT_CADICAL_BIN)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--probe-r310-e9", action="store_true")
    ap.add_argument("--budget-sec", type=int, default=30)
    args = ap.parse_args(argv)

    if args.self_test:
        res = run_self_test(args.cadical)
        print(json.dumps(res, indent=2))
        return 0 if res["verdict"] == "PASS" else 1

    if args.probe_r310_e9:
        res = repair_ramsey_cegar(
            R4_CHAMP_R310_E9,
            40,
            3,
            10,
            w_s=1,
            w_t=1,
            time_budget_ms=int(args.budget_sec) * 1000,
            max_iters_per_stage=250,
            cadical_bin=args.cadical,
        )
        out = dict(res)
        if not res["repaired"]:
            out.pop("adj", None)
        print(json.dumps(out, indent=2))
        return 0

    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
