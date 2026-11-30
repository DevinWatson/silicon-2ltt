"""Pure-Integer RNBP/A1/A2/XZLBZ & CaDiCaL 2.1.2 Linear-SLP Minimizer (`hunts_r5/sbox_wr/sat_linear_slp.py`).

Provides strictly zero-float, exact-verified linear straight-line program (XOR-only) synthesis
and peephole minimization for AES tower-field layers `U (8->22)`, `D (13->6)`, and `B (18->8)`:
  1. Fast pure-integer multi-heuristic `rnbp_xzlbz_search` supporting 8 tie-break/cancellation
     modes (BP, RNBP, A1, A2, Paar, XZLBZ norm-weighted, d=2-bridge, perturbed RNBP) with
     exact `d = 0 / 1 / 2` tracking and deterministic SplitMix64 seeding.
  2. Exact & sliding-window peephole `CaDiCaL 2.1.2` SAT linear-SLP optimizer
     (`cadical_minimize_linear_slp` / `cadical_peephole_linear_slp`) that proves exact `k`-gate
     existence (or UNSAT) on small/medium sub-problems (e.g., `D` or a `k`-gate window of `U`/`B`)
     with bounded conflict budget and 100% independent linear-mask verification.

Strictly ZERO floats, ZERO `/` true division, ZERO `scipy`/`numpy`, ZERO float timers.
"""

from __future__ import annotations

import os
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

MASK64: int = 0xFFFFFFFFFFFFFFFF
DEFAULT_CADICAL_EXE: Path = Path(
    r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.36.0\bin\cadical.exe"
)


def sm64_mix(z: int) -> int:
    z &= MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def verify_linear_slp(
    n_in: int,
    targets: Sequence[int],
    pairs: Sequence[Tuple[int, int]],
) -> Optional[List[int]]:
    """Independently verify an XOR-only SLP over `GF(2)^{n_in}` and return output wire indices."""
    base: List[int] = [1 << i for i in range(n_in)]
    for u, v in pairs:
        if u < 0 or v < 0 or u >= len(base) or v >= len(base) or u == v:
            return None
        base.append(base[u] ^ base[v])
    wire_of: Dict[int, int] = {}
    for idx, val in enumerate(base):
        if val not in wire_of:
            wire_of[val] = idx
    if not all(t in wire_of for t in targets):
        return None
    return [wire_of[t] for t in targets]


def prune_linear_slp(
    n_in: int,
    targets: Sequence[int],
    pairs: Sequence[Tuple[int, int]],
) -> Tuple[List[Tuple[int, int]], List[int]]:
    """Remove unused gates and duplicate-value wires from a verified linear SLP."""
    outs = verify_linear_slp(n_in, targets, pairs)
    if outs is None:
        raise ValueError("Cannot prune invalid linear SLP")
    live: Set[int] = set()
    stk: List[int] = list(outs)
    while stk:
        w = stk.pop()
        if w >= n_in:
            g = w - n_in
            if g not in live:
                live.add(g)
                u, v = pairs[g]
                stk.append(u)
                stk.append(v)
    remap: Dict[int, int] = {i: i for i in range(n_in)}
    new_pairs: List[Tuple[int, int]] = []
    for g in range(len(pairs)):
        if g in live:
            u, v = pairs[g]
            nu, nv = remap[u], remap[v]
            if nu > nv:
                nu, nv = nv, nu
            remap[n_in + g] = n_in + len(new_pairs)
            new_pairs.append((nu, nv))
    new_outs = [remap[w] for w in outs]
    check = verify_linear_slp(n_in, targets, new_pairs)
    assert check is not None
    return new_pairs, new_outs


# ---------------------------------------------------------------------------
# 1. Pure-Integer 8-Mode RNBP / BP / A1 / A2 / Paar / XZLBZ Linear Search
# ---------------------------------------------------------------------------

def rnbp_xzlbz_search(
    n_in: int,
    targets: Sequence[int],
    max_gates: int,
    trials: int,
    seed_u64: int,
    use_d2: bool = True,
) -> Optional[Tuple[List[Tuple[int, int]], List[int]]]:
    """Search for an XOR-only SLP of length `<= max_gates` computing `targets` over `GF(2)^{n_in}`."""
    n_tgt = len(targets)
    t_list = [int(t) for t in targets]
    best_pairs: Optional[List[Tuple[int, int]]] = None
    best_outs: Optional[List[int]] = None
    cur_lim = int(max_gates)

    for tr in range(int(trials)):
        algo = tr & 7
        tr_seed = sm64_mix((seed_u64 ^ ((tr + 1) * 0x9E3779B97F4A7C15)) & MASK64)
        base: List[int] = [1 << i for i in range(n_in)]
        base_set: Set[int] = set(base)
        base_idx: Dict[int, int] = {val: i for i, val in enumerate(base)}
        reps: List[List[int]] = [[b for b in range(n_in) if (t >> b) & 1] for t in t_list]
        dist: List[int] = [0 if t in base_set else (t.bit_count() - 1) for t in t_list]
        pairs: List[Tuple[int, int]] = []
        aborted = False

        for it in range(cur_lim + 2):
            if all(d == 0 for d in dist):
                break
            if len(pairs) >= cur_lim:
                aborted = True
                break

            d1_list = [ti for ti in range(n_tgt) if dist[ti] == 1]
            if d1_list:
                sel_ti = d1_list[(sm64_mix(tr_seed ^ (it << 40)) & 0xFFFF) % len(d1_list)]
                tv = t_list[sel_ti]
                u_p, v_p = -1, -1
                for i, bi in enumerate(base):
                    j = base_idx.get(tv ^ bi, -1)
                    if j > i:
                        u_p, v_p = i, j
                        break
                if u_p < 0:
                    aborted = True
                    break
                w = base[u_p] ^ base[v_p]
                new_idx = len(base)
                pairs.append((u_p, v_p))
                base.append(w)
                base_set.add(w)
                base_idx[w] = new_idx
                for tj in range(n_tgt):
                    if dist[tj] == 0:
                        continue
                    if t_list[tj] == w:
                        dist[tj] = 0
                        reps[tj] = [new_idx]
                        continue
                    if u_p in reps[tj] and v_p in reps[tj]:
                        reps[tj] = [x for x in reps[tj] if x != u_p and x != v_p] + [new_idx]
                        if len(reps[tj]) - 1 < dist[tj]:
                            dist[tj] = len(reps[tj]) - 1
                    rem = t_list[tj] ^ w
                    if rem in base_set:
                        dist[tj] = 1
                    elif use_d2 and dist[tj] >= 3 and len(base) <= 40:
                        for ka in range(new_idx):
                            kb = base_idx.get(rem ^ base[ka], -1)
                            if kb > ka and kb < new_idx:
                                dist[tj] = 2
                                reps[tj] = [new_idx, ka, kb]
                                break
                continue

            nb = len(base)
            in_rep_mask = [0] * nb
            for tj in range(n_tgt):
                if dist[tj] > 1:
                    bit = 1 << tj
                    for wi in reps[tj]:
                        in_rep_mask[wi] |= bit

            best_key = (1 << 64) - 1
            best_choice: Optional[Tuple[int, int, List[int]]] = None
            seen_w = set(base_set)
            do_d2_scan = use_d2 and (nb <= 36)

            for i in range(nb):
                bi = base[i]
                mi = in_rep_mask[i]
                for j in range(i + 1, nb):
                    w = bi ^ base[j]
                    if w in seen_w:
                        continue
                    seen_w.add(w)
                    shared = mi & in_rep_mask[j]
                    nd = list(dist)
                    imp = False
                    n_d1 = 0
                    n_d2 = 0
                    sh_cnt = 0
                    for tj in range(n_tgt):
                        d0 = nd[tj]
                        if d0 <= 1:
                            continue
                        d1 = d0
                        if (shared >> tj) & 1:
                            sh_cnt += 1
                            cand_d = len(reps[tj]) - 2
                            if cand_d < d1:
                                d1 = cand_d
                        rem = t_list[tj] ^ w
                        if rem in base_set:
                            d1 = 1
                        elif do_d2_scan and d1 >= 3:
                            for bval in base:
                                if (rem ^ bval) in base_set:
                                    d1 = 2
                                    break
                        if d1 == 1:
                            n_d1 += 1
                        elif d1 == 2 and d0 > 2:
                            n_d2 += 1
                        if d1 < d0:
                            nd[tj] = d1
                            imp = True
                    if not imp:
                        continue
                    s1 = sum(nd)
                    s2 = sum(x * x for x in nd)
                    tie = sm64_mix(tr_seed ^ (it << 40) ^ (i << 16) ^ j) & 0x3FF
                    s2_cl = min(4095, s2)
                    if algo == 0:
                        sc = (s1 << 22) | ((4095 - s2_cl) << 10) | tie
                    elif algo == 1:
                        sc = (s1 << 22) | (tie << 12) | (4095 - s2_cl)
                    elif algo == 2:
                        m2 = min(4095, s2 + (n_d1 << 3))
                        sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                    elif algo == 3:
                        m2 = min(4095, s2 + (n_d1 * 6) + (sh_cnt << 2))
                        sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                    elif algo == 4:
                        # Paar / high-cancellation priority
                        m2 = min(4095, (sh_cnt * 12) + (n_d1 * 10) + s2)
                        sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                    elif algo == 5:
                        # XZLBZ-style norm-weighted + d2 bridge
                        m2 = min(4095, s2 + s1 + (n_d1 * 10) + (n_d2 * 6))
                        sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                    elif algo == 6:
                        # d=2 bridge priority for wide matrices (B: 18->8)
                        m2 = min(4095, (n_d2 * 16) + (n_d1 * 12) + s2)
                        sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                    else:
                        # Perturbed RNBP with relaxed tie-window
                        m2 = min(4095, s2 + (sh_cnt << 3))
                        sc = (s1 << 22) | ((tie & 0x1FF) << 13) | ((4095 - m2) << 1)
                    ck = (sc << 32) | (i << 16) | j
                    if ck < best_key:
                        best_key = ck
                        best_choice = (i, j, nd)

            if best_choice is None:
                aborted = True
                break
            u_p, v_p, best_nd = best_choice
            w = base[u_p] ^ base[v_p]
            new_idx = len(base)
            pairs.append((u_p, v_p))
            base.append(w)
            base_set.add(w)
            base_idx[w] = new_idx
            for tj in range(n_tgt):
                if dist[tj] == 0:
                    continue
                if t_list[tj] == w:
                    dist[tj] = 0
                    reps[tj] = [new_idx]
                    continue
                if u_p in reps[tj] and v_p in reps[tj]:
                    reps[tj] = [x for x in reps[tj] if x != u_p and x != v_p] + [new_idx]
                rem = t_list[tj] ^ w
                if rem in base_set:
                    best_nd[tj] = 1
                elif use_d2 and best_nd[tj] >= 3 and len(base) <= 40:
                    for ka in range(new_idx):
                        kb = base_idx.get(rem ^ base[ka], -1)
                        if kb > ka and kb < new_idx:
                            best_nd[tj] = 2
                            reps[tj] = [new_idx, ka, kb]
                            break
            dist = best_nd

        if (not aborted) and all(d == 0 for d in dist) and len(pairs) <= cur_lim:
            pruned_p, pruned_o = prune_linear_slp(n_in, t_list, pairs)
            if len(pruned_p) <= cur_lim:
                best_pairs = pruned_p
                best_outs = pruned_o
                cur_lim = len(pruned_p) - 1
                if cur_lim <= 0:
                    break

    if best_pairs is not None and best_outs is not None:
        return best_pairs, best_outs
    return None


# ---------------------------------------------------------------------------
# 2. Pure-Integer CaDiCaL 2.1.2 Exact / Peephole Linear-SLP SAT Minimizer
# ---------------------------------------------------------------------------

def _run_cadical_cnf(
    n_vars: int,
    clauses: Sequence[Sequence[int]],
    *,
    cadical_exe: Path = DEFAULT_CADICAL_EXE,
    conflict_limit: int = 50000,
    timeout_sec: int = 10,
) -> Tuple[str, Set[int]]:
    """Run `CaDiCaL 2.1.2` on a pure-integer DIMACS CNF and return `(status, true_vars)`."""
    if not cadical_exe.is_file():
        return ("NO_SOLVER", set())

    lines: List[str] = [f"p cnf {n_vars} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(lit) for lit in cl) + " 0")
    cnf_text = "\n".join(lines) + "\n"

    fd, tmp_name = tempfile.mkstemp(prefix="r5_lin_", suffix=".cnf")
    tmp_path = Path(tmp_name)
    try:
        os.write(fd, cnf_text.encode("ascii"))
        os.close(fd)
        cmd = [str(cadical_exe), "-q", f"-c", str(int(conflict_limit)), str(tmp_path)]
        try:
            res = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=int(timeout_sec),
                check=False,
            )
        except subprocess.TimeoutExpired:
            return ("UNKNOWN", set())

        if res.returncode == 10:
            true_vars: Set[int] = set()
            for ln in res.stdout.splitlines():
                if ln.startswith("v "):
                    for tok in ln[2:].split():
                        iv = int(tok)
                        if iv > 0:
                            true_vars.add(iv)
            return ("SAT", true_vars)
        if res.returncode == 20:
            return ("UNSAT", set())
        return ("UNKNOWN", set())
    finally:
        if tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass


def cadical_solve_linear_subproblem(
    base_masks: Sequence[int],
    needed_masks: Sequence[int],
    k_gates: int,
    bit_width: int,
    *,
    cadical_exe: Path = DEFAULT_CADICAL_EXE,
    conflict_limit: int = 40000,
    timeout_sec: int = 8,
) -> Tuple[str, Optional[List[Tuple[int, int]]]]:
    """Ask `CaDiCaL 2.1.2` if `k_gates` XOR gates added to `base_masks` can produce ALL `needed_masks`.

    Each gate `g in 0..k_gates-1` picks `0 <= u < v < len(base_masks) + g` and outputs
    `vec[len(base_masks) + g] = vec[u] ^ vec[v]` bit-for-bit over `0..bit_width-1`.
    Uses sequential one-hot selectors + XOR Tseitin bit-blasting + dead-gate symmetry breaking.
    """
    n_base = len(base_masks)
    base_set = set(base_masks)
    rem_needed = []
    seen_n: Set[int] = set()
    for m in needed_masks:
        if m not in base_set and m not in seen_n:
            rem_needed.append(m)
            seen_n.add(m)
    if not rem_needed:
        return ("SAT", [])
    if k_gates < len(rem_needed):
        return ("UNSAT", None)

    n_total = n_base + k_gates
    clauses: List[List[int]] = []
    next_var = 1

    def new_var() -> int:
        nonlocal next_var
        v = next_var
        next_var += 1
        return v

    # Wire vector variables vec[w][b] for w in n_base..n_total-1, b in 0..bit_width-1
    # (for w < n_base, value is known constant!)
    vec_var: Dict[Tuple[int, int], int] = {}
    for w in range(n_base, n_total):
        for b in range(bit_width):
            vec_var[(w, b)] = new_var()

    s1: Dict[Tuple[int, int], int] = {}
    s2: Dict[Tuple[int, int], int] = {}

    for g in range(k_gates):
        w = n_base + g
        # s1[g, u] for 0 <= u <= w - 2; s2[g, v] for 1 <= v <= w - 1
        u_vars: List[int] = []
        v_vars: List[int] = []
        for u in range(w - 1):
            vu = new_var()
            s1[(g, u)] = vu
            u_vars.append(vu)
        for v in range(1, w):
            vv = new_var()
            s2[(g, v)] = vv
            v_vars.append(vv)

        # ExactlyOne(u_vars) & ExactlyOne(v_vars) via pairwise (w <= 48 is tiny)
        clauses.append(list(u_vars))
        for i in range(len(u_vars)):
            for j in range(i + 1, len(u_vars)):
                clauses.append([-u_vars[i], -u_vars[j]])
        clauses.append(list(v_vars))
        for i in range(len(v_vars)):
            for j in range(i + 1, len(v_vars)):
                clauses.append([-v_vars[i], -v_vars[j]])

        # Enforce strict ordering u < v
        for u in range(w - 1):
            for v in range(1, u + 1):
                clauses.append([-s1[(g, u)], -s2[(g, v)]])

        # Operand bit variables a[g, b], b_op[g, b]
        for b in range(bit_width):
            av = new_var()
            bv = new_var()
            ov = vec_var[(w, b)]
            # s1[g, u] -> (av == bit(u, b))
            for u in range(w - 1):
                su = s1[(g, u)]
                if u < n_base:
                    bit_u = (base_masks[u] >> b) & 1
                    clauses.append([-su, av if bit_u else -av])
                else:
                    wu = vec_var[(u, b)]
                    clauses.append([-su, -av, wu])
                    clauses.append([-su, av, -wu])
            # s2[g, v] -> (bv == bit(v, b))
            for v in range(1, w):
                sv = s2[(g, v)]
                if v < n_base:
                    bit_v = (base_masks[v] >> b) & 1
                    clauses.append([-sv, bv if bit_v else -bv])
                else:
                    wv = vec_var[(v, b)]
                    clauses.append([-sv, -bv, wv])
                    clauses.append([-sv, bv, -wv])
            # ov <-> av ^ bv (4 clauses)
            clauses.append([-av, -bv, -ov])
            clauses.append([-av, bv, ov])
            clauses.append([av, -bv, ov])
            clauses.append([av, bv, -ov])

    # Every needed mask must match at least one new gate wire w in n_base..n_total-1
    tgt_sel: Dict[Tuple[int, int], int] = {}
    for ti, mask in enumerate(rem_needed):
        sel_lits: List[int] = []
        for g in range(k_gates):
            w = n_base + g
            tv = new_var()
            tgt_sel[(ti, g)] = tv
            sel_lits.append(tv)
            for b in range(bit_width):
                bit_m = (mask >> b) & 1
                clauses.append([-tv, vec_var[(w, b)] if bit_m else -vec_var[(w, b)]])
        clauses.append(sel_lits)

    # Symmetry breaking: every new gate g must be used by a later gate g' > g OR as a needed target!
    for g in range(k_gates):
        w = n_base + g
        use_lits: List[int] = [tgt_sel[(ti, g)] for ti in range(len(rem_needed))]
        for g2 in range(g + 1, k_gates):
            if (g2, w) in s1:
                use_lits.append(s1[(g2, w)])
            if (g2, w) in s2:
                use_lits.append(s2[(g2, w)])
        clauses.append(use_lits)

    # Non-zero wire guard (a gate cannot compute 0 since u < v and values shouldn't duplicate)
    for g in range(k_gates):
        w = n_base + g
        clauses.append([vec_var[(w, b)] for b in range(bit_width)])

    status, model = _run_cadical_cnf(
        next_var - 1,
        clauses,
        cadical_exe=cadical_exe,
        conflict_limit=conflict_limit,
        timeout_sec=timeout_sec,
    )
    if status != "SAT":
        return (status, None)

    out_pairs: List[Tuple[int, int]] = []
    cur_vals = list(base_masks)
    for g in range(k_gates):
        w = n_base + g
        u_pick = -1
        v_pick = -1
        for u in range(w - 1):
            if s1[(g, u)] in model:
                u_pick = u
                break
        for v in range(1, w):
            if s2[(g, v)] in model:
                v_pick = v
                break
        if u_pick < 0 or v_pick < 0 or u_pick >= v_pick:
            return ("ERROR", None)
        out_pairs.append((u_pick, v_pick))
        cur_vals.append(cur_vals[u_pick] ^ cur_vals[v_pick])
    val_set = set(cur_vals)
    if not all(m in val_set for m in rem_needed):
        return ("ERROR", None)
    return ("SAT", out_pairs)


def cadical_peephole_linear_slp(
    n_in: int,
    targets: Sequence[int],
    pairs: Sequence[Tuple[int, int]],
    *,
    window_sizes: Sequence[int] = (4, 5, 6),
    cadical_exe: Path = DEFAULT_CADICAL_EXE,
    conflict_limit: int = 25000,
    max_wall_ms: int = 2500,
) -> Tuple[List[Tuple[int, int]], List[int], int]:
    """Sliding-window `CaDiCaL 2.1.2` peephole minimizer for a verified linear SLP.

    For every contiguous window `[start, start + win)` of `win` gates, extracts the exact live
    boundary masks consumed after `start + win` (including final `targets`), and asks CaDiCaL
    whether those boundary masks can be computed in `win - 1` gates from the prefix wires
    `0 .. n_in + start - 1`. Whenever SAT, splices the shorter replacement, re-verifies 100%,
    and repeats until fixed point or `max_wall_ms` budget.

    Returns `(best_pairs, best_outs, gates_saved)`.
    """
    t0 = time.perf_counter_ns()
    budget_ns = int(max_wall_ms) * 1_000_000
    t_list = [int(t) for t in targets]
    cur_pairs, cur_outs = prune_linear_slp(n_in, t_list, pairs)
    orig_len = len(cur_pairs)
    bit_width = n_in

    improved = True
    while improved and (time.perf_counter_ns() - t0) < budget_ns:
        improved = False
        ng = len(cur_pairs)
        # Compute full wire mask values for current SLP
        vals: List[int] = [1 << i for i in range(n_in)]
        for u, v in cur_pairs:
            vals.append(vals[u] ^ vals[v])

        for win in window_sizes:
            if win < 2 or win > ng:
                continue
            for start in range(ng - win, -1, -1):
                if (time.perf_counter_ns() - t0) >= budget_ns:
                    break
                end = start + win
                # Find wires created in [start, end) that are used by suffix gates [end, ng) or final targets!
                used_wires: Set[int] = set()
                for ow in cur_outs:
                    if n_in + start <= ow < n_in + end:
                        used_wires.add(ow)
                for g2 in range(end, ng):
                    u2, v2 = cur_pairs[g2]
                    if n_in + start <= u2 < n_in + end:
                        used_wires.add(u2)
                    if n_in + start <= v2 < n_in + end:
                        used_wires.add(v2)

                needed_list = sorted(used_wires)
                needed_masks = [vals[w] for w in needed_list]
                prefix_masks = vals[: n_in + start]
                # Skip windows where needed count already equals win (cannot shrink below unique needed!)
                uniq_new = set(m for m in needed_masks if m not in set(prefix_masks))
                if len(uniq_new) >= win:
                    continue

                status, rep_pairs = cadical_solve_linear_subproblem(
                    prefix_masks,
                    needed_masks,
                    k_gates=win - 1,
                    bit_width=bit_width,
                    cadical_exe=cadical_exe,
                    conflict_limit=conflict_limit,
                    timeout_sec=4,
                )
                if status == "SAT" and rep_pairs is not None:
                    # Splice prefix + rep_pairs + remapped suffix!
                    new_vals = list(prefix_masks)
                    for ru, rv in rep_pairs:
                        new_vals.append(new_vals[ru] ^ new_vals[rv])
                    val_to_w: Dict[int, int] = {}
                    for wi, mv in enumerate(new_vals):
                        if mv not in val_to_w:
                            val_to_w[mv] = wi
                    old_to_new: Dict[int, int] = {i: i for i in range(n_in + start)}
                    for ow in needed_list:
                        old_to_new[ow] = val_to_w[vals[ow]]
                    merged_pairs: List[Tuple[int, int]] = list(cur_pairs[:start]) + list(rep_pairs)
                    for g2 in range(end, ng):
                        u2, v2 = cur_pairs[g2]
                        nu2 = old_to_new[u2]
                        nv2 = old_to_new[v2]
                        if nu2 > nv2:
                            nu2, nv2 = nv2, nu2
                        old_to_new[n_in + g2] = n_in + len(merged_pairs)
                        merged_pairs.append((nu2, nv2))
                    if verify_linear_slp(n_in, t_list, merged_pairs) is not None:
                        pruned_p, pruned_o = prune_linear_slp(n_in, t_list, merged_pairs)
                        if len(pruned_p) < len(cur_pairs):
                            cur_pairs = pruned_p
                            cur_outs = pruned_o
                            improved = True
                            break
            if improved:
                break

    return cur_pairs, cur_outs, orig_len - len(cur_pairs)
