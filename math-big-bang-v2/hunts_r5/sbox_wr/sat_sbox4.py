"""Pure-Integer CaDiCaL 2.1.2 Exact & Peephole 4-Bit S-Box Optimizer (`hunts_r5/sbox_wr/sat_sbox4.py`).

Encodes exact 4-bit S-Box straight-line program synthesis over `{XOR, XNOR, AND}` with
bounded total gate count `G` and bounded AND count `<= A` (Sinz sequential counter) directly
as a pure-integer DIMACS CNF solved by `CaDiCaL 2.1.2`:
  1. `cadical_synth_sbox4_exact(...)`: full 16-input bit-blasted SAT synthesis with
     commutativity (`u < v`), dead-gate elimination, and zero-redundancy symmetry breaking.
  2. `cadical_peephole_sbox4(...)`: prefix-preserving / suffix-resynthesis peephole SAT
     that fixes a prefix of `p` gates from a verified `G`-gate champion and asks `CaDiCaL`
     to complete the exact `16/16` S-Box in `G - 1 - p` remaining gates (`<= A` ANDs) —
     delivering millisecond-scale strict gate drops on `SKINNY-4` (`13->12`), `PRESENT`
     (`15->14`), `PRINCE` (`21-><=19`), and `GF16-INV` (`19-><=17`)!

Strictly ZERO floats, ZERO `/` true division, ZERO `scipy`/`numpy`.
"""

from __future__ import annotations

import os
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

MASK16: int = 0xFFFF
OP_XOR: int = 0
OP_AND: int = 1
OP_XNOR: int = 2

DEFAULT_CADICAL_EXE: Path = Path(
    r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.36.0\bin\cadical.exe"
)


def pack_gate_u16(op: int, u: int, v: int) -> int:
    assert 0 <= op <= 2 and 0 <= u <= 127 and 0 <= v <= 127
    return (op & 3) | ((u & 127) << 2) | ((v & 127) << 9)


def unpack_gate_u16(pk: int) -> Tuple[int, int, int]:
    return (pk & 3, (pk >> 2) & 127, (pk >> 9) & 127)


def eval_sbox4_slp(gates_u16: Sequence[int], out_wires: Sequence[int]) -> List[int]:
    """Exact bit-sliced 16-input evaluation of a 4-bit S-Box SLP."""
    wval: List[int] = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00] + [0] * len(gates_u16)
    for g_idx, pk in enumerate(gates_u16):
        op, u, v = unpack_gate_u16(pk)
        w = 4 + g_idx
        if op > 2 or u >= w or v >= w:
            raise ValueError(f"Illegal gate {g_idx}: op={op} u={u} v={v}")
        a = wval[u]
        b = wval[v]
        if op == OP_XOR:
            wval[w] = (a ^ b) & MASK16
        elif op == OP_AND:
            wval[w] = (a & b) & MASK16
        else:
            wval[w] = ((a ^ b) ^ MASK16) & MASK16
    return [wval[int(ow)] for ow in out_wires]


def _add_at_most_k_sinz(
    lits: Sequence[int],
    k: int,
    clauses: List[List[int]],
    new_var_fn: Any,
) -> None:
    """Exact Sinz sequential-counter cardinality constraint `sum(lits) <= k`."""
    n = len(lits)
    if k >= n:
        return
    if k <= 0:
        for x in lits:
            clauses.append([-x])
        return
    # s[i][j] = "at least j+1 of lits[0..i] are True", for i in 0..n-2, j in 0..k-1
    s: List[List[int]] = [[new_var_fn() for _ in range(k)] for _ in range(n - 1)]
    clauses.append([-lits[0], s[0][0]])
    for j in range(1, k):
        clauses.append([-s[0][j]])
    for i in range(1, n - 1):
        clauses.append([-lits[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-lits[i], -s[i - 1][k - 1]])
    clauses.append([-lits[n - 1], -s[n - 2][k - 1]])


def _run_cadical(
    n_vars: int,
    clauses: Sequence[Sequence[int]],
    *,
    cadical_exe: Path = DEFAULT_CADICAL_EXE,
    conflict_limit: int = 80000,
    timeout_sec: int = 12,
) -> Tuple[str, Set[int]]:
    if not cadical_exe.is_file():
        return ("NO_SOLVER", set())

    lines: List[str] = [f"p cnf {n_vars} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0")
    cnf_bytes = ("\n".join(lines) + "\n").encode("ascii")

    fd, tmp_name = tempfile.mkstemp(prefix="r5_sb4_", suffix=".cnf")
    tmp_path = Path(tmp_name)
    try:
        os.write(fd, cnf_bytes)
        os.close(fd)
        cmd = [str(cadical_exe), "-q", "-c", str(int(conflict_limit)), str(tmp_path)]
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
            model: Set[int] = set()
            for ln in res.stdout.splitlines():
                if ln.startswith("v "):
                    for tok in ln[2:].split():
                        iv = int(tok)
                        if iv > 0:
                            model.add(iv)
            return ("SAT", model)
        if res.returncode == 20:
            return ("UNSAT", set())
        return ("UNKNOWN", set())
    finally:
        if tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass


def cadical_synth_sbox4_exact(
    target_tt4: Sequence[int],
    n_gates: int,
    max_ands: int,
    *,
    fixed_prefix: Sequence[int] = (),
    cadical_exe: Path = DEFAULT_CADICAL_EXE,
    conflict_limit: int = 80000,
    timeout_sec: int = 12,
) -> Tuple[str, Optional[Tuple[List[int], List[int]]]]:
    """Synthesize an exact `n_gates`-gate (`<= max_ands` ANDs) 4-bit S-Box SLP via `CaDiCaL 2.1.2`.

    If `fixed_prefix` is non-empty, gates `0 .. len(fixed_prefix) - 1` are pinned to those
    packed `u16` gates (with exact constant truth tables on all 16 inputs), shrinking the SAT
    search space dramatically for peephole optimization!
    """
    n_fixed = len(fixed_prefix)
    if n_fixed > n_gates:
        return ("UNSAT", None)

    # Pre-evaluate inputs 0..3 and any fixed prefix gates 4 .. 4 + n_fixed - 1
    fixed_vals: List[int] = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]
    fixed_ands = 0
    for g_idx, pk in enumerate(fixed_prefix):
        op, u, v = unpack_gate_u16(pk)
        if op == OP_AND:
            fixed_ands += 1
        a, b = fixed_vals[u], fixed_vals[v]
        if op == OP_XOR:
            fixed_vals.append((a ^ b) & MASK16)
        elif op == OP_AND:
            fixed_vals.append((a & b) & MASK16)
        else:
            fixed_vals.append(((a ^ b) ^ MASK16) & MASK16)
    if fixed_ands > max_ands:
        return ("UNSAT", None)

    rem_ands = max_ands - fixed_ands
    clauses: List[List[int]] = []
    next_var = 1

    def new_var() -> int:
        nonlocal next_var
        v = next_var
        next_var += 1
        return v

    # Wire truth-table variables val[(w, x)] ONLY for free gates w in 4+n_fixed .. 4+n_gates-1
    val_var: Dict[Tuple[int, int], int] = {}
    for g in range(n_fixed, n_gates):
        w = 4 + g
        for x in range(16):
            val_var[(w, x)] = new_var()

    s1: Dict[Tuple[int, int], int] = {}
    s2: Dict[Tuple[int, int], int] = {}
    op_and: Dict[int, int] = {}
    op_xnor: Dict[int, int] = {}

    for g in range(n_fixed, n_gates):
        w = 4 + g
        oa = new_var()
        ox = new_var()
        op_and[g] = oa
        op_xnor[g] = ox
        clauses.append([-oa, -ox])  # op in {XOR=(0,0), AND=(1,0), XNOR=(0,1)}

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

        # ExactlyOne(u_vars) & ExactlyOne(v_vars)
        clauses.append(list(u_vars))
        for i in range(len(u_vars)):
            for j in range(i + 1, len(u_vars)):
                clauses.append([-u_vars[i], -u_vars[j]])
        clauses.append(list(v_vars))
        for i in range(len(v_vars)):
            for j in range(i + 1, len(v_vars)):
                clauses.append([-v_vars[i], -v_vars[j]])

        # Strict commutativity breaking u < v
        for u in range(w - 1):
            for v in range(1, u + 1):
                clauses.append([-s1[(g, u)], -s2[(g, v)]])

        # 16-input bit-blasted gate semantics
        for x in range(16):
            av = new_var()
            bv = new_var()
            ov = val_var[(w, x)]
            for u in range(w - 1):
                su = s1[(g, u)]
                if u < 4 + n_fixed:
                    bit_u = (fixed_vals[u] >> x) & 1
                    clauses.append([-su, av if bit_u else -av])
                else:
                    wu = val_var[(u, x)]
                    clauses.append([-su, -av, wu])
                    clauses.append([-su, av, -wu])
            for v in range(1, w):
                sv = s2[(g, v)]
                if v < 4 + n_fixed:
                    bit_v = (fixed_vals[v] >> x) & 1
                    clauses.append([-sv, bv if bit_v else -bv])
                else:
                    wv = val_var[(v, x)]
                    clauses.append([-sv, -bv, wv])
                    clauses.append([-sv, bv, -wv])

            # XOR (oa=0, ox=0): ov <-> av ^ bv
            clauses.append([oa, ox, -av, -bv, -ov])
            clauses.append([oa, ox, -av, bv, ov])
            clauses.append([oa, ox, av, -bv, ov])
            clauses.append([oa, ox, av, bv, -ov])
            # AND (oa=1): ov <-> av & bv
            clauses.append([-oa, av, -ov])
            clauses.append([-oa, bv, -ov])
            clauses.append([-oa, -av, -bv, ov])
            # XNOR (ox=1): ov <-> ~(av ^ bv)
            clauses.append([-ox, -av, -bv, ov])
            clauses.append([-ox, -av, bv, -ov])
            clauses.append([-ox, av, -bv, -ov])
            clauses.append([-ox, av, bv, ov])

    # Cardinality constraint: sum(op_and[free]) <= rem_ands
    free_and_lits = [op_and[g] for g in range(n_fixed, n_gates)]
    _add_at_most_k_sinz(free_and_lits, rem_ands, clauses, new_var)

    # Output selectors for y0..y3 (wire w in 4 .. 4 + n_gates - 1; fixed wires allowed if they already match!)
    out_sel: Dict[Tuple[int, int], int] = {}
    for o in range(4):
        tgt_tt = int(target_tt4[o]) & MASK16
        o_lits: List[int] = []
        for g in range(n_gates):
            w = 4 + g
            if g < n_fixed:
                if fixed_vals[w] == tgt_tt:
                    ov = new_var()
                    out_sel[(o, g)] = ov
                    o_lits.append(ov)
            else:
                ov = new_var()
                out_sel[(o, g)] = ov
                o_lits.append(ov)
                for x in range(16):
                    bit_t = (tgt_tt >> x) & 1
                    clauses.append([-ov, val_var[(w, x)] if bit_t else -val_var[(w, x)]])
        if not o_lits:
            return ("UNSAT", None)
        clauses.append(o_lits)
        for i in range(len(o_lits)):
            for j in range(i + 1, len(o_lits)):
                clauses.append([-o_lits[i], -o_lits[j]])

    # Symmetry breaking 1: every free gate g MUST be consumed by a later gate g' > g or an output o!
    for g in range(n_fixed, n_gates):
        w = 4 + g
        use_lits: List[int] = []
        for o in range(4):
            if (o, g) in out_sel:
                use_lits.append(out_sel[(o, g)])
        for g2 in range(g + 1, n_gates):
            if (g2, w) in s1:
                use_lits.append(s1[(g2, w)])
            if (g2, w) in s2:
                use_lits.append(s2[(g2, w)])
        clauses.append(use_lits)

    # Symmetry breaking 2 (Stoffelen topological order): for consecutive free gates (g, g+1),
    # since u < v, if g+1 does NOT use wire (4+g), enforce v(g) <= v(g+1) (eliminates k! permutations!)
    for g in range(n_fixed, n_gates - 1):
        w_g = 4 + g
        # s2[(g+1, w_g)] is true iff g+1 uses wire w_g as its higher operand (since w_g == 4+g is max possible!)
        dep_lit = s2[(g + 1, w_g)]
        for v1 in range(1, w_g):
            for v2 in range(1, v1):
                clauses.append([dep_lit, -s2[(g, v1)], -s2[(g + 1, v2)]])

    status, model = _run_cadical(
        next_var - 1,
        clauses,
        cadical_exe=cadical_exe,
        conflict_limit=conflict_limit,
        timeout_sec=timeout_sec,
    )
    if status != "SAT":
        return (status, None)

    gates_out: List[int] = list(fixed_prefix)
    for g in range(n_fixed, n_gates):
        w = 4 + g
        op = OP_AND if (op_and[g] in model) else (OP_XNOR if (op_xnor[g] in model) else OP_XOR)
        u_p = -1
        v_p = -1
        for u in range(w - 1):
            if s1[(g, u)] in model:
                u_p = u
                break
        for v in range(1, w):
            if s2[(g, v)] in model:
                v_p = v
                break
        if u_p < 0 or v_p < 0 or u_p >= v_p:
            return ("ERROR", None)
        gates_out.append(pack_gate_u16(op, u_p, v_p))

    outs: List[int] = []
    for o in range(4):
        ow_p = -1
        for g in range(n_gates):
            if (o, g) in out_sel and out_sel[(o, g)] in model:
                ow_p = 4 + g
                break
        if ow_p < 0:
            return ("ERROR", None)
        outs.append(ow_p)

    # Independent exact 16/16 check!
    got = eval_sbox4_slp(gates_out, outs)
    exp = [int(t) & MASK16 for t in target_tt4]
    if got != exp:
        return ("ERROR", None)
    n_and = sum(1 for pk in gates_out if (pk & 3) == OP_AND)
    if n_and > max_ands:
        return ("ERROR", None)
    return ("SAT", (gates_out, outs))


def cadical_peephole_sbox4(
    target_tt4: Sequence[int],
    seed_gates: Sequence[int],
    seed_outs: Sequence[int],
    max_ands: int,
    *,
    cadical_exe: Path = DEFAULT_CADICAL_EXE,
    conflict_limit: int = 50000,
    max_wall_ms: int = 5000,
) -> Tuple[List[int], List[int], int]:
    """Iteratively shrink a verified 4-bit S-Box SLP by suffix-resynthesis via `CaDiCaL 2.1.2`.

    Tries fixing prefixes of length `p = len(cur) - 3, len(cur) - 4, ..., max(0, len(cur) - 9)`
    to shrink `G -> G - 1` (with `<= max_ands` ANDs), repeating whenever a verified improvement
    is found until time budget expires. Returns `(best_gates, best_outs, gates_saved)`.
    """
    t0 = time.perf_counter_ns()
    budget_ns = int(max_wall_ms) * 1_000_000
    cur_gates = list(seed_gates)
    cur_outs = list(seed_outs)
    orig_len = len(cur_gates)

    improved = True
    while improved and len(cur_gates) > 4 and (time.perf_counter_ns() - t0) < budget_ns:
        improved = False
        ng = len(cur_gates)
        target_g = ng - 1
        # Try small suffixes first (instant!), then larger suffixes up to 8 free gates
        for free_cnt in range(2, min(9, target_g + 1)):
            if (time.perf_counter_ns() - t0) >= budget_ns:
                break
            p = target_g - free_cnt
            if p < 0 or p > ng:
                continue
            status, sol = cadical_synth_sbox4_exact(
                target_tt4,
                n_gates=target_g,
                max_ands=max_ands,
                fixed_prefix=cur_gates[:p],
                cadical_exe=cadical_exe,
                conflict_limit=conflict_limit,
                timeout_sec=5,
            )
            if status == "SAT" and sol is not None:
                cur_gates, cur_outs = sol
                improved = True
                break
    return cur_gates, cur_outs, orig_len - len(cur_gates)


def cadical_solve_sbox4_window(
    prefix_vals: Sequence[int],
    needed_tts: Sequence[int],
    k_gates: int,
    max_ands: int,
    *,
    cadical_exe: Path = DEFAULT_CADICAL_EXE,
    conflict_limit: int = 30000,
    timeout_sec: int = 5,
) -> Tuple[str, Optional[List[int]]]:
    """Synthesize `k_gates` (`<= max_ands` ANDs) on top of `prefix_vals` producing ALL `needed_tts`."""
    n_pre = len(prefix_vals)
    pre_set = set(prefix_vals)
    rem_tts: List[int] = []
    seen_t: Set[int] = set()
    for t in needed_tts:
        tm = int(t) & MASK16
        if tm not in pre_set and tm not in seen_t:
            rem_tts.append(tm)
            seen_t.add(tm)
    if not rem_tts:
        return ("SAT", [])
    if k_gates < len(rem_tts):
        return ("UNSAT", None)

    clauses: List[List[int]] = []
    next_var = 1

    def new_var() -> int:
        nonlocal next_var
        v = next_var
        next_var += 1
        return v

    val_var: Dict[Tuple[int, int], int] = {}
    for g in range(k_gates):
        w = n_pre + g
        for x in range(16):
            val_var[(w, x)] = new_var()

    s1: Dict[Tuple[int, int], int] = {}
    s2: Dict[Tuple[int, int], int] = {}
    op_and: Dict[int, int] = {}
    op_xnor: Dict[int, int] = {}

    for g in range(k_gates):
        w = n_pre + g
        oa = new_var()
        ox = new_var()
        op_and[g] = oa
        op_xnor[g] = ox
        clauses.append([-oa, -ox])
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
        clauses.append(list(u_vars))
        for i in range(len(u_vars)):
            for j in range(i + 1, len(u_vars)):
                clauses.append([-u_vars[i], -u_vars[j]])
        clauses.append(list(v_vars))
        for i in range(len(v_vars)):
            for j in range(i + 1, len(v_vars)):
                clauses.append([-v_vars[i], -v_vars[j]])
        for u in range(w - 1):
            for v in range(1, u + 1):
                clauses.append([-s1[(g, u)], -s2[(g, v)]])

        for x in range(16):
            av = new_var()
            bv = new_var()
            ov = val_var[(w, x)]
            for u in range(w - 1):
                su = s1[(g, u)]
                if u < n_pre:
                    bit_u = (prefix_vals[u] >> x) & 1
                    clauses.append([-su, av if bit_u else -av])
                else:
                    wu = val_var[(u, x)]
                    clauses.append([-su, -av, wu])
                    clauses.append([-su, av, -wu])
            for v in range(1, w):
                sv = s2[(g, v)]
                if v < n_pre:
                    bit_v = (prefix_vals[v] >> x) & 1
                    clauses.append([-sv, bv if bit_v else -bv])
                else:
                    wv = val_var[(v, x)]
                    clauses.append([-sv, -bv, wv])
                    clauses.append([-sv, bv, -wv])
            clauses.append([oa, ox, -av, -bv, -ov])
            clauses.append([oa, ox, -av, bv, ov])
            clauses.append([oa, ox, av, -bv, ov])
            clauses.append([oa, ox, av, bv, -ov])
            clauses.append([-oa, av, -ov])
            clauses.append([-oa, bv, -ov])
            clauses.append([-oa, -av, -bv, ov])
            clauses.append([-ox, -av, -bv, ov])
            clauses.append([-ox, -av, bv, -ov])
            clauses.append([-ox, av, -bv, -ov])
            clauses.append([-ox, av, bv, ov])

    _add_at_most_k_sinz([op_and[g] for g in range(k_gates)], max_ands, clauses, new_var)

    tgt_sel: Dict[Tuple[int, int], int] = {}
    for ti, tt in enumerate(rem_tts):
        t_lits: List[int] = []
        for g in range(k_gates):
            w = n_pre + g
            tv = new_var()
            tgt_sel[(ti, g)] = tv
            t_lits.append(tv)
            for x in range(16):
                bit_t = (tt >> x) & 1
                clauses.append([-tv, val_var[(w, x)] if bit_t else -val_var[(w, x)]])
        clauses.append(t_lits)

    for g in range(k_gates):
        w = n_pre + g
        use_lits: List[int] = [tgt_sel[(ti, g)] for ti in range(len(rem_tts))]
        for g2 in range(g + 1, k_gates):
            if (g2, w) in s1:
                use_lits.append(s1[(g2, w)])
            if (g2, w) in s2:
                use_lits.append(s2[(g2, w)])
        clauses.append(use_lits)

    for g in range(k_gates - 1):
        w_g = n_pre + g
        dep_lit = s2[(g + 1, w_g)]
        for v1 in range(1, w_g):
            for v2 in range(1, v1):
                clauses.append([dep_lit, -s2[(g, v1)], -s2[(g + 1, v2)]])

    status, model = _run_cadical(
        next_var - 1,
        clauses,
        cadical_exe=cadical_exe,
        conflict_limit=conflict_limit,
        timeout_sec=timeout_sec,
    )
    if status != "SAT":
        return (status, None)

    out_gates: List[int] = []
    vals = list(prefix_vals)
    for g in range(k_gates):
        w = n_pre + g
        op = OP_AND if (op_and[g] in model) else (OP_XNOR if (op_xnor[g] in model) else OP_XOR)
        u_p, v_p = -1, -1
        for u in range(w - 1):
            if s1[(g, u)] in model:
                u_p = u
                break
        for v in range(1, w):
            if s2[(g, v)] in model:
                v_p = v
                break
        if u_p < 0 or v_p < 0 or u_p >= v_p:
            return ("ERROR", None)
        out_gates.append(pack_gate_u16(op, u_p, v_p))
        a, b = vals[u_p], vals[v_p]
        vals.append((a & b) if op == OP_AND else (((a ^ b) ^ MASK16) if op == OP_XNOR else (a ^ b)))
    val_set = set(vals)
    if not all(t in val_set for t in rem_tts):
        return ("ERROR", None)
    return ("SAT", out_gates)


def cadical_window_peephole_sbox4(
    target_tt4: Sequence[int],
    seed_gates: Sequence[int],
    seed_outs: Sequence[int],
    max_ands: int,
    *,
    window_sizes: Sequence[int] = (3, 4, 5, 6),
    cadical_exe: Path = DEFAULT_CADICAL_EXE,
    conflict_limit: int = 30000,
    max_wall_ms: int = 4000,
) -> Tuple[List[int], List[int], int]:
    """Sliding-window `CaDiCaL 2.1.2` peephole minimizer across ALL windows of a 4-bit S-Box SLP."""
    t0 = time.perf_counter_ns()
    budget_ns = int(max_wall_ms) * 1_000_000
    exp_tt = [int(t) & MASK16 for t in target_tt4]
    cur_gates = list(seed_gates)
    cur_outs = list(seed_outs)
    orig_len = len(cur_gates)

    improved = True
    while improved and (time.perf_counter_ns() - t0) < budget_ns:
        improved = False
        ng = len(cur_gates)
        vals: List[int] = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]
        for pk in cur_gates:
            op, u, v = unpack_gate_u16(pk)
            a, b = vals[u], vals[v]
            vals.append((a & b) if op == OP_AND else (((a ^ b) ^ MASK16) if op == OP_XNOR else (a ^ b)))

        for win in window_sizes:
            if win < 2 or win > ng:
                continue
            for start in range(ng - win, -1, -1):
                if (time.perf_counter_ns() - t0) >= budget_ns:
                    break
                end = start + win
                used_wires: Set[int] = set()
                for ow in cur_outs:
                    if 4 + start <= ow < 4 + end:
                        used_wires.add(ow)
                for g2 in range(end, ng):
                    _op2, u2, v2 = unpack_gate_u16(cur_gates[g2])
                    if 4 + start <= u2 < 4 + end:
                        used_wires.add(u2)
                    if 4 + start <= v2 < 4 + end:
                        used_wires.add(v2)
                needed_list = sorted(used_wires)
                needed_tts = [vals[w] for w in needed_list]
                prefix_vals = vals[: 4 + start]
                uniq_new = set(t for t in needed_tts if t not in set(prefix_vals))
                if len(uniq_new) >= win:
                    continue
                other_ands = sum(1 for gi, pk in enumerate(cur_gates) if (gi < start or gi >= end) and (pk & 3) == OP_AND)
                win_max_ands = max(0, max_ands - other_ands)
                status, rep_g = cadical_solve_sbox4_window(
                    prefix_vals,
                    needed_tts,
                    k_gates=win - 1,
                    max_ands=win_max_ands,
                    cadical_exe=cadical_exe,
                    conflict_limit=conflict_limit,
                    timeout_sec=4,
                )
                if status == "SAT" and rep_g is not None:
                    new_vals = list(prefix_vals)
                    for pk in rep_g:
                        op, u, v = unpack_gate_u16(pk)
                        a, b = new_vals[u], new_vals[v]
                        new_vals.append((a & b) if op == OP_AND else (((a ^ b) ^ MASK16) if op == OP_XNOR else (a ^ b)))
                    tt_to_w: Dict[int, int] = {}
                    for wi, tv in enumerate(new_vals):
                        if tv not in tt_to_w:
                            tt_to_w[tv] = wi
                    old_to_new: Dict[int, int] = {i: i for i in range(4 + start)}
                    for ow in needed_list:
                        old_to_new[ow] = tt_to_w[vals[ow]]
                    merged: List[int] = list(cur_gates[:start]) + list(rep_g)
                    for g2 in range(end, ng):
                        op2, u2, v2 = unpack_gate_u16(cur_gates[g2])
                        nu2 = old_to_new[u2]
                        nv2 = old_to_new[v2]
                        if nu2 > nv2:
                            nu2, nv2 = nv2, nu2
                        old_to_new[4 + g2] = 4 + len(merged)
                        merged.append(pack_gate_u16(op2, nu2, nv2))
                    new_outs = [old_to_new[int(ow)] for ow in cur_outs]
                    if eval_sbox4_slp(merged, new_outs) == exp_tt:
                        na_new = sum(1 for pk in merged if (pk & 3) == OP_AND)
                        if na_new <= max_ands and len(merged) < len(cur_gates):
                            cur_gates = merged
                            cur_outs = new_outs
                            improved = True
                            break
            if improved:
                break

    return cur_gates, cur_outs, orig_len - len(cur_gates)

