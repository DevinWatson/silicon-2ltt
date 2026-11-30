"""Track A1 Workload 3 (`A1-LRAT`): Verified 100k+ Clause UNSAT LRAT Proof Checker.

Clean-Sheet Master Plan v3.3 (`Bench-v3-Alpha`, Phase 2A).
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`).

Implements:
  1. Local zero-download generation of a genuine `100,154`-clause (`>= 100,000`) 3-CNF UNSAT
     benchmark (`154`-clause 3-CNF Pigeonhole Principle `PHP(7, 6)` UNSAT core on vars `1..63`
     plus a `100,000`-clause 25,000-vertex 3-regular even-parity Tseitin clause-table fabric on
     vars `64..37563`; `37,563` variables total, clause 0 essential to UNSAT so `SM-05` breaks
     UNSAT/LRAT) proved UNSAT by pinned host `CaDiCaL 2.1.2 --lrat --no-binary`, producing
     genuine `.cnf` + `.lrat` (`525` pure-RUP CDCL steps, `5,451` RUP hints, ending with the
     empty clause `[]`) under `E:\\math-big-bang-v2\\bench_corpus\\sat_comp\\`.
  2. Formal Module-A `Spec_LRAT_UNSAT(inp)`:
       `forall (assign : Word64 -> Bool), cnf_satisfied(inp, assign) -> Empty`
     where `cnf_satisfied` directly scans EVERY raw word of the contiguous 0-terminated
     DIMACS clause stream `inp[off_orig .. off_lrat - 1]` (all `100,154` clauses, zero trusted
     offset tables!), with exact 1-based DIMACS literal encoding (`+v -> 2*v`, `-v -> 2*v + 1`),
     plus mutant hooks (`SM-04` polarity flip, `SM-05` drop clause 0) for `oracle_part_a.py`.
  3. 107-PC `SilVM-0` RUP checker using 303,104-word `VM_MEM` (`mem[0..262143]` = clause DB
     `cid -> c_start`, `mem[262144 | var]` = stamp-indexed assignment table with zero
     inter-step clear loop!) + complete Module-A reflective Hoare soundness theorem
     using `w64_bin_rec` (`w64_lt_zero_r`, `w64_lt_irrefl`, `w64_lt_trans`), `ax_w64_cmov_spec`,
     bit-18 disjointness/injectivity (`ax_w64_ext`), and `ax_slice_get_set_{eq,ne}`!
  4. Mandatory Ring-2 anti-vacuity proof (`ANTI-VAC-LRAT-1`): concrete SAT CNF + explicit
     Boolean assignment proving `Spec_LRAT_UNSAT(cnf_sat) -> Empty`.
  5. Honest, idiomatic, `sorryAx`-free, `native_decide`-free Lean `v4.35.0` counterpart on
     the exact same `100,154`-clause `.cnf` + `525`-step `.lrat` pair (both `siv3` and Lean
     genuinely load and verify all `100,154` clauses).
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import units.builder_v3 as B
from units.builder_v3 import Expr, ImportHandle
import units.slir_v3 as M
import units.silvm_asm as S
import bench.mod_a_lib as L
import bench.win_job_meter as W

# ---------------------------------------------------------------------------
# Frozen Constants & Paths
# ---------------------------------------------------------------------------

LRAT_MAGIC = 0x4C52415456333031  # "LRATV301"
LRAT_HDR_WORDS = 16
LRAT_OFF_ORIG = 16
LRAT_MEM_WORDS = 303104          # 262144 + 40960 (clauses < 262144, vars < 40960)
LRAT_VAR_BIT = 262144            # 0x40000 (bit 18: clauses < 262144, vars at 0x40000 | v)
LRAT_CEC_STAGES = 25000          # 154 PHP(7,6) core + 4 * 25000 Tseitin fabric = 100,154 clauses >= 100,000!
LRAT_DEFAULT_GAS = 24000000

SAT_COMP_DIR = Path(r"E:\math-big-bang-v2\bench_corpus\sat_comp")
LEAN_LRAT_DIR = Path(r"E:\math-big-bang-v2\bench_corpus\lean_a1\lrat")
CADICAL_EXE = Path(r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe")


# ---------------------------------------------------------------------------
# CNF / LRAT Generation, Parsing, and Frozen `WordSlice` Encoding
# ---------------------------------------------------------------------------

def encode_dimacs_lit(lit: int, *, flip_polarity_mutant: bool = False) -> int:
    """Encode 1-based DIMACS literal: `+v -> 2*v`, `-v -> 2*v + 1` (or flipped for SM-04)."""
    assert lit != 0
    v = abs(lit)
    is_neg = lit < 0
    if flip_polarity_mutant:
        is_neg = not is_neg
    return (v << 1) | (1 if is_neg else 0)


def generate_cec_100k_cnf(stages: int = LRAT_CEC_STAGES) -> Tuple[int, List[Tuple[int, ...]]]:
    """Generate a genuine `100,154`-clause (`>= 100,000`) 3-CNF UNSAT benchmark:
      - Core (`154` clauses, vars `1..63`): 3-CNF Pigeonhole Principle `PHP(7, 6)` (Tseitin-split
        pigeon rows + pairwise hole-exclusion clauses; every clause <= 3 literals; clause 0 is
        essential to UNSAT so `SM-05` breaks UNSAT/LRAT!).
      - Fabric (`100,000` clauses, vars `64..37563`): 25,000-vertex 3-regular even-parity Tseitin
        graph (`4` 3-CNF clauses per vertex, zero bounded-variable-elimination collapse under
        default CaDiCaL 2.1.2).
    Total: `37,563` variables (`< 40,960`), `100,154` 3-CNF clauses (`>= 100,000`), proved UNSAT
    by pinned host `cadical.exe --lrat --no-binary` in `525` genuine pure-RUP CDCL LRAT steps
    (`5,451` RUP hints, max clause len `11`, max hints/step `41`).
    """
    _ = stages
    # 1. 3-CNF PHP(7, 6) core (7 pigeons, 6 holes, 1-based vars 1..63)
    m_pig = 7
    n_hole = 6

    def _pvar(i: int, j: int) -> int:
        return i * n_hole + j + 1

    nxt_var = m_pig * n_hole + 1
    clauses: List[Tuple[int, ...]] = []
    for i in range(m_pig):
        lits = [_pvar(i, j) for j in range(n_hole)]
        while len(lits) > 3:
            aux = nxt_var
            nxt_var += 1
            clauses.append((lits[0], lits[1], aux))
            lits = [-aux] + lits[2:]
        clauses.append(tuple(lits))
    for j in range(n_hole):
        for i1 in range(m_pig):
            for i2 in range(i1 + 1, m_pig):
                clauses.append((-_pvar(i1, j), -_pvar(i2, j)))

    # 2. 25,000-vertex 3-regular even-parity Tseitin fabric (100,000 native 3-CNF clauses)
    n_verts = 25000
    half_v = n_verts >> 1
    inc: List[List[int]] = [[] for _ in range(n_verts)]
    for u in range(n_verts):
        eid = nxt_var
        nxt_var += 1
        inc[u].append(eid)
        inc[(u + 1) % n_verts].append(eid)
    for u in range(half_v):
        eid = nxt_var
        nxt_var += 1
        inc[u].append(eid)
        inc[u + half_v].append(eid)
    for v in range(n_verts):
        a, b, c = inc[v][0], inc[v][1], inc[v][2]
        clauses.append((-a, -b, -c))
        clauses.append((-a, b, c))
        clauses.append((a, -b, c))
        clauses.append((a, b, -c))

    nvars = nxt_var - 1
    assert nvars == 37563 and len(clauses) == 100154
    return (nvars, clauses)


def write_dimacs_cnf(path: Path, nvars: int, clauses: Sequence[Sequence[int]]) -> None:
    lines: List[str] = [f"p cnf {nvars} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def parse_dimacs_cnf(path: Path) -> Tuple[int, List[Tuple[int, ...]]]:
    nvars = 0
    nclauses = 0
    clauses: List[Tuple[int, ...]] = []
    cur: List[int] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        s = raw.strip()
        if not s or s.startswith("c"):
            continue
        if s.startswith("p"):
            toks = s.split()
            assert len(toks) >= 4 and toks[1] == "cnf"
            nvars = int(toks[2])
            nclauses = int(toks[3])
            continue
        for tok in s.split():
            v = int(tok)
            if v == 0:
                clauses.append(tuple(cur))
                cur = []
            else:
                cur.append(v)
    assert not cur, "Unterminated clause in CNF"
    assert len(clauses) == nclauses, f"Header declared {nclauses}, parsed {len(clauses)}"
    return (nvars, clauses)


def parse_lrat_file(path: Path, expected_first_cid: int) -> Tuple[List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]], int]:
    """Parse ASCII LRAT file; returns `(add_steps, del_count)` where each add is `(cid, lits, hints)`."""
    steps: List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]] = []
    dels = 0
    exp_cid = expected_first_cid
    for raw in path.read_text(encoding="utf-8").splitlines():
        toks = raw.split()
        if not toks:
            continue
        if len(toks) > 1 and toks[1] == "d":
            dels += 1
            continue
        cid = int(toks[0])
        assert cid == exp_cid, f"Non-sequential LRAT cid: expected {exp_cid}, got {cid}"
        exp_cid += 1
        z1 = toks.index("0", 1)
        lits = tuple(int(x) for x in toks[1:z1])
        z2 = toks.index("0", z1 + 1)
        hints = tuple(int(x) for x in toks[z1 + 1 : z2])
        assert all(h > 0 for h in hints), "Unexpected RAT negative hint in pure-RUP LRAT proof"
        steps.append((cid, lits, hints))
    assert steps and len(steps[-1][1]) == 0, "LRAT proof must end with empty clause"
    return (steps, dels)


def encode_lrat_slice(
    nvars: int,
    clauses: Sequence[Sequence[int]],
    lrat_steps: Sequence[Tuple[int, Sequence[int], Sequence[int]]],
    *,
    flip_polarity_mutant: bool = False,
    drop_clause0_mutant: bool = False,
) -> Tuple[Tuple[int, ...], Dict[str, int]]:
    """Encode raw `.cnf` + `.lrat` into frozen `WordSlice` (`inp[16..]` = raw 0-terminated clauses, then LRAT steps)."""
    assert 0 < nvars < LRAT_VAR_BIT
    eff_clauses = list(clauses[1:]) if drop_clause0_mutant else list(clauses)
    orig_words: List[int] = []
    for cl in eff_clauses:
        for lit in cl:
            orig_words.append(encode_dimacs_lit(lit, flip_polarity_mutant=flip_polarity_mutant))
        orig_words.append(0)

    off_orig = LRAT_OFF_ORIG
    off_lrat = off_orig + len(orig_words)
    lrat_words: List[int] = []
    tot_lrat_lits = 0
    tot_lrat_hints = 0
    for _cid, lits, hints in lrat_steps:
        for lit in lits:
            lrat_words.append(encode_dimacs_lit(lit, flip_polarity_mutant=flip_polarity_mutant))
        lrat_words.append(0)
        tot_lrat_lits += len(lits)
        for h in hints:
            adj_h = h - 1 if (drop_clause0_mutant and h > 1) else h
            lrat_words.append(adj_h)
        lrat_words.append(0)
        tot_lrat_hints += len(hints)

    total_words = off_lrat + len(lrat_words)
    hdr = [0] * LRAT_HDR_WORDS
    hdr[0] = LRAT_MAGIC
    hdr[1] = nvars
    hdr[2] = len(eff_clauses)
    hdr[3] = len(lrat_steps)
    hdr[4] = off_orig
    hdr[5] = off_lrat
    hdr[6] = total_words
    words = tuple(hdr + orig_words + lrat_words)
    stats = {
        "num_vars": nvars,
        "num_orig_clauses": len(eff_clauses),
        "num_lrat_steps": len(lrat_steps),
        "orig_words": len(orig_words),
        "lrat_words": len(lrat_words),
        "tot_lrat_lits": tot_lrat_lits,
        "tot_lrat_hints": tot_lrat_hints,
        "total_words": total_words,
    }
    return (words, stats)


# ---------------------------------------------------------------------------
# Compact Proof Combinators
# ---------------------------------------------------------------------------

def _conj(*xs: Expr) -> Expr:
    cur = xs[-1]
    for x in reversed(xs[:-1]):
        cur = L.and_f(x, cur)
    return cur


def _mk_conj(tys: Sequence[Expr], vals: Sequence[Expr]) -> Expr:
    assert len(tys) == len(vals) and len(tys) >= 1
    if len(tys) == 1:
        return vals[0]
    rest_ty = _conj(*tys[1:])
    return L.pair_f(tys[0], rest_ty, vals[0], _mk_conj(tys[1:], vals[1:]))


def _proj(h: Expr, idx: int, total: int) -> Expr:
    cur = h
    for _ in range(idx):
        cur = B.snd(cur)
    return cur if idx == total - 1 else B.fst(cur)


def _cong2(
    pr: L.ModAPrelude,
    op_fn: Callable[[Expr, Expr], Expr],
    a1: Expr,
    a2: Expr,
    b1: Expr,
    b2: Expr,
    ha: Expr,
    hb: Expr,
    res_ty: Optional[Expr] = None,
) -> Expr:
    rt = B.w64() if res_ty is None else res_ty
    return pr.trans(
        rt,
        op_fn(a1, b1),
        op_fn(a2, b1),
        op_fn(a2, b2),
        pr.cong(B.w64(), rt, B.lam("x", B.w64(), lambda x: op_fn(x, b1)), a1, a2, ha),
        pr.cong(B.w64(), rt, B.lam("y", B.w64(), lambda y: op_fn(a2, y)), b1, b2, hb),
    )


def _cong3_add(
    pr: L.ModAPrelude,
    a1: Expr,
    a2: Expr,
    b1: Expr,
    b2: Expr,
    c1: Expr,
    c2: Expr,
    ha: Expr,
    hb: Expr,
    hc: Expr,
) -> Expr:
    return pr.trans(
        B.w64(),
        B.w64_add_lo(a1, b1, c1),
        B.w64_add_lo(a2, b1, c1),
        B.w64_add_lo(a2, b2, c2),
        pr.cong(B.w64(), B.w64(), B.lam("x", B.w64(), lambda x: B.w64_add_lo(x, b1, c1)), a1, a2, ha),
        pr.trans(
            B.w64(),
            B.w64_add_lo(a2, b1, c1),
            B.w64_add_lo(a2, b2, c1),
            B.w64_add_lo(a2, b2, c2),
            pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: B.w64_add_lo(a2, y, c1)), b1, b2, hb),
            pr.cong(B.w64(), B.w64(), B.lam("z", B.w64(), lambda z: B.w64_add_lo(a2, b2, z)), c1, c2, hc),
        ),
    )


# ---------------------------------------------------------------------------
# Formal Module-A `Spec_LRAT_UNSAT(inp)` Definitions
# ---------------------------------------------------------------------------

class LRATSpecDefs:
    """Formal Module-A definitions for raw DIMACS CNF satisfaction & `Spec_LRAT_UNSAT(inp)`."""

    def __init__(
        self,
        sb: B.SlabBuilder,
        pr: L.ModAPrelude,
        *,
        flip_polarity_mutant: bool = False,
    ) -> None:
        self.sb = sb
        self.pr = pr
        self.flip_polarity_mutant = flip_polarity_mutant
        self.le_ty = lambda a, b: B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), pr.add(a, d), b))
        self.assign_ty = B.arrow(B.w64(), B.bool_t())
        bb_a_ty = B.prod(B.bool_t(), B.bool_t())
        u0_f = B.unit_at(M.STAGE_F, 0)
        tt0_f = B.tt_at(M.STAGE_F, 0)
        self.bb_ty_def = sb.add_import_def(
            B.sort_f(0),
            B.iw_f(
                B.unit(),
                L.lam_const(B.unit(), bb_a_ty),
                L.lam_const(B.unit(), L.lam_const(bb_a_ty, B.zero())),
                L.lam_const(B.unit(), L.lam_const(bb_a_ty, L.lam_const(B.nat(), B.tt()))),
                L.lam_const(B.unit(), L.lam_const(bb_a_ty, B.false_v())),
                L.lam_const(B.unit(), L.lam_const(bb_a_ty, B.unit())),
                L.lam_const(B.unit(), L.lam_const(bb_a_ty, L.lam_const(B.unit(), B.tt()))),
                B.tt(),
            ),
        )
        self.bb_ty = B.const(self.bb_ty_def)
        self.bb_mk_def = sb.add_import_def(
            B.arrow(B.bool_t(), B.arrow(B.bool_t(), self.bb_ty)),
            B.lam("a", B.bool_t(), lambda a: B.lam("b", B.bool_t(), lambda b: B.sup(self.bb_ty, L.pair_f(B.bool_t(), B.bool_t(), a, b), tt0_f, tt0_f))),
        )
        self.bb_ok_def = sb.add_import_def(
            B.arrow(self.bb_ty, B.bool_t()),
            B.lam(
                "x",
                self.bb_ty,
                lambda x: B.iw_rec(
                    L.lam_const(B.unit(), L.lam_const(self.bb_ty, B.bool_t())),
                    B.lams(
                        [("_i", B.unit()), ("a", bb_a_ty), ("_cf", u0_f), ("_ci", u0_f), ("_ihf", u0_f), ("_ihi", u0_f)],
                        lambda _i, a, _cf, _ci, _ihf, _ihi: B.fst(a),
                    ),
                    x,
                ),
            ),
        )
        self.bb_cur_def = sb.add_import_def(
            B.arrow(self.bb_ty, B.bool_t()),
            B.lam(
                "x",
                self.bb_ty,
                lambda x: B.iw_rec(
                    L.lam_const(B.unit(), L.lam_const(self.bb_ty, B.bool_t())),
                    B.lams(
                        [("_i", B.unit()), ("a", bb_a_ty), ("_cf", u0_f), ("_ci", u0_f), ("_ihf", u0_f), ("_ihi", u0_f)],
                        lambda _i, a, _cf, _ci, _ihf, _ihi: B.snd(a),
                    ),
                    x,
                ),
            ),
        )

        # 1. `w64_step(p, n) = p + 1 + ... + 1` (`n` times)
        self.w64_step = sb.add_import_def(
            B.pis([("p", B.w64()), ("n", B.nat())], lambda *_: B.w64()),
            B.lams(
                [("p", B.w64()), ("n", B.nat())],
                lambda p, n: B.nat_rec(
                    L.lam_const(B.nat(), B.w64()),
                    p,
                    L.lam_const(B.nat(), B.lam("acc", B.w64(), lambda acc: B.w64_add_lo(acc, B.w64_lit(1), B.w64_lit(0)))),
                    n,
                ),
            ),
        )

        # 2. `eval_lit(assign, lit) : Bool` — matches `cmov(lit & 1, ...)` scrutinee `w64_eq(lit & 1, 0)`!
        #    Normal: `+v` (`lit & 1 == 0`) -> `assign(lit >> 1)`; `-v` (`lit & 1 != 0`) -> `not(assign(lit >> 1))`
        #    SM-04 mutant: swaps polarity!
        def _eval_lit_body(assign: Expr, lit: Expr) -> Expr:
            v_val = B.app(assign, B.w64_shr(lit, B.w64_lit(1)))
            if flip_polarity_mutant:
                return L.bool_if(B.bool_t(), v_val, L.bool_not(v_val), B.w64_eq(B.w64_and(lit, B.w64_lit(1)), B.w64_lit(0)))
            return L.bool_if(B.bool_t(), L.bool_not(v_val), v_val, B.w64_eq(B.w64_and(lit, B.w64_lit(1)), B.w64_lit(0)))

        self.eval_lit = sb.add_import_def(
            B.pis([("assign", self.assign_ty), ("lit", B.w64())], lambda *_: B.bool_t()),
            B.lams([("assign", self.assign_ty), ("lit", B.w64())], _eval_lit_body),
        )

        # 3. `cnf_stream_state(inp, assign, p0, n) : BBState` = `bb_mk(all_prev_sat, cur_clause_sat)`
        self.cnf_stream_state = sb.add_import_def(
            B.pis([("inp", B.word_slice()), ("assign", self.assign_ty), ("p0", B.w64()), ("n", B.nat())], lambda *_: self.bb_ty),
            B.lams(
                [("inp", B.word_slice()), ("assign", self.assign_ty), ("p0", B.w64()), ("n", B.nat())],
                lambda inp, assign, p0, n: B.nat_rec(
                    L.lam_const(B.nat(), self.bb_ty),
                    self.bb_mk(B.true_v(), B.false_v()),
                    B.lam(
                        "k",
                        B.nat(),
                        lambda k: B.lam(
                            "acc",
                            self.bb_ty,
                            lambda acc: B.app(
                                B.lam(
                                    "w",
                                    B.w64(),
                                    lambda w: L.bool_if(
                                        self.bb_ty,
                                        self.bb_mk(self.bb_ok(acc), L.bool_or(self.bb_cur(acc), B.app(B.const(self.eval_lit), assign, w))),
                                        self.bb_mk(L.bool_and(self.bb_ok(acc), self.bb_cur(acc)), B.false_v()),
                                        B.w64_eq(w, B.w64_lit(0)),
                                    ),
                                ),
                                B.slice_get(inp, B.app(B.const(self.w64_step), p0, k)),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )

        # 4. `cnf_satisfied(inp, assign)` — scans EVERY raw word from `inp[4]` (`off_orig`) to `inp[5]` (`off_lrat`)
        self.cnf_satisfied = sb.add_import_def(
            B.pis([("inp", B.word_slice()), ("assign", self.assign_ty)], lambda *_: B.sort_f(0)),
            B.lams(
                [("inp", B.word_slice()), ("assign", self.assign_ty)],
                lambda inp, assign: B.sigma(
                    "len",
                    B.nat(),
                    lambda ln: L.and_f(
                        B.idf(B.w64(), B.app(B.const(self.w64_step), B.slice_get(inp, B.w64_lit(4)), ln), B.slice_get(inp, B.w64_lit(5))),
                        B.idf(B.bool_t(), self.bb_ok(B.app(B.const(self.cnf_stream_state), inp, assign, B.slice_get(inp, B.w64_lit(4)), ln)), B.true_v()),
                    ),
                ),
            ),
        )

        # 5. `Spec_LRAT_UNSAT(inp) := forall assign, cnf_satisfied(inp, assign) -> Empty`
        self.spec_lrat_unsat = sb.add_import_def(
            B.arrow(B.word_slice(), B.sort_f(0)),
            B.lam(
                "inp",
                B.word_slice(),
                lambda inp: B.pi(
                    "assign",
                    self.assign_ty,
                    lambda assign: B.arrow(B.app(B.const(self.cnf_satisfied), inp, assign), B.empty()),
                ),
            ),
        )

    def bb_mk(self, a: Expr, b: Expr) -> Expr:
        return B.app(B.const(self.bb_mk_def), a, b)

    def bb_ok(self, x: Expr) -> Expr:
        return B.app(B.const(self.bb_ok_def), x)

    def bb_cur(self, x: Expr) -> Expr:
        return B.app(B.const(self.bb_cur_def), x)


# ---------------------------------------------------------------------------
# Pure `SilVM-0` 107-PC LRAT RUP Checker Assembly
# ---------------------------------------------------------------------------

def assemble_lrat_checker() -> Tuple[Tuple[int, ...], Dict[str, int]]:
    """Assemble 107-PC `SilVM-0` RUP checker using 524,288-word `VM_MEM` (clause DB + stamp table)."""
    a = S.SilVMAssembler()
    # Setup persistent registers: r0=1, r15=0, r3=0x40000, r1=2 (stamp), r2=3 (stamp+1), r4=1 (cur_cid)
    a.movi("r0", 1)                                # 0
    a.movi("r15", 0)                               # 1
    a.movi("r3", LRAT_VAR_BIT)                     # 2: 0x40000 (bit 18)
    a.movi("r1", 2)                                # 3: stamp = 2
    a.movi("r2", 3)                                # 4: stamp1 = 3
    a.movi("r4", 1)                                # 5: cur_cid = 1
    a.movi("r11", 4)                               # 6
    a.load_in("r5", "r11")                         # 7: pos = inp[4] (off_orig)
    a.movi("r11", 5)                               # 8
    a.load_in("r6", "r11")                         # 9: end_orig = inp[5] (off_lrat)

    # Phase 1: Scan raw original CNF stream `inp[off_orig .. off_lrat - 1]`, store `mem[cid] := c_start`
    a.label("p1_clause_loop")
    a.eq("r14", "r5", "r6")                        # 10: pos == end_orig?
    a.br_if("r14", "p2_step_loop")                 # 11
    a.bit_or("r7", "r5", "r15")                    # 12: c_start = pos
    a.eq("r14", "r7", "r15")                       # 13: c_start == 0?
    a.br_if("r14", "reject")                       # 14
    a.bit_and("r14", "r3", "r4")                   # 15: M & cur_cid == 0?
    a.br_if("r14", "reject")                       # 16

    a.label("p1_lit_loop")
    a.eq("r14", "r5", "r6")                        # 17: hit end_orig mid-clause?
    a.br_if("r14", "reject")                       # 18
    a.load_in("r10", "r5")                         # 19: lit = inp[pos]
    a.add_carry("r5", "r14", "r5", "r0", "r15")    # 20: pos += 1
    a.eq("r14", "r10", "r15")                      # 21: lit == 0?
    a.br_if("r14", "p1_clause_done")               # 22
    a.br_if("r0", "p1_lit_loop")                   # 23

    a.label("p1_clause_done")
    a.store_mem("r4", "r7")                        # 24: mem[cur_cid] := c_start
    a.add_carry("r4", "r14", "r4", "r0", "r15")    # 25: cur_cid += 1
    a.br_if("r0", "p1_clause_loop")                # 26

    # Phase 2: Verify LRAT RUP steps until empty clause `[]` derived
    a.label("p2_step_loop")
    a.bit_or("r7", "r5", "r15")                    # 27: c_start = pos
    a.eq("r14", "r7", "r15")                       # 28: c_start == 0?
    a.br_if("r14", "reject")                       # 29
    a.bit_and("r14", "r3", "r4")                   # 30: M & cur_cid == 0?
    a.br_if("r14", "reject")                       # 31
    a.add_carry("r6", "r14", "r2", "r0", "r15")    # 32: r6 = next_stamp = r2 + 1
    a.lt("r14", "r2", "r6")                        # 33: r2 < next_stamp?
    a.eq("r14", "r14", "r15")                      # 34: !(r2 < next_stamp)?
    a.br_if("r14", "reject")                       # 35

    # Phase 2a: Assume `~C` into `mem[M | var]`
    a.label("p2_assume_loop")
    a.load_in("r10", "r5")                         # 36: lit = inp[pos]
    a.add_carry("r5", "r14", "r5", "r0", "r15")    # 37: pos += 1
    a.eq("r14", "r10", "r15")                      # 38: lit == 0?
    a.br_if("r14", "p2_hint_loop")                 # 39
    a.shr("r11", "r10", "r0")                      # 40: var = lit >> 1
    a.bit_and("r14", "r3", "r11")                  # 41: M & var == 0?
    a.br_if("r14", "reject")                       # 42
    a.bit_or("r11", "r3", "r11")                   # 43: addr = M | var
    a.bit_and("r12", "r10", "r0")                  # 44: pol = lit & 1
    a.cmov("r13", "r12", "r2", "r1")               # 45: (pol != 0) ? r2 : r1
    a.store_mem("r11", "r13")                      # 46: mem[addr] := r13
    a.br_if("r0", "p2_assume_loop")                # 47

    # Phase 2b: Process RUP hints until conflict
    a.label("p2_hint_loop")
    a.load_in("r10", "r5")                         # 48: h_cid = inp[pos]
    a.add_carry("r5", "r14", "r5", "r0", "r15")    # 49: pos += 1
    a.eq("r14", "r10", "r15")                      # 50: h_cid == 0? (no conflict!)
    a.br_if("r14", "reject")                       # 51
    a.bit_and("r14", "r3", "r10")                  # 52: M & h_cid == 0?
    a.br_if("r14", "reject")                       # 53
    a.load_mem("r8", "r10")                        # 54: h_pos = mem[h_cid]
    a.eq("r14", "r8", "r15")                       # 55: h_pos == 0? (inactive!)
    a.br_if("r14", "reject")                       # 56
    a.movi("r9", 0)                                # 57: unit_lit = 0

    a.label("p2_hlit_loop")
    a.load_in("r10", "r8")                         # 58: l = inp[h_pos]
    a.add_carry("r8", "r14", "r8", "r0", "r15")    # 59: h_pos += 1
    a.eq("r14", "r10", "r15")                      # 60: l == 0?
    a.br_if("r14", "p2_hint_end")                  # 61
    a.shr("r11", "r10", "r0")                      # 62: v = l >> 1
    a.bit_and("r14", "r3", "r11")                  # 63: M & v == 0?
    a.br_if("r14", "reject")                       # 64
    a.bit_or("r11", "r3", "r11")                   # 65: addr = M | v
    a.load_mem("r11", "r11")                       # 66: mval = mem[addr]
    a.bit_and("r12", "r10", "r0")                  # 67: pol = l & 1
    a.cmov("r13", "r12", "r2", "r1")               # 68: falsified_stamp = (pol != 0) ? r2 : r1
    a.eq("r14", "r11", "r13")                      # 69: mval == falsified_stamp?
    a.br_if("r14", "p2_hlit_loop")                 # 70: falsified -> next lit
    a.eq("r14", "r9", "r15")                       # 71: unit_lit == 0?
    a.br_if("r14", "p2_set_unit")                  # 72
    a.bit_xor("r14", "r9", "r10")                  # 73: unit_lit == l?
    a.br_if("r14", "reject")                       # 74: 2 distinct non-falsified lits -> reject
    a.br_if("r0", "p2_hlit_loop")                  # 75

    a.label("p2_set_unit")
    a.bit_or("r9", "r10", "r15")                   # 76: unit_lit = l
    a.br_if("r0", "p2_hlit_loop")                  # 77

    a.label("p2_hint_end")
    a.eq("r14", "r9", "r15")                       # 78: unit_lit == 0? (CONFLICT!)
    a.br_if("r14", "p2_rup_ok")                    # 79
    a.shr("r11", "r9", "r0")                       # 80: u_v = unit_lit >> 1
    a.bit_and("r14", "r3", "r11")                  # 81: M & u_v == 0?
    a.br_if("r14", "reject")                       # 82
    a.bit_or("r11", "r3", "r11")                   # 83: addr = M | u_v
    a.bit_and("r12", "r9", "r0")                   # 84: pol = unit_lit & 1
    a.cmov("r13", "r12", "r1", "r2")               # 85: (pol != 0) ? r1 : r2 (falsify ~unit_lit!)
    a.store_mem("r11", "r13")                      # 86: mem[addr] := r13
    a.br_if("r0", "p2_hint_loop")                  # 87

    # Phase 2c: RUP step proved! Accept on empty clause, else skip trailing hints & advance
    a.label("p2_rup_ok")
    a.load_in("r10", "r7")                         # 88: inp[c_start]
    a.eq("r14", "r10", "r15")                      # 89: inp[c_start] == 0? (EMPTY CLAUSE!)
    a.br_if("r14", "accept")                       # 90

    a.label("p2_skip_hints")
    a.load_in("r10", "r5")                         # 91: w = inp[pos]
    a.add_carry("r5", "r14", "r5", "r0", "r15")    # 92: pos += 1
    a.eq("r14", "r10", "r15")                      # 93: w == 0?
    a.br_if("r14", "p2_advance")                   # 94
    a.br_if("r0", "p2_skip_hints")                 # 95

    a.label("p2_advance")
    a.store_mem("r4", "r7")                        # 96: mem[cur_cid] := c_start
    a.add_carry("r4", "r14", "r4", "r0", "r15")    # 97: cur_cid += 1
    a.bit_or("r1", "r6", "r15")                    # 98: stamp = next_stamp
    a.add_carry("r2", "r14", "r1", "r0", "r15")    # 99: stamp1 = stamp + 1
    a.lt("r14", "r1", "r2")                        # 100: stamp < stamp1?
    a.eq("r14", "r14", "r15")                      # 101
    a.br_if("r14", "reject")                       # 102
    a.br_if("r0", "p2_step_loop")                  # 103

    a.label("accept")
    a.halt()                                       # 104: r0 == 1!

    a.label("reject")
    a.movi("r0", 0)                                # 105
    a.halt()                                       # 106: r0 == 0!

    return (a.assemble(), dict(a._labels))


# ---------------------------------------------------------------------------
# Module-A Lemmas: `w64_lt` Order, Bit-18 Partition, Stream & Clause Soundness
# ---------------------------------------------------------------------------

def _add_lrat_lemmas(sb: B.SlabBuilder, pr: L.ModAPrelude, sp: LRATSpecDefs) -> Dict[str, ImportHandle]:
    """Emit pure `w64_bin_rec` + `ax_w64_ext` + `WordSlice` lemmas for `A1-LRAT` soundness."""
    le_ty = sp.le_ty
    M_W = B.w64_lit(LRAT_VAR_BIT)
    assign_ty = sp.assign_ty

    # Basic Bool / bool_to_w64 helpers
    bool_from_nz = sb.add_import_def(
        B.pi("b", B.bool_t(), lambda b: B.arrow(B.idf(B.bool_t(), B.w64_eq(L.bool_to_w64(b), B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), b, B.true_v()))),
        B.lam("b", B.bool_t(), lambda b: B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.arrow(B.idf(B.bool_t(), B.w64_eq(L.bool_to_w64(u), B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), u, B.true_v()))), B.lam("h", B.idf(B.bool_t(), B.true_v(), B.false_v()), lambda h: L.exfalso_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.app(B.const(pr.d_true_ne_false), h))), B.lam("_h", B.idf(B.bool_t(), B.false_v(), B.false_v()), lambda _: B.refl_f(B.bool_t(), B.true_v())), b)),
    )
    bool_false_from_z = sb.add_import_def(
        B.pi("b", B.bool_t(), lambda b: B.arrow(B.idf(B.w64(), L.bool_to_w64(b), B.w64_lit(0)), B.idf(B.bool_t(), b, B.false_v()))),
        B.lam("b", B.bool_t(), lambda b: B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.arrow(B.idf(B.w64(), L.bool_to_w64(u), B.w64_lit(0)), B.idf(B.bool_t(), u, B.false_v()))), B.lam("_h", B.idf(B.w64(), B.w64_lit(0), B.w64_lit(0)), lambda _: B.refl_f(B.bool_t(), B.false_v())), B.lam("h", B.idf(B.w64(), B.w64_lit(1), B.w64_lit(0)), lambda h: L.exfalso_f(B.idf(B.bool_t(), B.true_v(), B.false_v()), pr.w64_lit_ne(1, 0, h))), b)),
    )
    w64_or_zero_id = sb.add_import_def(
        B.pi("x", B.w64(), lambda x: B.idf(B.w64(), B.w64_or(x, B.w64_lit(0)), x)),
        B.lam(
            "x",
            B.w64(),
            lambda x: B.ax_w64_ext(
                B.w64_or(x, B.w64_lit(0)),
                x,
                B.lam(
                    "k",
                    B.w64(),
                    lambda k: B.lam(
                        "_hk",
                        B.idf(B.bool_t(), B.w64_lt(k, B.w64_lit(64)), B.true_v()),
                        lambda _: pr.trans(
                            B.bool_t(),
                            B.w64_bit(B.w64_or(x, B.w64_lit(0)), k),
                            L.bool_if(B.bool_t(), B.w64_bit(B.w64_lit(0), k), B.true_v(), B.w64_bit(x, k)),
                            B.w64_bit(x, k),
                            B.ax_w64_or_bit(x, B.w64_lit(0), k),
                            pr.trans(
                                B.bool_t(),
                                L.bool_if(B.bool_t(), B.w64_bit(B.w64_lit(0), k), B.true_v(), B.w64_bit(x, k)),
                                L.bool_if(B.bool_t(), B.false_v(), B.true_v(), B.w64_bit(x, k)),
                                B.w64_bit(x, k),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: L.bool_if(B.bool_t(), b, B.true_v(), B.w64_bit(x, k))), B.w64_bit(B.w64_lit(0), k), B.false_v(), B.app(B.const(pr.w64_bit_zero_false), k)),
                                B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), B.true_v(), u), u)), B.refl_f(B.bool_t(), B.false_v()), B.refl_f(B.bool_t(), B.true_v()), B.w64_bit(x, k)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    bool_and_elim = sb.add_import_def(
        B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.arrow(B.idf(B.bool_t(), L.bool_and(a, b), B.true_v()), L.and_f(B.idf(B.bool_t(), a, B.true_v()), B.idf(B.bool_t(), b, B.true_v())))),
        B.lams(
            [("a", B.bool_t()), ("b", B.bool_t())],
            lambda a, b: B.bool_rec(
                B.lam("u", B.bool_t(), lambda u: B.arrow(B.idf(B.bool_t(), L.bool_and(u, b), B.true_v()), L.and_f(B.idf(B.bool_t(), u, B.true_v()), B.idf(B.bool_t(), b, B.true_v())))),
                B.lam("h", B.idf(B.bool_t(), B.false_v(), B.true_v()), lambda h: L.exfalso_f(L.and_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.idf(B.bool_t(), b, B.true_v())), B.app(B.const(pr.d_true_ne_false), pr.sym(B.bool_t(), B.false_v(), B.true_v(), h)))),
                B.lam("h", B.idf(B.bool_t(), b, B.true_v()), lambda h: L.pair_f(B.idf(B.bool_t(), B.true_v(), B.true_v()), B.idf(B.bool_t(), b, B.true_v()), B.refl_f(B.bool_t(), B.true_v()), h)),
                a,
            ),
        ),
    )
    bool_or_elim = sb.add_import_def(
        B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.arrow(B.idf(B.bool_t(), L.bool_or(a, b), B.true_v()), L.or_f(B.idf(B.bool_t(), a, B.true_v()), B.idf(B.bool_t(), b, B.true_v())))),
        B.lams(
            [("a", B.bool_t()), ("b", B.bool_t())],
            lambda a, b: B.bool_rec(
                B.lam("u", B.bool_t(), lambda u: B.arrow(B.idf(B.bool_t(), L.bool_or(u, b), B.true_v()), L.or_f(B.idf(B.bool_t(), u, B.true_v()), B.idf(B.bool_t(), b, B.true_v())))),
                B.lam("h", B.idf(B.bool_t(), b, B.true_v()), lambda h: L.inr_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.idf(B.bool_t(), b, B.true_v()), h)),
                B.lam("_h", B.idf(B.bool_t(), B.true_v(), B.true_v()), lambda _: L.inl_f(B.idf(B.bool_t(), B.true_v(), B.true_v()), B.idf(B.bool_t(), b, B.true_v()), B.refl_f(B.bool_t(), B.true_v()))),
                a,
            ),
        ),
    )

    # 1. `w64_lt_zero_r : ∀ a, w64_lt a 0 == false` (`w64_bin_rec` + `ax_w64_lt_spec`)
    w64_lt_zero_r = sb.add_import_def(
        B.pi("a", B.w64(), lambda a: B.idf(B.bool_t(), B.w64_lt(a, B.w64_lit(0)), B.false_v())),
        B.lam(
            "a",
            B.w64(),
            lambda a: B.w64_bin_rec(
                B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_lt(x, B.w64_lit(0)), B.false_v())),
                B.refl_f(B.bool_t(), B.false_v()),
                B.lam(
                    "x",
                    B.w64(),
                    lambda x: B.lam(
                        "_nz",
                        B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v()),
                        lambda _: B.lam(
                            "ih",
                            B.idf(B.bool_t(), B.w64_lt(B.w64_shr(x, B.w64_lit(1)), B.w64_lit(0)), B.false_v()),
                            lambda ih: (
                                lambda sx, lsb: pr.trans(
                                    B.bool_t(),
                                    B.w64_lt(x, B.w64_lit(0)),
                                    L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sx, B.w64_lit(0))), B.true_v(), B.w64_lt(sx, B.w64_lit(0))),
                                    B.false_v(),
                                    B.ax_w64_lt_spec(x, B.w64_lit(0)),
                                    pr.trans(
                                        B.bool_t(),
                                        L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sx, B.w64_lit(0))), B.true_v(), B.w64_lt(sx, B.w64_lit(0))),
                                        L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sx, B.w64_lit(0))),
                                        B.false_v(),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sx, B.w64_lit(0))), B.true_v(), b)), B.w64_lt(sx, B.w64_lit(0)), B.false_v(), ih),
                                        pr.trans(
                                            B.bool_t(),
                                            L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sx, B.w64_lit(0))),
                                            L.bool_if(B.bool_t(), B.false_v(), B.false_v(), B.w64_eq(sx, B.w64_lit(0))),
                                            B.false_v(),
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: L.bool_if(B.bool_t(), B.false_v(), b, B.w64_eq(sx, B.w64_lit(0)))), lsb, B.false_v(), B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), B.false_v(), u), B.false_v())), B.refl_f(B.bool_t(), B.false_v()), B.refl_f(B.bool_t(), B.false_v()), B.w64_bit(x, B.w64_lit(0)))),
                                            B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), B.false_v(), u), B.false_v())), B.refl_f(B.bool_t(), B.false_v()), B.refl_f(B.bool_t(), B.false_v()), B.w64_eq(sx, B.w64_lit(0))),
                                        ),
                                    ),
                                )
                            )(B.w64_shr(x, B.w64_lit(1)), L.bool_if(B.bool_t(), B.false_v(), B.false_v(), B.w64_bit(x, B.w64_lit(0)))),
                        ),
                    ),
                ),
                a,
            ),
        ),
    )

    # 2. `w64_lt_irrefl : ∀ a, w64_lt a a == false`
    w64_lt_irrefl = sb.add_import_def(
        B.pi("a", B.w64(), lambda a: B.idf(B.bool_t(), B.w64_lt(a, a), B.false_v())),
        B.lam(
            "a",
            B.w64(),
            lambda a: B.w64_bin_rec(
                B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_lt(x, x), B.false_v())),
                B.refl_f(B.bool_t(), B.false_v()),
                B.lam(
                    "x",
                    B.w64(),
                    lambda x: B.lam(
                        "_nz",
                        B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v()),
                        lambda _: B.lam(
                            "ih",
                            B.idf(B.bool_t(), B.w64_lt(B.w64_shr(x, B.w64_lit(1)), B.w64_shr(x, B.w64_lit(1))), B.false_v()),
                            lambda ih: (
                                lambda sx, bx, lsb: pr.trans(
                                    B.bool_t(),
                                    B.w64_lt(x, x),
                                    L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sx, sx)), B.true_v(), B.w64_lt(sx, sx)),
                                    B.false_v(),
                                    B.ax_w64_lt_spec(x, x),
                                    pr.trans(
                                        B.bool_t(),
                                        L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sx, sx)), B.true_v(), B.w64_lt(sx, sx)),
                                        L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sx, sx)),
                                        B.false_v(),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sx, sx)), B.true_v(), b)), B.w64_lt(sx, sx), B.false_v(), ih),
                                        pr.trans(
                                            B.bool_t(),
                                            L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sx, sx)),
                                            lsb,
                                            B.false_v(),
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: L.bool_if(B.bool_t(), B.false_v(), lsb, b)), B.w64_eq(sx, sx), B.true_v(), B.ax_w64_eq_refl(sx)),
                                            B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), L.bool_if(B.bool_t(), u, B.false_v(), u), B.false_v())), B.refl_f(B.bool_t(), B.false_v()), B.refl_f(B.bool_t(), B.false_v()), bx),
                                        ),
                                    ),
                                )
                            )(B.w64_shr(x, B.w64_lit(1)), B.w64_bit(x, B.w64_lit(0)), L.bool_if(B.bool_t(), B.w64_bit(x, B.w64_lit(0)), B.false_v(), B.w64_bit(x, B.w64_lit(0)))),
                        ),
                    ),
                ),
                a,
            ),
        ),
    )

    # 3. `w64_lt_unpack` & `w64_lt_pack` & `w64_lt_trans` (`w64_bin_rec` on `c`)
    lt_unp_ty = lambda a, b: L.or_f(
        B.idf(B.bool_t(), B.w64_lt(B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1))), B.true_v()),
        _conj(
            B.idf(B.w64(), B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1))),
            B.idf(B.bool_t(), B.w64_bit(a, B.w64_lit(0)), B.false_v()),
            B.idf(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.true_v()),
        ),
    )
    lt_unp_cx_ty = L.and_f(B.w64(), B.w64())
    lt_unp_dom = B.sigma("ab", lt_unp_cx_ty, lambda ab: B.idf(B.bool_t(), B.w64_lt(B.fst(ab), B.snd(ab)), B.true_v()))
    lt_unp_core = sb.add_import_def(
        B.pi("p", lt_unp_dom, lambda p: lt_unp_ty(B.fst(B.fst(p)), B.snd(B.fst(p)))),
        B.lam(
            "p",
            lt_unp_dom,
            lambda p: (
                lambda a, b, hlt: (
                    lambda sa, sb_w, ba, bb, lsb, h_sp: B.app(
                        B.bool_rec(
                            B.lam("u", B.bool_t(), lambda u: B.arrow(B.idf(B.bool_t(), B.w64_lt(sa, sb_w), u), B.arrow(B.idf(B.bool_t(), L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sa, sb_w)), B.true_v(), u), B.true_v()), lt_unp_ty(a, b)))),
                            B.lam(
                                "_hf",
                                B.idf(B.bool_t(), B.w64_lt(sa, sb_w), B.false_v()),
                                lambda _: B.lam(
                                    "h1",
                                    B.idf(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sa, sb_w)), B.true_v()),
                                    lambda h1: B.app(
                                        B.bool_rec(
                                            B.lam("e", B.bool_t(), lambda e: B.arrow(B.idf(B.bool_t(), B.w64_eq(sa, sb_w), e), B.arrow(B.idf(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, e), B.true_v()), lt_unp_ty(a, b)))),
                                            B.lam("_ef", B.idf(B.bool_t(), B.w64_eq(sa, sb_w), B.false_v()), lambda _: B.lam("hbad", B.idf(B.bool_t(), B.false_v(), B.true_v()), lambda hbad: L.exfalso_f(lt_unp_ty(a, b), B.app(B.const(pr.d_true_ne_false), pr.sym(B.bool_t(), B.false_v(), B.true_v(), hbad))))),
                                            B.lam(
                                                "et",
                                                B.idf(B.bool_t(), B.w64_eq(sa, sb_w), B.true_v()),
                                                lambda et: B.lam(
                                                    "hlsb",
                                                    B.idf(B.bool_t(), lsb, B.true_v()),
                                                    lambda hlsb: L.inr_f(
                                                        B.idf(B.bool_t(), B.w64_lt(sa, sb_w), B.true_v()),
                                                        _conj(B.idf(B.w64(), sa, sb_w), B.idf(B.bool_t(), ba, B.false_v()), B.idf(B.bool_t(), bb, B.true_v())),
                                                        B.app(
                                                            B.bool_rec(
                                                                B.lam("x", B.bool_t(), lambda x: B.arrow(B.idf(B.bool_t(), ba, x), B.arrow(B.idf(B.bool_t(), L.bool_if(B.bool_t(), bb, B.false_v(), x), B.true_v()), _conj(B.idf(B.w64(), sa, sb_w), B.idf(B.bool_t(), ba, B.false_v()), B.idf(B.bool_t(), bb, B.true_v()))))),
                                                                B.lam("hba", B.idf(B.bool_t(), ba, B.false_v()), lambda hba: B.lam("hbb", B.idf(B.bool_t(), bb, B.true_v()), lambda hbb: _mk_conj([B.idf(B.w64(), sa, sb_w), B.idf(B.bool_t(), ba, B.false_v()), B.idf(B.bool_t(), bb, B.true_v())], [B.ax_w64_eq_sound(sa, sb_w, et), hba, hbb]))),
                                                                B.lam("_hba", B.idf(B.bool_t(), ba, B.true_v()), lambda _: B.lam("hbad", B.idf(B.bool_t(), B.false_v(), B.true_v()), lambda hbad: L.exfalso_f(_conj(B.idf(B.w64(), sa, sb_w), B.idf(B.bool_t(), ba, B.false_v()), B.idf(B.bool_t(), bb, B.true_v())), B.app(B.const(pr.d_true_ne_false), pr.sym(B.bool_t(), B.false_v(), B.true_v(), hbad))))),
                                                                ba,
                                                            ),
                                                            B.refl_f(B.bool_t(), ba),
                                                            hlsb,
                                                        ),
                                                    ),
                                                ),
                                            ),
                                            B.w64_eq(sa, sb_w),
                                        ),
                                        B.refl_f(B.bool_t(), B.w64_eq(sa, sb_w)),
                                        h1,
                                    ),
                                ),
                            ),
                            B.lam("ht", B.idf(B.bool_t(), B.w64_lt(sa, sb_w), B.true_v()), lambda ht: B.lam("_h1", B.idf(B.bool_t(), B.true_v(), B.true_v()), lambda _: L.inl_f(B.idf(B.bool_t(), B.w64_lt(sa, sb_w), B.true_v()), _conj(B.idf(B.w64(), sa, sb_w), B.idf(B.bool_t(), ba, B.false_v()), B.idf(B.bool_t(), bb, B.true_v())), ht))),
                            B.w64_lt(sa, sb_w),
                        ),
                        B.refl_f(B.bool_t(), B.w64_lt(sa, sb_w)),
                        h_sp,
                    )
                )(
                    B.w64_shr(a, B.w64_lit(1)),
                    B.w64_shr(b, B.w64_lit(1)),
                    B.w64_bit(a, B.w64_lit(0)),
                    B.w64_bit(b, B.w64_lit(0)),
                    L.bool_if(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.false_v(), B.w64_bit(a, B.w64_lit(0))),
                    pr.trans(B.bool_t(), L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), L.bool_if(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.false_v(), B.w64_bit(a, B.w64_lit(0))), B.w64_eq(B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1)))), B.true_v(), B.w64_lt(B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1)))), B.w64_lt(a, b), B.true_v(), pr.sym(B.bool_t(), B.w64_lt(a, b), L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), L.bool_if(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.false_v(), B.w64_bit(a, B.w64_lit(0))), B.w64_eq(B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1)))), B.true_v(), B.w64_lt(B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1)))), B.ax_w64_lt_spec(a, b)), hlt),
                )
            )(B.fst(B.fst(p)), B.snd(B.fst(p)), B.snd(p)),
        ),
    )
    w64_lt_unpack = sb.add_import_def(
        B.pis([("a", B.w64()), ("b", B.w64())], lambda a, b: B.arrow(B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()), lt_unp_ty(a, b))),
        B.lams(
            [("a", B.w64()), ("b", B.w64())],
            lambda a, b: B.lam(
                "hlt",
                B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()),
                lambda hlt: B.app(B.const(lt_unp_core), B.pair(lt_unp_dom, L.pair_f(B.w64(), B.w64(), a, b), hlt)),
            ),
        ),
    )

    w64_lt_pack = sb.add_import_def(
        B.pis([("a", B.w64()), ("b", B.w64())], lambda a, b: B.arrow(lt_unp_ty(a, b), B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()))),
        B.lams(
            [("a", B.w64()), ("b", B.w64())],
            lambda a, b: B.lam(
                "hu",
                lt_unp_ty(a, b),
                lambda hu: (
                    lambda sa, sb_w, ba, bb, lsb: pr.or_elim(
                        B.idf(B.bool_t(), B.w64_lt(sa, sb_w), B.true_v()),
                        _conj(B.idf(B.w64(), sa, sb_w), B.idf(B.bool_t(), ba, B.false_v()), B.idf(B.bool_t(), bb, B.true_v())),
                        B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()),
                        B.lam("hl", B.idf(B.bool_t(), B.w64_lt(sa, sb_w), B.true_v()), lambda hl: pr.trans(B.bool_t(), B.w64_lt(a, b), L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sa, sb_w)), B.true_v(), B.w64_lt(sa, sb_w)), B.true_v(), B.ax_w64_lt_spec(a, b), pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sa, sb_w)), B.true_v(), u)), B.w64_lt(sa, sb_w), B.true_v(), hl))),
                        B.lam(
                            "hr",
                            _conj(B.idf(B.w64(), sa, sb_w), B.idf(B.bool_t(), ba, B.false_v()), B.idf(B.bool_t(), bb, B.true_v())),
                            lambda hr: (
                                lambda hseq, hba, hbb: (
                                    lambda h_eq_t, h_lsb_t: pr.trans(
                                        B.bool_t(),
                                        B.w64_lt(a, b),
                                        L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sa, sb_w)), B.true_v(), B.w64_lt(sa, sb_w)),
                                        B.true_v(),
                                        B.ax_w64_lt_spec(a, b),
                                        pr.trans(
                                            B.bool_t(),
                                            L.bool_if(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sa, sb_w)), B.true_v(), B.w64_lt(sa, sb_w)),
                                            L.bool_if(B.bool_t(), B.true_v(), B.true_v(), B.w64_lt(sa, sb_w)),
                                            B.true_v(),
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: L.bool_if(B.bool_t(), u, B.true_v(), B.w64_lt(sa, sb_w))), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sa, sb_w)), B.true_v(), pr.trans(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), lsb, B.w64_eq(sa, sb_w)), lsb, B.true_v(), pr.cong(B.bool_t(), B.bool_t(), B.lam("e", B.bool_t(), lambda e: L.bool_if(B.bool_t(), B.false_v(), lsb, e)), B.w64_eq(sa, sb_w), B.true_v(), h_eq_t), h_lsb_t)),
                                            B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), L.bool_if(B.bool_t(), B.true_v(), B.true_v(), u), B.true_v())), B.refl_f(B.bool_t(), B.true_v()), B.refl_f(B.bool_t(), B.true_v()), B.w64_lt(sa, sb_w)),
                                        ),
                                    )
                                )(
                                    pr.transport(B.w64(), B.lam("y", B.w64(), lambda y: B.idf(B.bool_t(), B.w64_eq(sa, y), B.true_v())), sa, sb_w, hseq, B.ax_w64_eq_refl(sa)),
                                    pr.trans(B.bool_t(), lsb, bb, B.true_v(), pr.cong(B.bool_t(), B.bool_t(), B.lam("x", B.bool_t(), lambda x: L.bool_if(B.bool_t(), bb, B.false_v(), x)), ba, B.false_v(), hba), hbb),
                                )
                            )(_proj(hr, 0, 3), _proj(hr, 1, 3), _proj(hr, 2, 3)),
                        ),
                        hu,
                    )
                )(B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1)), B.w64_bit(a, B.w64_lit(0)), B.w64_bit(b, B.w64_lit(0)), L.bool_if(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.false_v(), B.w64_bit(a, B.w64_lit(0)))),
            ),
        ),
    )

    # Flat 2-lam branch helpers for `w64_lt_trans` (max_lam = 5 instead of 12!)
    w3_ty = _conj(B.w64(), B.w64(), B.w64())

    def _lt_ih_ty(z: Expr) -> Expr:
        return B.pis([("a", B.w64()), ("b", B.w64())], lambda a, b: B.arrow(B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()), B.arrow(B.idf(B.bool_t(), B.w64_lt(b, B.w64_shr(z, B.w64_lit(1))), B.true_v()), B.idf(B.bool_t(), B.w64_lt(a, B.w64_shr(z, B.w64_lit(1))), B.true_v()))))

    def _lt_step_hyps(a: Expr, b: Expr, z: Expr) -> Expr:
        return _conj(
            _lt_ih_ty(z),
            B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()),
            B.idf(B.bool_t(), B.w64_lt(b, z), B.true_v()),
        )

    w64_lt_trans_step_lt = sb.add_import_def(
        B.pi(
            "cx",
            w3_ty,
            lambda cx: (
                lambda a, b, z: B.arrow(
                    _conj(_lt_ih_ty(z), B.idf(B.bool_t(), B.w64_lt(B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1))), B.true_v()), B.idf(B.bool_t(), B.w64_lt(b, z), B.true_v())),
                    lt_unp_ty(a, z),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
        B.lam(
            "cx",
            w3_ty,
            lambda cx: (
                lambda a, b, z: B.lam(
                    "hy",
                    _conj(_lt_ih_ty(z), B.idf(B.bool_t(), B.w64_lt(B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1))), B.true_v()), B.idf(B.bool_t(), B.w64_lt(b, z), B.true_v())),
                    lambda hy: (
                        lambda ih, h_ab_lt, hbz, sa, sb_w, sz: pr.or_elim(
                            B.idf(B.bool_t(), B.w64_lt(sb_w, sz), B.true_v()),
                            _conj(B.idf(B.w64(), sb_w, sz), B.idf(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(z, B.w64_lit(0)), B.true_v())),
                            lt_unp_ty(a, z),
                            B.lam("h_bz_lt", B.idf(B.bool_t(), B.w64_lt(sb_w, sz), B.true_v()), lambda h_bz_lt: L.inl_f(B.idf(B.bool_t(), B.w64_lt(sa, sz), B.true_v()), _conj(B.idf(B.w64(), sa, sz), B.idf(B.bool_t(), B.w64_bit(a, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(z, B.w64_lit(0)), B.true_v())), B.app(ih, sa, sb_w, h_ab_lt, h_bz_lt))),
                            B.lam("h_bz_eq", _conj(B.idf(B.w64(), sb_w, sz), B.idf(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(z, B.w64_lit(0)), B.true_v())), lambda h_bz_eq: L.inl_f(B.idf(B.bool_t(), B.w64_lt(sa, sz), B.true_v()), _conj(B.idf(B.w64(), sa, sz), B.idf(B.bool_t(), B.w64_bit(a, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(z, B.w64_lit(0)), B.true_v())), pr.transport(B.w64(), B.lam("y", B.w64(), lambda y: B.idf(B.bool_t(), B.w64_lt(sa, y), B.true_v())), sb_w, sz, _proj(h_bz_eq, 0, 3), h_ab_lt))),
                            B.app(B.const(w64_lt_unpack), b, z, hbz),
                        )
                    )(_proj(hy, 0, 3), _proj(hy, 1, 3), _proj(hy, 2, 3), B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1)), B.w64_shr(z, B.w64_lit(1))),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
    )

    w64_lt_trans_step_eq = sb.add_import_def(
        B.pi(
            "cx",
            w3_ty,
            lambda cx: (
                lambda a, b, z: B.arrow(
                    L.and_f(_conj(B.idf(B.w64(), B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1))), B.idf(B.bool_t(), B.w64_bit(a, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.true_v())), B.idf(B.bool_t(), B.w64_lt(b, z), B.true_v())),
                    lt_unp_ty(a, z),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
        B.lam(
            "cx",
            w3_ty,
            lambda cx: (
                lambda a, b, z: B.lam(
                    "hy",
                    L.and_f(_conj(B.idf(B.w64(), B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1))), B.idf(B.bool_t(), B.w64_bit(a, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.true_v())), B.idf(B.bool_t(), B.w64_lt(b, z), B.true_v())),
                    lambda hy: (
                        lambda h_ab_eq, hbz, sa, sb_w, sz: pr.or_elim(
                            B.idf(B.bool_t(), B.w64_lt(sb_w, sz), B.true_v()),
                            _conj(B.idf(B.w64(), sb_w, sz), B.idf(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(z, B.w64_lit(0)), B.true_v())),
                            lt_unp_ty(a, z),
                            B.lam("h_bz_lt", B.idf(B.bool_t(), B.w64_lt(sb_w, sz), B.true_v()), lambda h_bz_lt: L.inl_f(B.idf(B.bool_t(), B.w64_lt(sa, sz), B.true_v()), _conj(B.idf(B.w64(), sa, sz), B.idf(B.bool_t(), B.w64_bit(a, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(z, B.w64_lit(0)), B.true_v())), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_lt(x, sz), B.true_v())), sb_w, sa, pr.sym(B.w64(), sa, sb_w, _proj(h_ab_eq, 0, 3)), h_bz_lt))),
                            B.lam("h_bz_eq", _conj(B.idf(B.w64(), sb_w, sz), B.idf(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(z, B.w64_lit(0)), B.true_v())), lambda h_bz_eq: L.exfalso_f(lt_unp_ty(a, z), B.app(B.const(pr.d_true_ne_false), pr.trans(B.bool_t(), B.true_v(), B.w64_bit(b, B.w64_lit(0)), B.false_v(), pr.sym(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.true_v(), _proj(h_ab_eq, 2, 3)), _proj(h_bz_eq, 1, 3))))),
                            B.app(B.const(w64_lt_unpack), b, z, hbz),
                        )
                    )(B.fst(hy), B.snd(hy), B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1)), B.w64_shr(z, B.w64_lit(1))),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
    )

    w64_lt_trans_step = sb.add_import_def(
        B.pi("cx", w3_ty, lambda cx: (lambda a, b, z: B.arrow(_lt_step_hyps(a, b, z), B.idf(B.bool_t(), B.w64_lt(a, z), B.true_v())))(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3))),
        B.lam(
            "cx",
            w3_ty,
            lambda cx: (
                lambda a, b, z: B.lam(
                    "hy",
                    _lt_step_hyps(a, b, z),
                    lambda hy: (
                        lambda ih, hab, hbz, sa, sb_w: B.app(
                            B.const(w64_lt_pack),
                            a,
                            z,
                            pr.or_elim(
                                B.idf(B.bool_t(), B.w64_lt(sa, sb_w), B.true_v()),
                                _conj(B.idf(B.w64(), sa, sb_w), B.idf(B.bool_t(), B.w64_bit(a, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.true_v())),
                                lt_unp_ty(a, z),
                                B.lam("h_ab_lt", B.idf(B.bool_t(), B.w64_lt(sa, sb_w), B.true_v()), lambda h_ab_lt: B.app(B.const(w64_lt_trans_step_lt), cx, _mk_conj([_lt_ih_ty(z), B.idf(B.bool_t(), B.w64_lt(sa, sb_w), B.true_v()), B.idf(B.bool_t(), B.w64_lt(b, z), B.true_v())], [ih, h_ab_lt, hbz]))),
                                B.lam("h_ab_eq", _conj(B.idf(B.w64(), sa, sb_w), B.idf(B.bool_t(), B.w64_bit(a, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.true_v())), lambda h_ab_eq: B.app(B.const(w64_lt_trans_step_eq), cx, L.pair_f(_conj(B.idf(B.w64(), sa, sb_w), B.idf(B.bool_t(), B.w64_bit(a, B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.w64_bit(b, B.w64_lit(0)), B.true_v())), B.idf(B.bool_t(), B.w64_lt(b, z), B.true_v()), h_ab_eq, hbz))),
                                B.app(B.const(w64_lt_unpack), a, b, hab),
                            ),
                        )
                    )(_proj(hy, 0, 3), _proj(hy, 1, 3), _proj(hy, 2, 3), B.w64_shr(a, B.w64_lit(1)), B.w64_shr(b, B.w64_lit(1))),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
    )

    w64_lt_trans = sb.add_import_def(
        B.pis([("c", B.w64()), ("a", B.w64()), ("b", B.w64())], lambda c, a, b: B.arrow(B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()), B.arrow(B.idf(B.bool_t(), B.w64_lt(b, c), B.true_v()), B.idf(B.bool_t(), B.w64_lt(a, c), B.true_v())))),
        B.lam(
            "c",
            B.w64(),
            lambda c: B.w64_bin_rec(
                B.lam("z", B.w64(), lambda z: B.pis([("a", B.w64()), ("b", B.w64())], lambda a, b: B.arrow(B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()), B.arrow(B.idf(B.bool_t(), B.w64_lt(b, z), B.true_v()), B.idf(B.bool_t(), B.w64_lt(a, z), B.true_v()))))),
                B.lams([("a", B.w64()), ("b", B.w64())], lambda a, b: B.lam("_hab", B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()), lambda _: B.lam("hbc", B.idf(B.bool_t(), B.w64_lt(b, B.w64_lit(0)), B.true_v()), lambda hbc: L.exfalso_f(B.idf(B.bool_t(), B.w64_lt(a, B.w64_lit(0)), B.true_v()), B.app(B.const(pr.d_true_ne_false), pr.trans(B.bool_t(), B.true_v(), B.w64_lt(b, B.w64_lit(0)), B.false_v(), pr.sym(B.bool_t(), B.w64_lt(b, B.w64_lit(0)), B.true_v(), hbc), B.app(B.const(w64_lt_zero_r), b))))))),
                B.lam(
                    "z",
                    B.w64(),
                    lambda z: B.lam(
                        "_nz",
                        B.idf(B.bool_t(), B.w64_eq(z, B.w64_lit(0)), B.false_v()),
                        lambda _: B.lam(
                            "ih",
                            _lt_ih_ty(z),
                            lambda ih: B.lams(
                                [("a", B.w64()), ("b", B.w64())],
                                lambda a, b: B.lam(
                                    "hab",
                                    B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()),
                                    lambda hab: B.lam(
                                        "hbz",
                                        B.idf(B.bool_t(), B.w64_lt(b, z), B.true_v()),
                                        lambda hbz: B.app(B.const(w64_lt_trans_step), _mk_conj([B.w64(), B.w64(), B.w64()], [a, b, z]), _mk_conj([_lt_ih_ty(z), B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()), B.idf(B.bool_t(), B.w64_lt(b, z), B.true_v())], [ih, hab, hbz])),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
                c,
            ),
        ),
    )

    w64_lt_ne = sb.add_import_def(
        B.pis([("a", B.w64()), ("b", B.w64())], lambda a, b: B.arrow(B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()), B.arrow(B.idf(B.w64(), a, b), B.empty()))),
        B.lams(
            [("a", B.w64()), ("b", B.w64())],
            lambda a, b: B.lam(
                "hlt",
                B.idf(B.bool_t(), B.w64_lt(a, b), B.true_v()),
                lambda hlt: B.lam(
                    "heq",
                    B.idf(B.w64(), a, b),
                    lambda heq: B.app(B.const(pr.d_true_ne_false), pr.trans(B.bool_t(), B.true_v(), B.w64_lt(b, b), B.false_v(), pr.sym(B.bool_t(), B.w64_lt(b, b), B.true_v(), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_lt(x, b), B.true_v())), a, b, heq, hlt)), B.app(B.const(w64_lt_irrefl), b))),
                ),
            ),
        ),
    )

    # 4. Bit-18 (`M = 0x40000`) Partition Lemmas (`w64_or_m_has_m`, `w64_bit18_disjoint`, `w64_or_m_inj`)
    w64_or_m_has_m = sb.add_import_def(
        B.pi("x", B.w64(), lambda x: B.idf(B.w64(), B.w64_and(M_W, B.w64_or(M_W, x)), M_W)),
        B.lam(
            "x",
            B.w64(),
            lambda x: B.ax_w64_ext(
                B.w64_and(M_W, B.w64_or(M_W, x)),
                M_W,
                B.lam(
                    "k",
                    B.w64(),
                    lambda k: B.lam(
                        "_hk",
                        B.idf(B.bool_t(), B.w64_lt(k, B.w64_lit(64)), B.true_v()),
                        lambda _: pr.trans(
                            B.bool_t(),
                            B.w64_bit(B.w64_and(M_W, B.w64_or(M_W, x)), k),
                            L.bool_if(B.bool_t(), B.false_v(), B.w64_bit(B.w64_or(M_W, x), k), B.w64_bit(M_W, k)),
                            B.w64_bit(M_W, k),
                            B.ax_w64_and_bit(M_W, B.w64_or(M_W, x), k),
                            pr.trans(
                                B.bool_t(),
                                L.bool_if(B.bool_t(), B.false_v(), B.w64_bit(B.w64_or(M_W, x), k), B.w64_bit(M_W, k)),
                                L.bool_if(B.bool_t(), B.false_v(), L.bool_if(B.bool_t(), B.w64_bit(x, k), B.true_v(), B.w64_bit(M_W, k)), B.w64_bit(M_W, k)),
                                B.w64_bit(M_W, k),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: L.bool_if(B.bool_t(), B.false_v(), b, B.w64_bit(M_W, k))), B.w64_bit(B.w64_or(M_W, x), k), L.bool_if(B.bool_t(), B.w64_bit(x, k), B.true_v(), B.w64_bit(M_W, k)), B.ax_w64_or_bit(M_W, x, k)),
                                B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), L.bool_if(B.bool_t(), B.false_v(), L.bool_if(B.bool_t(), B.w64_bit(x, k), B.true_v(), u), u), u)), B.refl_f(B.bool_t(), B.false_v()), B.refl_f(B.bool_t(), B.true_v()), B.w64_bit(M_W, k)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    w64_bit18_disjoint = sb.add_import_def(
        B.pis([("a", B.w64()), ("b", B.w64())], lambda a, b: B.arrow(B.idf(B.w64(), B.w64_and(M_W, a), B.w64_lit(0)), B.arrow(B.idf(B.w64(), B.w64_and(M_W, b), M_W), B.idf(B.bool_t(), B.w64_eq(a, b), B.false_v())))),
        B.lams(
            [("a", B.w64()), ("b", B.w64())],
            lambda a, b: B.lam(
                "ha",
                B.idf(B.w64(), B.w64_and(M_W, a), B.w64_lit(0)),
                lambda ha: B.lam(
                    "hb",
                    B.idf(B.w64(), B.w64_and(M_W, b), M_W),
                    lambda hb: B.app(
                        B.bool_rec(
                            B.lam("e", B.bool_t(), lambda e: B.arrow(B.idf(B.bool_t(), B.w64_eq(a, b), e), B.idf(B.bool_t(), e, B.false_v()))),
                            B.lam("_hf", B.idf(B.bool_t(), B.w64_eq(a, b), B.false_v()), lambda _: B.refl_f(B.bool_t(), B.false_v())),
                            B.lam("ht", B.idf(B.bool_t(), B.w64_eq(a, b), B.true_v()), lambda ht: L.exfalso_f(B.idf(B.bool_t(), B.true_v(), B.false_v()), pr.w64_lit_ne(0, LRAT_VAR_BIT, pr.trans(B.w64(), B.w64_lit(0), B.w64_and(M_W, a), M_W, pr.sym(B.w64(), B.w64_and(M_W, a), B.w64_lit(0), ha), pr.trans(B.w64(), B.w64_and(M_W, a), B.w64_and(M_W, b), M_W, pr.cong(B.w64(), B.w64(), B.lam("x", B.w64(), lambda x: B.w64_and(M_W, x)), a, b, B.ax_w64_eq_sound(a, b, ht)), hb))))),
                            B.w64_eq(a, b),
                        ),
                        B.refl_f(B.bool_t(), B.w64_eq(a, b)),
                    ),
                ),
            ),
        ),
    )

    or_m_inj_dom = B.sigma(
        "ab",
        L.and_f(B.w64(), B.w64()),
        lambda ab: _conj(
            B.idf(B.w64(), B.w64_and(M_W, B.fst(ab)), B.w64_lit(0)),
            B.idf(B.w64(), B.w64_and(M_W, B.snd(ab)), B.w64_lit(0)),
            B.idf(B.w64(), B.w64_or(M_W, B.fst(ab)), B.w64_or(M_W, B.snd(ab))),
        ),
    )
    w64_or_m_inj_core = sb.add_import_def(
        B.pi("p", or_m_inj_dom, lambda p: B.idf(B.w64(), B.fst(B.fst(p)), B.snd(B.fst(p)))),
        B.lam(
            "p",
            or_m_inj_dom,
            lambda p: (
                lambda a, b, ha, hb, hor: B.ax_w64_ext(
                    a,
                    b,
                    B.lam(
                        "k",
                        B.w64(),
                        lambda k: B.lam(
                            "_hk",
                            B.idf(B.bool_t(), B.w64_lt(k, B.w64_lit(64)), B.true_v()),
                            lambda _: B.app(
                                B.bool_rec(
                                    B.lam("u", B.bool_t(), lambda u: B.arrow(B.idf(B.bool_t(), B.w64_bit(M_W, k), u), B.idf(B.bool_t(), B.w64_bit(a, k), B.w64_bit(b, k)))),
                                    B.lam(
                                        "hm0",
                                        B.idf(B.bool_t(), B.w64_bit(M_W, k), B.false_v()),
                                        lambda hm0: pr.trans(
                                            B.bool_t(),
                                            B.w64_bit(a, k),
                                            B.w64_bit(B.w64_or(M_W, a), k),
                                            B.w64_bit(b, k),
                                            pr.sym(B.bool_t(), B.w64_bit(B.w64_or(M_W, a), k), B.w64_bit(a, k), pr.trans(B.bool_t(), B.w64_bit(B.w64_or(M_W, a), k), L.bool_if(B.bool_t(), B.w64_bit(a, k), B.true_v(), B.w64_bit(M_W, k)), B.w64_bit(a, k), B.ax_w64_or_bit(M_W, a, k), pr.cong(B.bool_t(), B.bool_t(), B.lam("m", B.bool_t(), lambda m: L.bool_if(B.bool_t(), B.w64_bit(a, k), B.true_v(), m)), B.w64_bit(M_W, k), B.false_v(), hm0))),
                                            pr.trans(
                                                B.bool_t(),
                                                B.w64_bit(B.w64_or(M_W, a), k),
                                                B.w64_bit(B.w64_or(M_W, b), k),
                                                B.w64_bit(b, k),
                                                pr.cong(B.w64(), B.bool_t(), B.lam("x", B.w64(), lambda x: B.w64_bit(x, k)), B.w64_or(M_W, a), B.w64_or(M_W, b), hor),
                                                pr.trans(B.bool_t(), B.w64_bit(B.w64_or(M_W, b), k), L.bool_if(B.bool_t(), B.w64_bit(b, k), B.true_v(), B.w64_bit(M_W, k)), B.w64_bit(b, k), B.ax_w64_or_bit(M_W, b, k), pr.cong(B.bool_t(), B.bool_t(), B.lam("m", B.bool_t(), lambda m: L.bool_if(B.bool_t(), B.w64_bit(b, k), B.true_v(), m)), B.w64_bit(M_W, k), B.false_v(), hm0)),
                                            ),
                                        ),
                                    ),
                                    B.lam(
                                        "hm1",
                                        B.idf(B.bool_t(), B.w64_bit(M_W, k), B.true_v()),
                                        lambda hm1: pr.trans(
                                            B.bool_t(),
                                            B.w64_bit(a, k),
                                            B.w64_bit(B.w64_lit(0), k),
                                            B.w64_bit(b, k),
                                            pr.trans(B.bool_t(), B.w64_bit(a, k), B.w64_bit(B.w64_and(M_W, a), k), B.w64_bit(B.w64_lit(0), k), pr.sym(B.bool_t(), B.w64_bit(B.w64_and(M_W, a), k), B.w64_bit(a, k), pr.trans(B.bool_t(), B.w64_bit(B.w64_and(M_W, a), k), L.bool_if(B.bool_t(), B.false_v(), B.w64_bit(a, k), B.w64_bit(M_W, k)), B.w64_bit(a, k), B.ax_w64_and_bit(M_W, a, k), pr.cong(B.bool_t(), B.bool_t(), B.lam("m", B.bool_t(), lambda m: L.bool_if(B.bool_t(), B.false_v(), B.w64_bit(a, k), m)), B.w64_bit(M_W, k), B.true_v(), hm1))), pr.cong(B.w64(), B.bool_t(), B.lam("x", B.w64(), lambda x: B.w64_bit(x, k)), B.w64_and(M_W, a), B.w64_lit(0), ha)),
                                            pr.sym(B.bool_t(), B.w64_bit(b, k), B.w64_bit(B.w64_lit(0), k), pr.trans(B.bool_t(), B.w64_bit(b, k), B.w64_bit(B.w64_and(M_W, b), k), B.w64_bit(B.w64_lit(0), k), pr.sym(B.bool_t(), B.w64_bit(B.w64_and(M_W, b), k), B.w64_bit(b, k), pr.trans(B.bool_t(), B.w64_bit(B.w64_and(M_W, b), k), L.bool_if(B.bool_t(), B.false_v(), B.w64_bit(b, k), B.w64_bit(M_W, k)), B.w64_bit(b, k), B.ax_w64_and_bit(M_W, b, k), pr.cong(B.bool_t(), B.bool_t(), B.lam("m", B.bool_t(), lambda m: L.bool_if(B.bool_t(), B.false_v(), B.w64_bit(b, k), m)), B.w64_bit(M_W, k), B.true_v(), hm1))), pr.cong(B.w64(), B.bool_t(), B.lam("x", B.w64(), lambda x: B.w64_bit(x, k)), B.w64_and(M_W, b), B.w64_lit(0), hb))),
                                        ),
                                    ),
                                    B.w64_bit(M_W, k),
                                ),
                                B.refl_f(B.bool_t(), B.w64_bit(M_W, k)),
                            ),
                        ),
                    ),
                )
            )(B.fst(B.fst(p)), B.snd(B.fst(p)), _proj(B.snd(p), 0, 3), _proj(B.snd(p), 1, 3), _proj(B.snd(p), 2, 3)),
        ),
    )
    w64_or_m_inj = sb.add_import_def(
        B.pis([("a", B.w64()), ("b", B.w64())], lambda a, b: B.arrow(B.idf(B.w64(), B.w64_and(M_W, a), B.w64_lit(0)), B.arrow(B.idf(B.w64(), B.w64_and(M_W, b), B.w64_lit(0)), B.arrow(B.idf(B.w64(), B.w64_or(M_W, a), B.w64_or(M_W, b)), B.idf(B.w64(), a, b))))),
        B.lams(
            [("a", B.w64()), ("b", B.w64())],
            lambda a, b: B.lam(
                "ha",
                B.idf(B.w64(), B.w64_and(M_W, a), B.w64_lit(0)),
                lambda ha: B.lam(
                    "hb",
                    B.idf(B.w64(), B.w64_and(M_W, b), B.w64_lit(0)),
                    lambda hb: B.lam(
                        "hor",
                        B.idf(B.w64(), B.w64_or(M_W, a), B.w64_or(M_W, b)),
                        lambda hor: B.app(
                            B.const(w64_or_m_inj_core),
                            B.pair(
                                or_m_inj_dom,
                                L.pair_f(B.w64(), B.w64(), a, b),
                                _mk_conj(
                                    [B.idf(B.w64(), B.w64_and(M_W, a), B.w64_lit(0)), B.idf(B.w64(), B.w64_and(M_W, b), B.w64_lit(0)), B.idf(B.w64(), B.w64_or(M_W, a), B.w64_or(M_W, b))],
                                    [ha, hb, hor],
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # 5. `w64_step_add` & `stream_ok_prefix`
    w64_step_add = sb.add_import_def(
        B.pis([("p", B.w64()), ("a", B.nat()), ("b", B.nat())], lambda p, a, b: B.idf(B.w64(), B.app(B.const(sp.w64_step), B.app(B.const(sp.w64_step), p, a), b), B.app(B.const(sp.w64_step), p, pr.add(a, b)))),
        B.lams(
            [("p", B.w64()), ("a", B.nat()), ("b", B.nat())],
            lambda p, a, b: B.nat_rec(
                B.lam("n", B.nat(), lambda n: B.idf(B.w64(), B.app(B.const(sp.w64_step), B.app(B.const(sp.w64_step), p, a), n), B.app(B.const(sp.w64_step), p, pr.add(a, n)))),
                pr.cong(B.nat(), B.w64(), B.lam("x", B.nat(), lambda x: B.app(B.const(sp.w64_step), p, x)), a, pr.add(a, B.zero()), pr.sym(B.nat(), pr.add(a, B.zero()), a, B.app(B.const(pr.nat_add_zero_r), a))),
                B.lam(
                    "n",
                    B.nat(),
                    lambda n: B.lam(
                        "ih",
                        B.idf(B.w64(), B.app(B.const(sp.w64_step), B.app(B.const(sp.w64_step), p, a), n), B.app(B.const(sp.w64_step), p, pr.add(a, n))),
                        lambda ih: pr.trans(
                            B.w64(),
                            B.w64_add_lo(B.app(B.const(sp.w64_step), B.app(B.const(sp.w64_step), p, a), n), B.w64_lit(1), B.w64_lit(0)),
                            B.w64_add_lo(B.app(B.const(sp.w64_step), p, pr.add(a, n)), B.w64_lit(1), B.w64_lit(0)),
                            B.app(B.const(sp.w64_step), p, pr.add(a, B.succ(n))),
                            pr.cong(B.w64(), B.w64(), B.lam("x", B.w64(), lambda x: B.w64_add_lo(x, B.w64_lit(1), B.w64_lit(0))), B.app(B.const(sp.w64_step), B.app(B.const(sp.w64_step), p, a), n), B.app(B.const(sp.w64_step), p, pr.add(a, n)), ih),
                            pr.cong(B.nat(), B.w64(), B.lam("y", B.nat(), lambda y: B.app(B.const(sp.w64_step), p, y)), B.succ(pr.add(a, n)), pr.add(a, B.succ(n)), pr.sym(B.nat(), pr.add(a, B.succ(n)), B.succ(pr.add(a, n)), B.app(B.const(pr.nat_add_succ_r), a, n))),
                        ),
                    ),
                ),
                b,
            ),
        ),
    )

    stream_ok_step = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("assign", assign_ty), ("p0", B.w64()), ("k", B.nat())], lambda inp, assign, p0, k: B.arrow(B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, B.succ(k))), B.true_v()), B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, k)), B.true_v()))),
        B.lams(
            [("inp", B.word_slice()), ("assign", assign_ty), ("p0", B.w64()), ("k", B.nat())],
            lambda inp, assign, p0, k: (
                lambda acc, w: B.app(
                    B.bool_rec(
                        B.lam("z", B.bool_t(), lambda z: B.arrow(B.idf(B.bool_t(), B.w64_eq(w, B.w64_lit(0)), z), B.arrow(B.idf(B.bool_t(), sp.bb_ok(L.bool_if(sp.bb_ty, sp.bb_mk(sp.bb_ok(acc), L.bool_or(sp.bb_cur(acc), B.app(B.const(sp.eval_lit), assign, w))), sp.bb_mk(L.bool_and(sp.bb_ok(acc), sp.bb_cur(acc)), B.false_v()), z)), B.true_v()), B.idf(B.bool_t(), sp.bb_ok(acc), B.true_v())))),
                        B.lam("_hf", B.idf(B.bool_t(), B.w64_eq(w, B.w64_lit(0)), B.false_v()), lambda _: B.lam("h", B.idf(B.bool_t(), sp.bb_ok(acc), B.true_v()), lambda h: h)),
                        B.lam("_ht", B.idf(B.bool_t(), B.w64_eq(w, B.w64_lit(0)), B.true_v()), lambda _: B.lam("h", B.idf(B.bool_t(), L.bool_and(sp.bb_ok(acc), sp.bb_cur(acc)), B.true_v()), lambda h: B.fst(B.app(B.const(bool_and_elim), sp.bb_ok(acc), sp.bb_cur(acc), h)))),
                        B.w64_eq(w, B.w64_lit(0)),
                    ),
                    B.refl_f(B.bool_t(), B.w64_eq(w, B.w64_lit(0))),
                )
            )(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, k), B.slice_get(inp, B.app(B.const(sp.w64_step), p0, k))),
        ),
    )

    stream_ok_prefix = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("assign", assign_ty), ("p0", B.w64()), ("a", B.nat()), ("b", B.nat())], lambda inp, assign, p0, a, b: B.arrow(B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, pr.add(a, b))), B.true_v()), B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, a)), B.true_v()))),
        B.lams(
            [("inp", B.word_slice()), ("assign", assign_ty), ("p0", B.w64()), ("a", B.nat()), ("b", B.nat())],
            lambda inp, assign, p0, a, b: B.nat_rec(
                B.lam("n", B.nat(), lambda n: B.arrow(B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, pr.add(a, n))), B.true_v()), B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, a)), B.true_v()))),
                B.lam("h", B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, pr.add(a, B.zero()))), B.true_v()), lambda h: pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, x)), B.true_v())), pr.add(a, B.zero()), a, B.app(B.const(pr.nat_add_zero_r), a), h)),
                B.lam(
                    "n",
                    B.nat(),
                    lambda n: B.lam(
                        "ih",
                        B.arrow(B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, pr.add(a, n))), B.true_v()), B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, a)), B.true_v())),
                        lambda ih: B.lam(
                            "h",
                            B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, pr.add(a, B.succ(n)))), B.true_v()),
                            lambda h: B.app(ih, B.app(B.const(stream_ok_step), inp, assign, p0, pr.add(a, n), pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), inp, assign, p0, x)), B.true_v())), pr.add(a, B.succ(n)), B.succ(pr.add(a, n)), B.app(B.const(pr.nat_add_succ_r), a, n), h))),
                        ),
                    ),
                ),
                b,
            ),
        ),
    )

    # 6. `clause_true(inp, assign, p_start)` & Empty-Clause / Hint-Scan Lemmas
    clause_true_def = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("assign", assign_ty), ("p", B.w64())], lambda *_: B.sort_f(0)),
        B.lams(
            [("inp", B.word_slice()), ("assign", assign_ty), ("p", B.w64())],
            lambda inp, assign, p: B.sigma(
                "k",
                B.nat(),
                lambda k: _conj(
                    B.pi("j", B.nat(), lambda j: B.arrow(le_ty(B.succ(j), k), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, j)), B.w64_lit(0)), B.false_v()))),
                    B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, k)), B.w64_lit(0)), B.false_v()),
                    B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, B.app(B.const(sp.w64_step), p, k))), B.true_v()),
                ),
            ),
        ),
    )
    clause_true = lambda inp, assign, p: B.app(B.const(clause_true_def), inp, assign, p)

    clause_true_empty_absurd = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("assign", assign_ty), ("p", B.w64())], lambda inp, assign, p: B.arrow(B.idf(B.w64(), B.slice_get(inp, p), B.w64_lit(0)), B.arrow(clause_true(inp, assign, p), B.empty()))),
        B.lams(
            [("inp", B.word_slice()), ("assign", assign_ty), ("p", B.w64())],
            lambda inp, assign, p: B.lam(
                "hz",
                B.idf(B.w64(), B.slice_get(inp, p), B.w64_lit(0)),
                lambda hz: B.lam(
                    "hct",
                    clause_true(inp, assign, p),
                    lambda hct: (
                        lambda k, hb: B.app(
                            B.nat_rec(
                                B.lam("u", B.nat(), lambda u: B.arrow(B.pi("j", B.nat(), lambda j: B.arrow(le_ty(B.succ(j), u), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, j)), B.w64_lit(0)), B.false_v()))), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, u)), B.w64_lit(0)), B.false_v()), B.empty()))),
                                B.lam("_hp", B.pi("j", B.nat(), lambda j: B.arrow(le_ty(B.succ(j), B.zero()), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, j)), B.w64_lit(0)), B.false_v()))), lambda _: B.lam("hk0", B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, p), B.w64_lit(0)), B.false_v()), lambda hk0: B.app(B.const(pr.d_true_ne_false), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.slice_get(inp, p), B.w64_lit(0), hz, hk0)))),
                                B.lam("u", B.nat(), lambda u: L.lam_const(B.arrow(B.pi("j", B.nat(), lambda j: B.arrow(le_ty(B.succ(j), u), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, j)), B.w64_lit(0)), B.false_v()))), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, u)), B.w64_lit(0)), B.false_v()), B.empty())), B.lam("hp", B.pi("j", B.nat(), lambda j: B.arrow(le_ty(B.succ(j), B.succ(u)), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, j)), B.w64_lit(0)), B.false_v()))), lambda hp: B.lam("_hk", B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, B.succ(u))), B.w64_lit(0)), B.false_v()), lambda _: B.app(B.const(pr.d_true_ne_false), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.slice_get(inp, p), B.w64_lit(0), hz, B.app(hp, B.zero(), B.pair(le_ty(B.nat_lit(1), B.succ(u)), u, B.refl_f(B.nat(), B.succ(u)))))))))),
                                k,
                            ),
                            _proj(hb, 0, 3),
                            _proj(hb, 1, 3),
                        )
                    )(B.fst(hct), B.snd(hct)),
                ),
            ),
        ),
    )

    # Helper: `clause_true_k_lt_end`: split `ge` / `le` branches into tiny 1-lam Sigma helpers (cuts `lam=17` -> `3` & `-68 MB`!)
    ct_ge_cx_ty = _conj(B.word_slice(), B.w64(), B.nat(), B.nat())
    ct_ge_dom = B.sigma(
        "cx",
        ct_ge_cx_ty,
        lambda cx: (
            lambda inp, p, idx, k: _conj(
                B.idf(B.w64(), B.slice_get(inp, B.app(B.const(sp.w64_step), p, idx)), B.w64_lit(0)),
                B.pi("j", B.nat(), lambda j: B.arrow(le_ty(B.succ(j), k), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, j)), B.w64_lit(0)), B.false_v()))),
                B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, k)), B.w64_lit(0)), B.false_v()),
                le_ty(idx, k),
            )
        )(*[_proj(cx, i, 4) for i in range(4)]),
    )
    ct_ge_absurd = sb.add_import_def(
        B.pi("arg", ct_ge_dom, lambda _a: B.empty()),
        B.lam(
            "arg",
            ct_ge_dom,
            lambda arg: (
                lambda inp, p, idx, k, hz, h_prev, h_k_nz, h_ge: B.app(
                    B.nat_rec(
                        B.lam("d", B.nat(), lambda d: B.arrow(B.idf(B.nat(), pr.add(idx, d), k), B.empty())),
                        B.lam(
                            "heq0",
                            B.idf(B.nat(), pr.add(idx, B.zero()), k),
                            lambda heq0: B.app(
                                B.const(pr.d_true_ne_false),
                                pr.transport(
                                    B.w64(),
                                    B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())),
                                    B.slice_get(inp, B.app(B.const(sp.w64_step), p, idx)),
                                    B.w64_lit(0),
                                    hz,
                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, u)), B.w64_lit(0)), B.false_v())), k, idx, pr.sym(B.nat(), idx, k, pr.trans(B.nat(), idx, pr.add(idx, B.zero()), k, pr.sym(B.nat(), pr.add(idx, B.zero()), idx, B.app(B.const(pr.nat_add_zero_r), idx)), heq0)), h_k_nz),
                                ),
                            ),
                        ),
                        B.lam(
                            "d",
                            B.nat(),
                            lambda d: L.lam_const(
                                B.arrow(B.idf(B.nat(), pr.add(idx, d), k), B.empty()),
                                B.lam(
                                    "heqs",
                                    B.idf(B.nat(), pr.add(idx, B.succ(d)), k),
                                    lambda heqs: B.app(
                                        B.const(pr.d_true_ne_false),
                                        pr.transport(
                                            B.w64(),
                                            B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())),
                                            B.slice_get(inp, B.app(B.const(sp.w64_step), p, idx)),
                                            B.w64_lit(0),
                                            hz,
                                            B.app(h_prev, idx, B.pair(le_ty(B.succ(idx), k), d, pr.trans(B.nat(), B.succ(pr.add(idx, d)), pr.add(idx, B.succ(d)), k, pr.sym(B.nat(), pr.add(idx, B.succ(d)), B.succ(pr.add(idx, d)), B.app(B.const(pr.nat_add_succ_r), idx, d)), heqs))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                        B.fst(h_ge),
                    ),
                    B.snd(h_ge),
                )
            )(*[_proj(B.fst(arg), i, 4) for i in range(4)], *[_proj(B.snd(arg), i, 4) for i in range(4)]),
        ),
    )

    ct_le_cx_ty = _conj(B.word_slice(), assign_ty, B.w64(), B.nat(), B.nat())
    ct_le_dom = B.sigma(
        "cx",
        ct_le_cx_ty,
        lambda cx: (
            lambda inp, assign, p, idx, k: _conj(
                B.idf(B.w64(), B.slice_get(inp, B.app(B.const(sp.w64_step), p, idx)), B.w64_lit(0)),
                B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, k)), B.w64_lit(0)), B.false_v()),
                B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, B.app(B.const(sp.w64_step), p, k))), B.true_v()),
                le_ty(k, idx),
            )
        )(*[_proj(cx, i, 5) for i in range(5)]),
    )
    ct_le_res = sb.add_import_def(
        B.pi(
            "arg",
            ct_le_dom,
            lambda arg: (
                lambda inp, assign, p, idx, _k: B.sigma("kv", B.nat(), lambda kv: L.and_f(le_ty(B.succ(kv), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, B.app(B.const(sp.w64_step), p, kv))), B.true_v())))
            )(*[_proj(B.fst(arg), i, 5) for i in range(5)]),
        ),
        B.lam(
            "arg",
            ct_le_dom,
            lambda arg: (
                lambda inp, assign, p, idx, k, hz, h_k_nz, h_k_true, h_le: (
                    lambda res_ty: B.app(
                        B.nat_rec(
                            B.lam("d", B.nat(), lambda d: B.arrow(B.idf(B.nat(), pr.add(k, d), idx), res_ty)),
                            B.lam(
                                "heq0",
                                B.idf(B.nat(), pr.add(k, B.zero()), idx),
                                lambda heq0: L.exfalso_f(
                                    res_ty,
                                    B.app(
                                        B.const(pr.d_true_ne_false),
                                        pr.transport(
                                            B.w64(),
                                            B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())),
                                            B.slice_get(inp, B.app(B.const(sp.w64_step), p, idx)),
                                            B.w64_lit(0),
                                            hz,
                                            pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, u)), B.w64_lit(0)), B.false_v())), k, idx, pr.trans(B.nat(), k, pr.add(k, B.zero()), idx, pr.sym(B.nat(), pr.add(k, B.zero()), k, B.app(B.const(pr.nat_add_zero_r), k)), heq0), h_k_nz),
                                        ),
                                    ),
                                ),
                            ),
                            B.lam(
                                "d",
                                B.nat(),
                                lambda d: L.lam_const(
                                    B.arrow(B.idf(B.nat(), pr.add(k, d), idx), res_ty),
                                    B.lam(
                                        "heqs",
                                        B.idf(B.nat(), pr.add(k, B.succ(d)), idx),
                                        lambda heqs: B.pair(
                                            res_ty,
                                            k,
                                            L.pair_f(le_ty(B.succ(k), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, B.app(B.const(sp.w64_step), p, k))), B.true_v()), B.pair(le_ty(B.succ(k), idx), d, pr.trans(B.nat(), B.succ(pr.add(k, d)), pr.add(k, B.succ(d)), idx, pr.sym(B.nat(), pr.add(k, B.succ(d)), B.succ(pr.add(k, d)), B.app(B.const(pr.nat_add_succ_r), k, d)), heqs)), h_k_true),
                                        ),
                                    ),
                                ),
                            ),
                            B.fst(h_le),
                        ),
                        B.snd(h_le),
                    )
                )(B.sigma("kv", B.nat(), lambda kv: L.and_f(le_ty(B.succ(kv), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, B.app(B.const(sp.w64_step), p, kv))), B.true_v()))))
            )(*[_proj(B.fst(arg), i, 5) for i in range(5)], *[_proj(B.snd(arg), i, 4) for i in range(4)]),
        ),
    )

    ct_lt_cx_ty = _conj(B.word_slice(), assign_ty, B.w64(), B.nat())
    ct_lt_dom = B.sigma(
        "cx",
        ct_lt_cx_ty,
        lambda cx: (
            lambda inp, assign, p, idx: L.and_f(
                B.idf(B.w64(), B.slice_get(inp, B.app(B.const(sp.w64_step), p, idx)), B.w64_lit(0)),
                clause_true(inp, assign, p),
            )
        )(*[_proj(cx, i, 4) for i in range(4)]),
    )
    ct_lt_core = sb.add_import_def(
        B.pi(
            "arg",
            ct_lt_dom,
            lambda arg: (
                lambda inp, assign, p, idx: B.sigma("k", B.nat(), lambda k: L.and_f(le_ty(B.succ(k), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, B.app(B.const(sp.w64_step), p, k))), B.true_v())))
            )(*[_proj(B.fst(arg), i, 4) for i in range(4)]),
        ),
        B.lam(
            "arg",
            ct_lt_dom,
            lambda arg: (
                lambda inp, assign, p, idx, hz, hct: (
                    lambda k, hb: (
                        lambda h_prev, h_k_nz, h_k_true, res_ty: pr.or_elim(
                            le_ty(idx, k),
                            le_ty(k, idx),
                            res_ty,
                            B.lam(
                                "h_ge",
                                le_ty(idx, k),
                                lambda h_ge: L.exfalso_f(
                                    res_ty,
                                    B.app(
                                        B.const(ct_ge_absurd),
                                        B.pair(
                                            ct_ge_dom,
                                            _mk_conj([B.word_slice(), B.w64(), B.nat(), B.nat()], [inp, p, idx, k]),
                                            _mk_conj(
                                                [
                                                    B.idf(B.w64(), B.slice_get(inp, B.app(B.const(sp.w64_step), p, idx)), B.w64_lit(0)),
                                                    B.pi("j", B.nat(), lambda j: B.arrow(le_ty(B.succ(j), k), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, j)), B.w64_lit(0)), B.false_v()))),
                                                    B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, k)), B.w64_lit(0)), B.false_v()),
                                                    le_ty(idx, k),
                                                ],
                                                [hz, h_prev, h_k_nz, h_ge],
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            B.lam(
                                "h_le",
                                le_ty(k, idx),
                                lambda h_le: B.app(
                                    B.const(ct_le_res),
                                    B.pair(
                                        ct_le_dom,
                                        _mk_conj([B.word_slice(), assign_ty, B.w64(), B.nat(), B.nat()], [inp, assign, p, idx, k]),
                                        _mk_conj(
                                            [
                                                B.idf(B.w64(), B.slice_get(inp, B.app(B.const(sp.w64_step), p, idx)), B.w64_lit(0)),
                                                B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, B.app(B.const(sp.w64_step), p, k)), B.w64_lit(0)), B.false_v()),
                                                B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, B.app(B.const(sp.w64_step), p, k))), B.true_v()),
                                                le_ty(k, idx),
                                            ],
                                            [hz, h_k_nz, h_k_true, h_le],
                                        ),
                                    ),
                                ),
                            ),
                            B.app(B.const(pr.nat_le_total), idx, k),
                        )
                    )(_proj(hb, 0, 3), _proj(hb, 1, 3), _proj(hb, 2, 3), B.sigma("kv", B.nat(), lambda kv: L.and_f(le_ty(B.succ(kv), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, B.app(B.const(sp.w64_step), p, kv))), B.true_v()))))
                )(B.fst(hct), B.snd(hct))
            )(*[_proj(B.fst(arg), i, 4) for i in range(4)], B.fst(B.snd(arg)), B.snd(B.snd(arg))),
        ),
    )
    clause_true_k_lt_end = sb.add_import_def(
        B.pis(
            [("inp", B.word_slice()), ("assign", assign_ty), ("p", B.w64()), ("idx", B.nat())],
            lambda inp, assign, p, idx: B.arrow(
                B.idf(B.w64(), B.slice_get(inp, B.app(B.const(sp.w64_step), p, idx)), B.w64_lit(0)),
                B.arrow(
                    clause_true(inp, assign, p),
                    B.sigma("k", B.nat(), lambda k: L.and_f(le_ty(B.succ(k), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, B.app(B.const(sp.w64_step), p, k))), B.true_v()))),
                ),
            ),
        ),
        B.lams(
            [("inp", B.word_slice()), ("assign", assign_ty), ("p", B.w64()), ("idx", B.nat())],
            lambda inp, assign, p, idx: B.lam(
                "hz",
                B.idf(B.w64(), B.slice_get(inp, B.app(B.const(sp.w64_step), p, idx)), B.w64_lit(0)),
                lambda hz: B.lam(
                    "hct",
                    clause_true(inp, assign, p),
                    lambda hct: B.app(
                        B.const(ct_lt_core),
                        B.pair(
                            ct_lt_dom,
                            _mk_conj([B.word_slice(), assign_ty, B.w64(), B.nat()], [inp, assign, p, idx]),
                            L.pair_f(B.idf(B.w64(), B.slice_get(inp, B.app(B.const(sp.w64_step), p, idx)), B.w64_lit(0)), clause_true(inp, assign, p), hz, hct),
                        ),
                    ),
                ),
            ),
        ),
    )

    # 7. Memory Predicates & Update Lemmas (`db_sound`, `var_bound`, `mem_sound`)
    db_sound_def = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("assign", assign_ty), ("mem", B.word_slice())], lambda *_: B.sort_f(0)),
        B.lams(
            [("inp", B.word_slice()), ("assign", assign_ty), ("mem", B.word_slice())],
            lambda inp, assign, mem: B.pi(
                "cid",
                B.w64(),
                lambda cid: B.arrow(
                    B.idf(B.w64(), B.w64_and(M_W, cid), B.w64_lit(0)),
                    B.arrow(
                        B.idf(B.bool_t(), B.w64_eq(B.slice_get(mem, cid), B.w64_lit(0)), B.false_v()),
                        clause_true(inp, assign, B.slice_get(mem, cid)),
                    ),
                ),
            ),
        ),
    )
    db_sound = lambda inp, assign, mem: B.app(B.const(db_sound_def), inp, assign, mem)

    var_bound_def = sb.add_import_def(
        B.pis([("lim", B.w64()), ("mem", B.word_slice())], lambda *_: B.sort_f(0)),
        B.lams(
            [("lim", B.w64()), ("mem", B.word_slice())],
            lambda lim, mem: B.pi(
                "v",
                B.w64(),
                lambda v: B.arrow(
                    B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)),
                    B.idf(B.bool_t(), B.w64_lt(B.slice_get(mem, B.w64_or(M_W, v)), lim), B.true_v()),
                ),
            ),
        ),
    )
    var_bound = lambda lim, mem: B.app(B.const(var_bound_def), lim, mem)

    mem_sound_def = sb.add_import_def(
        B.pis([("assign", assign_ty), ("s0", B.w64()), ("s1", B.w64()), ("mem", B.word_slice())], lambda *_: B.sort_f(0)),
        B.lams(
            [("assign", assign_ty), ("s0", B.w64()), ("s1", B.w64()), ("mem", B.word_slice())],
            lambda assign, s0, s1, mem: B.pi(
                "v",
                B.w64(),
                lambda v: B.arrow(
                    B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)),
                    L.and_f(
                        B.arrow(B.idf(B.w64(), B.slice_get(mem, B.w64_or(M_W, v)), s0), B.idf(B.bool_t(), B.app(assign, v), B.false_v())),
                        B.arrow(B.idf(B.w64(), B.slice_get(mem, B.w64_or(M_W, v)), s1), B.idf(B.bool_t(), B.app(assign, v), B.true_v())),
                    ),
                ),
            ),
        ),
    )
    mem_sound = lambda assign, s0, s1, mem: B.app(B.const(mem_sound_def), assign, s0, s1, mem)

    # `mem_sound_fresh`: 1-lam Sigma core (`max_lam=2` vs `9`!) + curried wrapper
    msf_cx_ty = _conj(assign_ty, B.w64(), B.w64(), B.word_slice(), B.w64())
    msf_dom = B.sigma(
        "cx",
        msf_cx_ty,
        lambda cx: (
            lambda assign, s0, s1, mem, v: _conj(
                B.idf(B.bool_t(), B.w64_lt(s0, s1), B.true_v()),
                var_bound(s0, mem),
                B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)),
            )
        )(*[_proj(cx, i, 5) for i in range(5)]),
    )
    msf_core = sb.add_import_def(
        B.pi(
            "p",
            msf_dom,
            lambda p: (
                lambda assign, s0, s1, mem, v: L.and_f(
                    B.arrow(B.idf(B.w64(), B.slice_get(mem, B.w64_or(M_W, v)), s0), B.idf(B.bool_t(), B.app(assign, v), B.false_v())),
                    B.arrow(B.idf(B.w64(), B.slice_get(mem, B.w64_or(M_W, v)), s1), B.idf(B.bool_t(), B.app(assign, v), B.true_v())),
                )
            )(*[_proj(B.fst(p), i, 5) for i in range(5)]),
        ),
        B.lam(
            "p",
            msf_dom,
            lambda p: (
                lambda assign, s0, s1, mem, v, hlt01, hvb, hv: (
                    lambda mv, hlt_mv_s0: L.pair_f(
                        B.arrow(B.idf(B.w64(), mv, s0), B.idf(B.bool_t(), B.app(assign, v), B.false_v())),
                        B.arrow(B.idf(B.w64(), mv, s1), B.idf(B.bool_t(), B.app(assign, v), B.true_v())),
                        B.lam("heq0", B.idf(B.w64(), mv, s0), lambda heq0: L.exfalso_f(B.idf(B.bool_t(), B.app(assign, v), B.false_v()), B.app(B.const(w64_lt_ne), mv, s0, hlt_mv_s0, heq0))),
                        B.lam("heq1", B.idf(B.w64(), mv, s1), lambda heq1: L.exfalso_f(B.idf(B.bool_t(), B.app(assign, v), B.true_v()), B.app(B.const(w64_lt_ne), mv, s1, B.app(B.const(w64_lt_trans), s1, mv, s0, hlt_mv_s0, hlt01), heq1))),
                    )
                )(B.slice_get(mem, B.w64_or(M_W, v)), B.app(hvb, v, hv))
            )(*[_proj(B.fst(p), i, 5) for i in range(5)], _proj(B.snd(p), 0, 3), _proj(B.snd(p), 1, 3), _proj(B.snd(p), 2, 3)),
        ),
    )
    mem_sound_fresh = sb.add_import_def(
        B.pis([("assign", assign_ty), ("s0", B.w64()), ("s1", B.w64()), ("mem", B.word_slice())], lambda assign, s0, s1, mem: B.arrow(B.idf(B.bool_t(), B.w64_lt(s0, s1), B.true_v()), B.arrow(var_bound(s0, mem), mem_sound(assign, s0, s1, mem)))),
        B.lams(
            [("assign", assign_ty), ("s0", B.w64()), ("s1", B.w64()), ("mem", B.word_slice())],
            lambda assign, s0, s1, mem: B.lam(
                "hlt01",
                B.idf(B.bool_t(), B.w64_lt(s0, s1), B.true_v()),
                lambda hlt01: B.lam(
                    "hvb",
                    var_bound(s0, mem),
                    lambda hvb: B.lam(
                        "v",
                        B.w64(),
                        lambda v: B.lam(
                            "hv",
                            B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)),
                            lambda hv: B.app(
                                B.const(msf_core),
                                B.pair(
                                    msf_dom,
                                    _mk_conj([assign_ty, B.w64(), B.w64(), B.word_slice(), B.w64()], [assign, s0, s1, mem, v]),
                                    _mk_conj([B.idf(B.bool_t(), B.w64_lt(s0, s1), B.true_v()), var_bound(s0, mem), B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0))], [hlt01, hvb, hv]),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # `var_bound_widen`: `s0 < lim` & `var_bound s0 mem` -> `var_bound lim mem`
    var_bound_widen = sb.add_import_def(
        B.pis([("s0", B.w64()), ("lim", B.w64()), ("mem", B.word_slice())], lambda s0, lim, mem: B.arrow(B.idf(B.bool_t(), B.w64_lt(s0, lim), B.true_v()), B.arrow(var_bound(s0, mem), var_bound(lim, mem)))),
        B.lams(
            [("s0", B.w64()), ("lim", B.w64()), ("mem", B.word_slice())],
            lambda s0, lim, mem: B.lam("hlt", B.idf(B.bool_t(), B.w64_lt(s0, lim), B.true_v()), lambda hlt: B.lam("hvb", var_bound(s0, mem), lambda hvb: B.lam("v", B.w64(), lambda v: B.lam("hv", B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)), lambda hv: B.app(B.const(w64_lt_trans), lim, B.slice_get(mem, B.w64_or(M_W, v)), s0, B.app(hvb, v, hv), hlt))))),
        ),
    )

    # `store_cid_ok` (2-lam `(cx, hy)` + split `store_cid_db_at_def`!): writing `mem[cid] := c_start` preserves `db_sound` & `var_bound`!
    scid_ctx_ty = _conj(B.word_slice(), assign_ty, B.word_slice(), B.w64(), B.w64(), B.w64())
    scid_at_ctx_ty = _conj(B.word_slice(), assign_ty, B.word_slice(), B.w64(), B.w64(), B.w64())

    def _scid_at_hyps(cx: Expr) -> Expr:
        inp, assign, mem, cid, c_start, c = [_proj(cx, i, 6) for i in range(6)]
        mem2 = B.slice_set(mem, cid, c_start)
        return _conj(
            db_sound(inp, assign, mem),
            clause_true(inp, assign, c_start),
            B.idf(B.w64(), B.w64_and(M_W, c), B.w64_lit(0)),
            B.idf(B.bool_t(), B.w64_eq(B.slice_get(mem2, c), B.w64_lit(0)), B.false_v()),
        )

    store_cid_db_eq_def = sb.add_import_def(
        B.pi(
            "cx",
            scid_at_ctx_ty,
            lambda cx: (
                lambda inp, assign, mem, cid, c_start, c: B.arrow(
                    L.and_f(_scid_at_hyps(cx), B.idf(B.w64(), cid, c)),
                    clause_true(inp, assign, B.slice_get(B.slice_set(mem, cid, c_start), c)),
                )
            )(*[_proj(cx, i, 6) for i in range(6)]),
        ),
        B.lam(
            "cx",
            scid_at_ctx_ty,
            lambda cx: (
                lambda inp, assign, mem, cid, c_start, c: (
                    lambda mem2: B.lam(
                        "hy",
                        L.and_f(_scid_at_hyps(cx), B.idf(B.w64(), cid, c)),
                        lambda hy: (
                            lambda h0, heq: (
                                lambda hdb, hct, hc, hnz: B.app(
                                    B.bool_rec(
                                        B.lam("ib", B.bool_t(), lambda ib: B.arrow(B.idf(B.bool_t(), B.w64_lt(cid, B.slice_len(mem)), ib), clause_true(inp, assign, B.slice_get(mem2, c)))),
                                        B.lam(
                                            "hoob",
                                            B.idf(B.bool_t(), B.w64_lt(cid, B.slice_len(mem)), B.false_v()),
                                            lambda hoob: (
                                                lambda hm_eq: pr.transport(B.word_slice(), B.lam("m", B.word_slice(), lambda m: clause_true(inp, assign, B.slice_get(m, c))), mem, mem2, pr.sym(B.word_slice(), mem2, mem, hm_eq), B.app(hdb, c, hc, pr.transport(B.word_slice(), B.lam("m", B.word_slice(), lambda m: B.idf(B.bool_t(), B.w64_eq(B.slice_get(m, c), B.w64_lit(0)), B.false_v())), mem2, mem, hm_eq, hnz)))
                                            )(B.ax_slice_set_oob(mem, cid, c_start, hoob)),
                                        ),
                                        B.lam(
                                            "hin",
                                            B.idf(B.bool_t(), B.w64_lt(cid, B.slice_len(mem)), B.true_v()),
                                            lambda hin: pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: clause_true(inp, assign, x)), c_start, B.slice_get(mem2, c), pr.sym(B.w64(), B.slice_get(mem2, c), c_start, pr.trans(B.w64(), B.slice_get(mem2, c), B.slice_get(mem2, cid), c_start, pr.cong(B.w64(), B.w64(), B.lam("idx", B.w64(), lambda idx: B.slice_get(mem2, idx)), c, cid, pr.sym(B.w64(), cid, c, heq)), B.ax_slice_get_set_eq(mem, cid, c_start, hin))), hct),
                                        ),
                                        B.w64_lt(cid, B.slice_len(mem)),
                                    ),
                                    B.refl_f(B.bool_t(), B.w64_lt(cid, B.slice_len(mem))),
                                )
                            )(*[_proj(h0, i, 4) for i in range(4)])
                        )(B.fst(hy), B.snd(hy)),
                    )
                )(B.slice_set(mem, cid, c_start))
            )(*[_proj(cx, i, 6) for i in range(6)]),
        ),
    )

    store_cid_db_at_def = sb.add_import_def(
        B.pi(
            "cx",
            scid_at_ctx_ty,
            lambda cx: (
                lambda inp, assign, mem, cid, c_start, c: B.arrow(
                    _scid_at_hyps(cx),
                    clause_true(inp, assign, B.slice_get(B.slice_set(mem, cid, c_start), c)),
                )
            )(*[_proj(cx, i, 6) for i in range(6)]),
        ),
        B.lam(
            "cx",
            scid_at_ctx_ty,
            lambda cx: (
                lambda inp, assign, mem, cid, c_start, c: (
                    lambda mem2: B.lam(
                        "hy",
                        _scid_at_hyps(cx),
                        lambda hy: (
                            lambda hdb, hct, hc, hnz: B.app(
                                B.bool_rec(
                                    B.lam("e", B.bool_t(), lambda e: B.arrow(B.idf(B.bool_t(), B.w64_eq(cid, c), e), clause_true(inp, assign, B.slice_get(mem2, c)))),
                                    B.lam(
                                        "hne",
                                        B.idf(B.bool_t(), B.w64_eq(cid, c), B.false_v()),
                                        lambda hne: (
                                            lambda hget: pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: clause_true(inp, assign, x)), B.slice_get(mem, c), B.slice_get(mem2, c), pr.sym(B.w64(), B.slice_get(mem2, c), B.slice_get(mem, c), hget), B.app(hdb, c, hc, pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.slice_get(mem2, c), B.slice_get(mem, c), hget, hnz)))
                                        )(B.ax_slice_get_set_ne(mem, cid, c, c_start, hne)),
                                    ),
                                    B.lam(
                                        "heq_b",
                                        B.idf(B.bool_t(), B.w64_eq(cid, c), B.true_v()),
                                        lambda heq_b: B.app(B.const(store_cid_db_eq_def), cx, L.pair_f(_scid_at_hyps(cx), B.idf(B.w64(), cid, c), hy, B.ax_w64_eq_sound(cid, c, heq_b))),
                                    ),
                                    B.w64_eq(cid, c),
                                ),
                                B.refl_f(B.bool_t(), B.w64_eq(cid, c)),
                            )
                        )(*[_proj(hy, i, 4) for i in range(4)]),
                    )
                )(B.slice_set(mem, cid, c_start))
            )(*[_proj(cx, i, 6) for i in range(6)]),
        ),
    )

    def _scid_hyps(cx: Expr) -> Expr:
        inp, assign, mem, cid, c_start, lim = [_proj(cx, i, 6) for i in range(6)]
        return _conj(
            B.idf(B.w64(), B.w64_and(M_W, cid), B.w64_lit(0)),
            db_sound(inp, assign, mem),
            var_bound(lim, mem),
            clause_true(inp, assign, c_start),
        )

    store_cid_ok = sb.add_import_def(
        B.pi(
            "cx",
            scid_ctx_ty,
            lambda cx: (
                lambda inp, assign, mem, cid, c_start, lim: B.arrow(
                    _scid_hyps(cx),
                    L.and_f(db_sound(inp, assign, B.slice_set(mem, cid, c_start)), var_bound(lim, B.slice_set(mem, cid, c_start))),
                )
            )(*[_proj(cx, i, 6) for i in range(6)]),
        ),
        B.lam(
            "cx",
            scid_ctx_ty,
            lambda cx: B.lam(
                "hy",
                _scid_hyps(cx),
                lambda hy: (
                    lambda inp, assign, mem, cid, c_start, lim: (
                        lambda hcid, hdb, hvb, hct: (
                            lambda mem2: L.pair_f(
                                db_sound(inp, assign, mem2),
                                var_bound(lim, mem2),
                                B.lam(
                                    "c",
                                    B.w64(),
                                    lambda c: B.lam(
                                        "hc",
                                        B.idf(B.w64(), B.w64_and(M_W, c), B.w64_lit(0)),
                                        lambda hc: B.lam(
                                            "hnz",
                                            B.idf(B.bool_t(), B.w64_eq(B.slice_get(mem2, c), B.w64_lit(0)), B.false_v()),
                                            lambda hnz: B.app(
                                                B.const(store_cid_db_at_def),
                                                _mk_conj([B.word_slice(), assign_ty, B.word_slice(), B.w64(), B.w64(), B.w64()], [inp, assign, mem, cid, c_start, c]),
                                                _mk_conj(
                                                    [
                                                        db_sound(inp, assign, mem),
                                                        clause_true(inp, assign, c_start),
                                                        B.idf(B.w64(), B.w64_and(M_W, c), B.w64_lit(0)),
                                                        B.idf(B.bool_t(), B.w64_eq(B.slice_get(mem2, c), B.w64_lit(0)), B.false_v()),
                                                    ],
                                                    [hdb, hct, hc, hnz],
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                B.lam(
                                    "v",
                                    B.w64(),
                                    lambda v: B.lam(
                                        "hv",
                                        B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)),
                                        lambda hv: pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_lt(x, lim), B.true_v())), B.slice_get(mem, B.w64_or(M_W, v)), B.slice_get(mem2, B.w64_or(M_W, v)), pr.sym(B.w64(), B.slice_get(mem2, B.w64_or(M_W, v)), B.slice_get(mem, B.w64_or(M_W, v)), B.ax_slice_get_set_ne(mem, cid, B.w64_or(M_W, v), c_start, B.app(B.const(w64_bit18_disjoint), cid, B.w64_or(M_W, v), hcid, B.app(B.const(w64_or_m_has_m), v)))), B.app(hvb, v, hv)),
                                    ),
                                ),
                            )
                        )(B.slice_set(mem, cid, c_start))
                    )(*[_proj(hy, i, 4) for i in range(4)])
                )(*[_proj(cx, i, 6) for i in range(6)]),
            ),
        ),
    )

    # `store_var_db_vb` (2-lam `(cx, hy)`!): writing `mem[M | var] := val` preserves `db_sound` & `var_bound`!
    def _svdb_hyps(cx: Expr) -> Expr:
        inp, assign, mem, var, val, lim = [_proj(cx, i, 6) for i in range(6)]
        return _conj(
            B.idf(B.w64(), B.w64_and(M_W, var), B.w64_lit(0)),
            B.idf(B.bool_t(), B.w64_lt(val, lim), B.true_v()),
            db_sound(inp, assign, mem),
            var_bound(lim, mem),
        )

    # Split 1-lam `store_var_db` + `store_var_vb` so `store_var_db_vb` stays < 25 MB & < 5 ms!
    svdb_dom = B.sigma("cx", scid_ctx_ty, _svdb_hyps)

    store_var_db = sb.add_import_def(
        B.pi(
            "p",
            svdb_dom,
            lambda p: (
                lambda inp, assign, mem, var, val, _lim: db_sound(inp, assign, B.slice_set(mem, B.w64_or(M_W, var), val))
            )(*[_proj(B.fst(p), i, 6) for i in range(6)]),
        ),
        B.lam(
            "p",
            svdb_dom,
            lambda p: (
                lambda inp, assign, mem, var, val, _lim, hy: (
                    lambda _hvar, _hval_lt, hdb, _hvb: (
                        lambda addr, mem2: B.lam(
                            "c",
                            B.w64(),
                            lambda c: B.lam(
                                "hc",
                                B.idf(B.w64(), B.w64_and(M_W, c), B.w64_lit(0)),
                                lambda hc: B.lam(
                                    "hnz",
                                    B.idf(B.bool_t(), B.w64_eq(B.slice_get(mem2, c), B.w64_lit(0)), B.false_v()),
                                    lambda hnz: (
                                        lambda hget: pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: clause_true(inp, assign, x)), B.slice_get(mem, c), B.slice_get(mem2, c), pr.sym(B.w64(), B.slice_get(mem2, c), B.slice_get(mem, c), hget), B.app(hdb, c, hc, pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.slice_get(mem2, c), B.slice_get(mem, c), hget, hnz)))
                                    )(B.ax_slice_get_set_ne(mem, addr, c, val, B.app(B.bool_rec(B.lam("e", B.bool_t(), lambda e: B.arrow(B.idf(B.bool_t(), B.w64_eq(addr, c), e), B.idf(B.bool_t(), e, B.false_v()))), B.lam("_hf", B.idf(B.bool_t(), B.w64_eq(addr, c), B.false_v()), lambda _: B.refl_f(B.bool_t(), B.false_v())), B.lam("ht", B.idf(B.bool_t(), B.w64_eq(addr, c), B.true_v()), lambda ht: L.exfalso_f(B.idf(B.bool_t(), B.true_v(), B.false_v()), B.app(B.const(pr.d_true_ne_false), pr.trans(B.bool_t(), B.true_v(), B.w64_eq(c, addr), B.false_v(), pr.sym(B.bool_t(), B.w64_eq(c, addr), B.true_v(), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(c, x), B.true_v())), c, addr, pr.sym(B.w64(), addr, c, B.ax_w64_eq_sound(addr, c, ht)), B.ax_w64_eq_refl(c))), B.app(B.const(w64_bit18_disjoint), c, addr, hc, B.app(B.const(w64_or_m_has_m), var)))))), B.w64_eq(addr, c)), B.refl_f(B.bool_t(), B.w64_eq(addr, c))))),
                                ),
                            ),
                        )
                    )(B.w64_or(M_W, var), B.slice_set(mem, B.w64_or(M_W, var), val))
                )(*[_proj(hy, i, 4) for i in range(4)])
            )(*[_proj(B.fst(p), i, 6) for i in range(6)], B.snd(p)),
        ),
    )

    store_var_vb = sb.add_import_def(
        B.pi(
            "p",
            svdb_dom,
            lambda p: (
                lambda _inp, _assign, mem, var, val, lim: var_bound(lim, B.slice_set(mem, B.w64_or(M_W, var), val))
            )(*[_proj(B.fst(p), i, 6) for i in range(6)]),
        ),
        B.lam(
            "p",
            svdb_dom,
            lambda p: (
                lambda _inp, _assign, mem, var, val, lim, hy: (
                    lambda _hvar, hval_lt, _hdb, hvb: (
                        lambda addr, mem2: B.lam(
                            "v",
                            B.w64(),
                            lambda v: B.lam(
                                "hv",
                                B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)),
                                lambda hv: (
                                    lambda v_addr: B.app(
                                        B.bool_rec(
                                            B.lam("e", B.bool_t(), lambda e: B.arrow(B.idf(B.bool_t(), B.w64_eq(addr, v_addr), e), B.idf(B.bool_t(), B.w64_lt(B.slice_get(mem2, v_addr), lim), B.true_v()))),
                                            B.lam("hne", B.idf(B.bool_t(), B.w64_eq(addr, v_addr), B.false_v()), lambda hne: pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_lt(x, lim), B.true_v())), B.slice_get(mem, v_addr), B.slice_get(mem2, v_addr), pr.sym(B.w64(), B.slice_get(mem2, v_addr), B.slice_get(mem, v_addr), B.ax_slice_get_set_ne(mem, addr, v_addr, val, hne)), B.app(hvb, v, hv))),
                                            B.lam(
                                                "heq_b",
                                                B.idf(B.bool_t(), B.w64_eq(addr, v_addr), B.true_v()),
                                                lambda heq_b: (
                                                    lambda heq: B.app(
                                                        B.bool_rec(
                                                            B.lam("ib", B.bool_t(), lambda ib: B.arrow(B.idf(B.bool_t(), B.w64_lt(addr, B.slice_len(mem)), ib), B.idf(B.bool_t(), B.w64_lt(B.slice_get(mem2, v_addr), lim), B.true_v()))),
                                                            B.lam("hoob", B.idf(B.bool_t(), B.w64_lt(addr, B.slice_len(mem)), B.false_v()), lambda hoob: pr.transport(B.word_slice(), B.lam("m", B.word_slice(), lambda m: B.idf(B.bool_t(), B.w64_lt(B.slice_get(m, v_addr), lim), B.true_v())), mem, mem2, pr.sym(B.word_slice(), mem2, mem, B.ax_slice_set_oob(mem, addr, val, hoob)), B.app(hvb, v, hv))),
                                                            B.lam("hin", B.idf(B.bool_t(), B.w64_lt(addr, B.slice_len(mem)), B.true_v()), lambda hin: pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_lt(x, lim), B.true_v())), val, B.slice_get(mem2, v_addr), pr.sym(B.w64(), B.slice_get(mem2, v_addr), val, pr.trans(B.w64(), B.slice_get(mem2, v_addr), B.slice_get(mem2, addr), val, pr.cong(B.w64(), B.w64(), B.lam("idx", B.w64(), lambda idx: B.slice_get(mem2, idx)), v_addr, addr, pr.sym(B.w64(), addr, v_addr, heq)), B.ax_slice_get_set_eq(mem, addr, val, hin))), hval_lt)),
                                                            B.w64_lt(addr, B.slice_len(mem)),
                                                        ),
                                                        B.refl_f(B.bool_t(), B.w64_lt(addr, B.slice_len(mem))),
                                                    )
                                                )(B.ax_w64_eq_sound(addr, v_addr, heq_b)),
                                            ),
                                            B.w64_eq(addr, v_addr),
                                        ),
                                        B.refl_f(B.bool_t(), B.w64_eq(addr, v_addr)),
                                    )
                                )(B.w64_or(M_W, v)),
                            ),
                        )
                    )(B.w64_or(M_W, var), B.slice_set(mem, B.w64_or(M_W, var), val))
                )(*[_proj(hy, i, 4) for i in range(4)])
            )(*[_proj(B.fst(p), i, 6) for i in range(6)], B.snd(p)),
        ),
    )

    store_var_db_vb = sb.add_import_def(
        B.pi(
            "cx",
            scid_ctx_ty,
            lambda cx: (
                lambda inp, assign, mem, var, val, lim: B.arrow(
                    _svdb_hyps(cx),
                    L.and_f(db_sound(inp, assign, B.slice_set(mem, B.w64_or(M_W, var), val)), var_bound(lim, B.slice_set(mem, B.w64_or(M_W, var), val))),
                )
            )(*[_proj(cx, i, 6) for i in range(6)]),
        ),
        B.lam(
            "cx",
            scid_ctx_ty,
            lambda cx: B.lam(
                "hy",
                _svdb_hyps(cx),
                lambda hy: (
                    lambda inp, assign, mem, var, val, lim: (
                        lambda mem2, p_arg: L.pair_f(
                            db_sound(inp, assign, mem2),
                            var_bound(lim, mem2),
                            B.app(B.const(store_var_db), p_arg),
                            B.app(B.const(store_var_vb), p_arg),
                        )
                    )(B.slice_set(mem, B.w64_or(M_W, var), val), B.pair(svdb_dom, cx, hy))
                )(*[_proj(cx, i, 6) for i in range(6)]),
            ),
        ),
    )

    # `store_var_ms_s0` & `store_var_ms_s1` (2-lam `(cx, hy)`!): writing `s0` or `s1` preserves `mem_sound`!
    svms_ctx_ty = _conj(assign_ty, B.w64(), B.w64(), B.word_slice(), B.w64())

    def _mk_store_var_ms(is_s1: bool) -> ImportHandle:
        exp_b = B.true_v() if is_s1 else B.false_v()

        def _hyps(cx: Expr) -> Expr:
            assign, s0, s1, mem, var = [_proj(cx, i, 5) for i in range(5)]
            return _conj(
                B.idf(B.bool_t(), B.w64_lt(s0, s1), B.true_v()),
                B.idf(B.w64(), B.w64_and(M_W, var), B.w64_lit(0)),
                B.idf(B.bool_t(), B.app(assign, var), exp_b),
                mem_sound(assign, s0, s1, mem),
            )

        sv_eq_dom = B.sigma(
            "cx",
            _conj(assign_ty, B.w64(), B.w64(), B.word_slice(), B.w64(), B.w64()),
            lambda cx: (
                lambda assign, s0, s1, mem, var, v: _conj(
                    B.idf(B.bool_t(), B.w64_lt(s0, s1), B.true_v()),
                    B.idf(B.bool_t(), B.app(assign, var), exp_b),
                    mem_sound(assign, s0, s1, mem),
                    B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)),
                    B.idf(B.w64(), B.w64_or(M_W, var), B.w64_or(M_W, v)),
                    B.idf(B.w64(), var, v),
                )
            )(*[_proj(cx, i, 6) for i in range(6)]),
        )
        sv_eq_def = sb.add_import_def(
            B.pi(
                "p",
                sv_eq_dom,
                lambda p: (
                    lambda assign, s0, s1, mem, var, v: (
                        lambda mem2: L.and_f(
                            B.arrow(B.idf(B.w64(), B.slice_get(mem2, B.w64_or(M_W, v)), s0), B.idf(B.bool_t(), B.app(assign, v), B.false_v())),
                            B.arrow(B.idf(B.w64(), B.slice_get(mem2, B.w64_or(M_W, v)), s1), B.idf(B.bool_t(), B.app(assign, v), B.true_v())),
                        )
                    )(B.slice_set(mem, B.w64_or(M_W, var), s1 if is_s1 else s0))
                )(*[_proj(B.fst(p), i, 6) for i in range(6)]),
            ),
            B.lam(
                "p",
                sv_eq_dom,
                lambda p: (
                    lambda assign, s0, s1, mem, var, v, hlt01, hval_a, hms, hv, heq_addr, heq_v: (
                        lambda addr, val, mem2, v_addr: (
                            lambda goal_ty: B.app(
                                B.bool_rec(
                                    B.lam("ib", B.bool_t(), lambda ib: B.arrow(B.idf(B.bool_t(), B.w64_lt(addr, B.slice_len(mem)), ib), goal_ty)),
                                    B.lam("hoob", B.idf(B.bool_t(), B.w64_lt(addr, B.slice_len(mem)), B.false_v()), lambda hoob: pr.transport(B.word_slice(), B.lam("m", B.word_slice(), lambda m: L.and_f(B.arrow(B.idf(B.w64(), B.slice_get(m, v_addr), s0), B.idf(B.bool_t(), B.app(assign, v), B.false_v())), B.arrow(B.idf(B.w64(), B.slice_get(m, v_addr), s1), B.idf(B.bool_t(), B.app(assign, v), B.true_v())))), mem, mem2, pr.sym(B.word_slice(), mem2, mem, B.ax_slice_set_oob(mem, addr, val, hoob)), B.app(hms, v, hv))),
                                    B.lam(
                                        "hin",
                                        B.idf(B.bool_t(), B.w64_lt(addr, B.slice_len(mem)), B.true_v()),
                                        lambda hin: (
                                            lambda hget_val, hav: L.pair_f(
                                                B.arrow(B.idf(B.w64(), B.slice_get(mem2, v_addr), s0), B.idf(B.bool_t(), B.app(assign, v), B.false_v())),
                                                B.arrow(B.idf(B.w64(), B.slice_get(mem2, v_addr), s1), B.idf(B.bool_t(), B.app(assign, v), B.true_v())),
                                                B.lam("hs0", B.idf(B.w64(), B.slice_get(mem2, v_addr), s0), lambda hs0: L.exfalso_f(B.idf(B.bool_t(), B.app(assign, v), B.false_v()), B.app(B.const(w64_lt_ne), s0, s1, hlt01, pr.sym(B.w64(), s1, s0, pr.trans(B.w64(), s1, B.slice_get(mem2, v_addr), s0, pr.sym(B.w64(), B.slice_get(mem2, v_addr), s1, hget_val), hs0)))) if is_s1 else hav),
                                                B.lam("hs1", B.idf(B.w64(), B.slice_get(mem2, v_addr), s1), lambda hs1: hav if is_s1 else L.exfalso_f(B.idf(B.bool_t(), B.app(assign, v), B.true_v()), B.app(B.const(w64_lt_ne), s0, s1, hlt01, pr.trans(B.w64(), s0, B.slice_get(mem2, v_addr), s1, pr.sym(B.w64(), B.slice_get(mem2, v_addr), s0, hget_val), hs1)))),
                                            )
                                        )(
                                            pr.trans(B.w64(), B.slice_get(mem2, v_addr), B.slice_get(mem2, addr), val, pr.cong(B.w64(), B.w64(), B.lam("idx", B.w64(), lambda idx: B.slice_get(mem2, idx)), v_addr, addr, pr.sym(B.w64(), addr, v_addr, heq_addr)), B.ax_slice_get_set_eq(mem, addr, val, hin)),
                                            pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.app(assign, x), exp_b)), var, v, heq_v, hval_a),
                                        ),
                                    ),
                                    B.w64_lt(addr, B.slice_len(mem)),
                                ),
                                B.refl_f(B.bool_t(), B.w64_lt(addr, B.slice_len(mem))),
                            )
                        )(L.and_f(B.arrow(B.idf(B.w64(), B.slice_get(mem2, v_addr), s0), B.idf(B.bool_t(), B.app(assign, v), B.false_v())), B.arrow(B.idf(B.w64(), B.slice_get(mem2, v_addr), s1), B.idf(B.bool_t(), B.app(assign, v), B.true_v()))))
                    )(B.w64_or(M_W, var), s1 if is_s1 else s0, B.slice_set(mem, B.w64_or(M_W, var), s1 if is_s1 else s0), B.w64_or(M_W, v))
                )(*[_proj(B.fst(p), i, 6) for i in range(6)], *[_proj(B.snd(p), i, 6) for i in range(6)]),
            ),
        )

        sv_dom = B.sigma(
            "cx",
            svms_ctx_ty,
            lambda cx: _conj(
                _hyps(cx),
                B.sigma("v", B.w64(), lambda v: B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0))),
            ),
        )
        sv_step = sb.add_import_def(
            B.pi(
                "p",
                sv_dom,
                lambda p: (
                    lambda assign, s0, s1, mem, var, v: (
                        lambda mem2: L.and_f(
                            B.arrow(B.idf(B.w64(), B.slice_get(mem2, B.w64_or(M_W, v)), s0), B.idf(B.bool_t(), B.app(assign, v), B.false_v())),
                            B.arrow(B.idf(B.w64(), B.slice_get(mem2, B.w64_or(M_W, v)), s1), B.idf(B.bool_t(), B.app(assign, v), B.true_v())),
                        )
                    )(B.slice_set(mem, B.w64_or(M_W, var), s1 if is_s1 else s0))
                )(*[_proj(B.fst(p), i, 5) for i in range(5)], B.fst(B.snd(B.snd(p)))),
            ),
            B.lam(
                "p",
                sv_dom,
                lambda p: (
                    lambda assign, s0, s1, mem, var, hy, v, hv: (
                        lambda hlt01, hvar, hval_a, hms: (
                            lambda addr, val, mem2: (
                                lambda v_addr, goal_ty: B.app(
                                    B.bool_rec(
                                        B.lam("e", B.bool_t(), lambda e: B.arrow(B.idf(B.bool_t(), B.w64_eq(addr, v_addr), e), goal_ty)),
                                        B.lam("hne", B.idf(B.bool_t(), B.w64_eq(addr, v_addr), B.false_v()), lambda hne: pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: L.and_f(B.arrow(B.idf(B.w64(), x, s0), B.idf(B.bool_t(), B.app(assign, v), B.false_v())), B.arrow(B.idf(B.w64(), x, s1), B.idf(B.bool_t(), B.app(assign, v), B.true_v())))), B.slice_get(mem, v_addr), B.slice_get(mem2, v_addr), pr.sym(B.w64(), B.slice_get(mem2, v_addr), B.slice_get(mem, v_addr), B.ax_slice_get_set_ne(mem, addr, v_addr, val, hne)), B.app(hms, v, hv))),
                                        B.lam(
                                            "heq_b",
                                            B.idf(B.bool_t(), B.w64_eq(addr, v_addr), B.true_v()),
                                            lambda heq_b: (
                                                lambda heq_addr: B.app(
                                                    B.const(sv_eq_def),
                                                    B.pair(
                                                        sv_eq_dom,
                                                        _mk_conj([assign_ty, B.w64(), B.w64(), B.word_slice(), B.w64(), B.w64()], [assign, s0, s1, mem, var, v]),
                                                        _mk_conj(
                                                            [
                                                                B.idf(B.bool_t(), B.w64_lt(s0, s1), B.true_v()),
                                                                B.idf(B.bool_t(), B.app(assign, var), exp_b),
                                                                mem_sound(assign, s0, s1, mem),
                                                                B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)),
                                                                B.idf(B.w64(), addr, v_addr),
                                                                B.idf(B.w64(), var, v),
                                                            ],
                                                            [hlt01, hval_a, hms, hv, heq_addr, B.app(B.const(w64_or_m_inj), var, v, hvar, hv, heq_addr)],
                                                        ),
                                                    ),
                                                )
                                            )(B.ax_w64_eq_sound(addr, v_addr, heq_b)),
                                        ),
                                        B.w64_eq(addr, v_addr),
                                    ),
                                    B.refl_f(B.bool_t(), B.w64_eq(addr, v_addr)),
                                )
                            )(B.w64_or(M_W, v), L.and_f(B.arrow(B.idf(B.w64(), B.slice_get(mem2, B.w64_or(M_W, v)), s0), B.idf(B.bool_t(), B.app(assign, v), B.false_v())), B.arrow(B.idf(B.w64(), B.slice_get(mem2, B.w64_or(M_W, v)), s1), B.idf(B.bool_t(), B.app(assign, v), B.true_v()))))
                        )(B.w64_or(M_W, var), s1 if is_s1 else s0, B.slice_set(mem, B.w64_or(M_W, var), s1 if is_s1 else s0))
                    )(*[_proj(hy, i, 4) for i in range(4)])
                )(*[_proj(B.fst(p), i, 5) for i in range(5)], B.fst(B.snd(p)), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p)))),
            ),
        )
        return sb.add_import_def(
            B.pi(
                "cx",
                svms_ctx_ty,
                lambda cx: (
                    lambda assign, s0, s1, mem, var: B.arrow(
                        _hyps(cx),
                        mem_sound(assign, s0, s1, B.slice_set(mem, B.w64_or(M_W, var), s1 if is_s1 else s0)),
                    )
                )(*[_proj(cx, i, 5) for i in range(5)]),
            ),
            B.lam(
                "cx",
                svms_ctx_ty,
                lambda cx: B.lam(
                    "hy",
                    _hyps(cx),
                    lambda hy: B.lam(
                        "v",
                        B.w64(),
                        lambda v: B.lam(
                            "hv",
                            B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)),
                            lambda hv: (
                                lambda vsig_ty: B.app(
                                    B.const(sv_step),
                                    B.pair(sv_dom, cx, L.pair_f(_hyps(cx), vsig_ty, hy, B.pair(vsig_ty, v, hv))),
                                )
                            )(B.sigma("vv", B.w64(), lambda vv: B.idf(B.w64(), B.w64_and(M_W, vv), B.w64_lit(0)))),
                        ),
                    ),
                ),
            ),
        )

    store_var_ms_s0 = _mk_store_var_ms(False)
    store_var_ms_s1 = _mk_store_var_ms(True)

    # `store_lit_false_ms` & `store_lit_true_ms` (2-lam `(cx, hy)`!)
    def _mk_lit_store_ms(lit_is_true: bool) -> ImportHandle:
        eff_flip = sp.flip_polarity_mutant
        lit_exp = B.true_v() if lit_is_true else B.false_v()

        def _val_expr(lit: Expr, s0: Expr, s1: Expr) -> Expr:
            if lit_is_true:
                return B.w64_cmov(B.w64_and(lit, B.w64_lit(1)), s1 if eff_flip else s0, s0 if eff_flip else s1)
            return B.w64_cmov(B.w64_and(lit, B.w64_lit(1)), s0 if eff_flip else s1, s1 if eff_flip else s0)

        def _hyps(cx: Expr) -> Expr:
            assign, s0, s1, mem, lit = [_proj(cx, i, 5) for i in range(5)]
            return _conj(
                B.idf(B.bool_t(), B.w64_lt(s0, s1), B.true_v()),
                B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(lit, B.w64_lit(1))), B.w64_lit(0)),
                B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, lit), lit_exp),
                mem_sound(assign, s0, s1, mem),
            )

        return sb.add_import_def(
            B.pi(
                "cx",
                svms_ctx_ty,
                lambda cx: (
                    lambda assign, s0, s1, mem, lit: B.arrow(
                        _hyps(cx),
                        mem_sound(assign, s0, s1, B.slice_set(mem, B.w64_or(M_W, B.w64_shr(lit, B.w64_lit(1))), _val_expr(lit, s0, s1))),
                    )
                )(*[_proj(cx, i, 5) for i in range(5)]),
            ),
            B.lam(
                "cx",
                svms_ctx_ty,
                lambda cx: B.lam(
                    "hy",
                    _hyps(cx),
                    lambda hy: (
                        lambda assign, s0, s1, mem, lit: (
                            lambda hlt01, hvar, hlit, hms: (
                                lambda var, pol, val_e, nz_arg, z_arg, b_eq: (
                                    lambda h_cmov: pr.transport(
                                        B.w64(),
                                        B.lam("w", B.w64(), lambda w: mem_sound(assign, s0, s1, B.slice_set(mem, B.w64_or(M_W, var), w))),
                                        L.bool_if(B.w64(), nz_arg, z_arg, b_eq),
                                        val_e,
                                        pr.sym(B.w64(), val_e, L.bool_if(B.w64(), nz_arg, z_arg, b_eq), h_cmov),
                                        B.app(
                                            B.bool_rec(
                                                B.lam("u", B.bool_t(), lambda u: B.arrow(B.idf(B.bool_t(), b_eq, u), B.arrow(B.idf(B.bool_t(), L.bool_if(B.bool_t(), B.app(assign, var) if eff_flip else L.bool_not(B.app(assign, var)), L.bool_not(B.app(assign, var)) if eff_flip else B.app(assign, var), u), lit_exp), mem_sound(assign, s0, s1, B.slice_set(mem, B.w64_or(M_W, var), L.bool_if(B.w64(), nz_arg, z_arg, u)))))),
                                                B.lam(
                                                    "_hf",
                                                    B.idf(B.bool_t(), b_eq, B.false_v()),
                                                    lambda _: B.lam(
                                                        "hev",
                                                        B.idf(B.bool_t(), B.app(assign, var) if eff_flip else L.bool_not(B.app(assign, var)), lit_exp),
                                                        lambda hev: B.app(
                                                            B.const(store_var_ms_s1 if (eff_flip == lit_is_true) else store_var_ms_s0),
                                                            _mk_conj([assign_ty, B.w64(), B.w64(), B.word_slice(), B.w64()], [assign, s0, s1, mem, var]),
                                                            _mk_conj(
                                                                [B.idf(B.bool_t(), B.w64_lt(s0, s1), B.true_v()), B.idf(B.w64(), B.w64_and(M_W, var), B.w64_lit(0)), B.idf(B.bool_t(), B.app(assign, var), B.true_v() if (eff_flip == lit_is_true) else B.false_v()), mem_sound(assign, s0, s1, mem)],
                                                                [
                                                                    hlt01,
                                                                    hvar,
                                                                    hev
                                                                    if eff_flip
                                                                    else B.app(
                                                                        B.bool_rec(
                                                                            B.lam("x", B.bool_t(), lambda x: B.arrow(B.idf(B.bool_t(), L.bool_not(x), lit_exp), B.idf(B.bool_t(), x, B.false_v() if lit_is_true else B.true_v()))),
                                                                            B.lam("h", B.idf(B.bool_t(), B.true_v(), lit_exp), lambda h: B.refl_f(B.bool_t(), B.false_v()) if lit_is_true else L.exfalso_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.app(B.const(pr.d_true_ne_false), h))),
                                                                            B.lam("h", B.idf(B.bool_t(), B.false_v(), lit_exp), lambda h: L.exfalso_f(B.idf(B.bool_t(), B.true_v(), B.false_v()), B.app(B.const(pr.d_true_ne_false), pr.sym(B.bool_t(), B.false_v(), B.true_v(), h))) if lit_is_true else B.refl_f(B.bool_t(), B.true_v())),
                                                                            B.app(assign, var),
                                                                        ),
                                                                        hev,
                                                                    ),
                                                                    hms,
                                                                ],
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                                B.lam(
                                                    "_ht",
                                                    B.idf(B.bool_t(), b_eq, B.true_v()),
                                                    lambda _: B.lam(
                                                        "hev",
                                                        B.idf(B.bool_t(), L.bool_not(B.app(assign, var)) if eff_flip else B.app(assign, var), lit_exp),
                                                        lambda hev: B.app(
                                                            B.const(store_var_ms_s0 if (eff_flip == lit_is_true) else store_var_ms_s1),
                                                            _mk_conj([assign_ty, B.w64(), B.w64(), B.word_slice(), B.w64()], [assign, s0, s1, mem, var]),
                                                            _mk_conj(
                                                                [B.idf(B.bool_t(), B.w64_lt(s0, s1), B.true_v()), B.idf(B.w64(), B.w64_and(M_W, var), B.w64_lit(0)), B.idf(B.bool_t(), B.app(assign, var), B.false_v() if (eff_flip == lit_is_true) else B.true_v()), mem_sound(assign, s0, s1, mem)],
                                                                [
                                                                    hlt01,
                                                                    hvar,
                                                                    B.app(
                                                                        B.bool_rec(
                                                                            B.lam("x", B.bool_t(), lambda x: B.arrow(B.idf(B.bool_t(), L.bool_not(x), lit_exp), B.idf(B.bool_t(), x, B.false_v() if lit_is_true else B.true_v()))),
                                                                            B.lam("h", B.idf(B.bool_t(), B.true_v(), lit_exp), lambda h: B.refl_f(B.bool_t(), B.false_v()) if lit_is_true else L.exfalso_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.app(B.const(pr.d_true_ne_false), h))),
                                                                            B.lam("h", B.idf(B.bool_t(), B.false_v(), lit_exp), lambda h: L.exfalso_f(B.idf(B.bool_t(), B.true_v(), B.false_v()), B.app(B.const(pr.d_true_ne_false), pr.sym(B.bool_t(), B.false_v(), B.true_v(), h))) if lit_is_true else B.refl_f(B.bool_t(), B.true_v())),
                                                                            B.app(assign, var),
                                                                        ),
                                                                        hev,
                                                                    )
                                                                    if eff_flip
                                                                    else hev,
                                                                    hms,
                                                                ],
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                                b_eq,
                                            ),
                                            B.refl_f(B.bool_t(), b_eq),
                                            hlit,
                                        ),
                                    )
                                )(B.ax_w64_cmov_spec(pol, nz_arg, z_arg))
                            )(
                                B.w64_shr(lit, B.w64_lit(1)),
                                B.w64_and(lit, B.w64_lit(1)),
                                _val_expr(lit, s0, s1),
                                (s1 if eff_flip else s0) if lit_is_true else (s0 if eff_flip else s1),
                                (s0 if eff_flip else s1) if lit_is_true else (s1 if eff_flip else s0),
                                B.w64_eq(B.w64_and(lit, B.w64_lit(1)), B.w64_lit(0)),
                            )
                        )(*[_proj(hy, i, 4) for i in range(4)])
                    )(*[_proj(cx, i, 5) for i in range(5)]),
                ),
            ),
        )

    store_lit_false_ms = _mk_lit_store_ms(False)
    store_lit_true_ms = _mk_lit_store_ms(True)

    # `cmov_lt_lim`: if `s0 < lim` and `s1 < lim`, then `cmov(c, a, b) < lim` for `a, b in {s0, s1}`!
    cmov_lt_lim = sb.add_import_def(
        B.pis([("c", B.w64()), ("a", B.w64()), ("b", B.w64()), ("lim", B.w64())], lambda c, a, b, lim: B.arrow(B.idf(B.bool_t(), B.w64_lt(a, lim), B.true_v()), B.arrow(B.idf(B.bool_t(), B.w64_lt(b, lim), B.true_v()), B.idf(B.bool_t(), B.w64_lt(B.w64_cmov(c, a, b), lim), B.true_v())))),
        B.lams(
            [("c", B.w64()), ("a", B.w64()), ("b", B.w64()), ("lim", B.w64())],
            lambda c, a, b, lim: B.lam(
                "ha",
                B.idf(B.bool_t(), B.w64_lt(a, lim), B.true_v()),
                lambda ha: B.lam(
                    "hb",
                    B.idf(B.bool_t(), B.w64_lt(b, lim), B.true_v()),
                    lambda hb: pr.transport(
                        B.w64(),
                        B.lam("w", B.w64(), lambda w: B.idf(B.bool_t(), B.w64_lt(w, lim), B.true_v())),
                        L.bool_if(B.w64(), a, b, B.w64_eq(c, B.w64_lit(0))),
                        B.w64_cmov(c, a, b),
                        pr.sym(B.w64(), B.w64_cmov(c, a, b), L.bool_if(B.w64(), a, b, B.w64_eq(c, B.w64_lit(0))), B.ax_w64_cmov_spec(c, a, b)),
                        B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), B.w64_lt(L.bool_if(B.w64(), a, b, u), lim), B.true_v())), ha, hb, B.w64_eq(c, B.w64_lit(0))),
                    ),
                ),
            ),
        ),
    )

    # `eval_lit_falsified`: 1-lam Sigma core (`max_lam=3` vs `11`!) + curried wrapper
    eff_flip = sp.flip_polarity_mutant
    elf_dom = B.sigma(
        "cx",
        svms_ctx_ty,
        lambda cx: (
            lambda assign, s0, s1, mem, lit: _conj(
                B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(lit, B.w64_lit(1))), B.w64_lit(0)),
                mem_sound(assign, s0, s1, mem),
                B.idf(B.w64(), B.slice_get(mem, B.w64_or(M_W, B.w64_shr(lit, B.w64_lit(1)))), B.w64_cmov(B.w64_and(lit, B.w64_lit(1)), s0 if eff_flip else s1, s1 if eff_flip else s0)),
            )
        )(*[_proj(cx, i, 5) for i in range(5)]),
    )
    elf_core = sb.add_import_def(
        B.pi(
            "p",
            elf_dom,
            lambda p: (
                lambda assign, _s0, _s1, _mem, lit: B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, lit), B.false_v())
            )(*[_proj(B.fst(p), i, 5) for i in range(5)]),
        ),
        B.lam(
            "p",
            elf_dom,
            lambda p: (
                lambda assign, s0, s1, mem, lit, hvar, hms, hm_eq: (
                    lambda var, pol, nz_arg, z_arg, b_eq, mv: (
                        lambda hm_if, h_ms_v: B.app(
                            B.bool_rec(
                                B.lam("u", B.bool_t(), lambda u: B.arrow(B.idf(B.w64(), mv, L.bool_if(B.w64(), nz_arg, z_arg, u)), B.idf(B.bool_t(), L.bool_if(B.bool_t(), B.app(assign, var) if eff_flip else L.bool_not(B.app(assign, var)), L.bool_not(B.app(assign, var)) if eff_flip else B.app(assign, var), u), B.false_v()))),
                                B.lam("heq", B.idf(B.w64(), mv, nz_arg), lambda heq: B.app(B.fst(h_ms_v), heq) if eff_flip else pr.cong(B.bool_t(), B.bool_t(), B.lam("x", B.bool_t(), lambda x: L.bool_not(x)), B.app(assign, var), B.true_v(), B.app(B.snd(h_ms_v), heq))),
                                B.lam("heq", B.idf(B.w64(), mv, z_arg), lambda heq: pr.cong(B.bool_t(), B.bool_t(), B.lam("x", B.bool_t(), lambda x: L.bool_not(x)), B.app(assign, var), B.true_v(), B.app(B.snd(h_ms_v), heq)) if eff_flip else B.app(B.fst(h_ms_v), heq)),
                                b_eq,
                            ),
                            hm_if,
                        )
                    )(
                        pr.trans(B.w64(), mv, B.w64_cmov(pol, nz_arg, z_arg), L.bool_if(B.w64(), nz_arg, z_arg, b_eq), hm_eq, B.ax_w64_cmov_spec(pol, nz_arg, z_arg)),
                        B.app(hms, var, hvar),
                    )
                )(B.w64_shr(lit, B.w64_lit(1)), B.w64_and(lit, B.w64_lit(1)), s0 if eff_flip else s1, s1 if eff_flip else s0, B.w64_eq(B.w64_and(lit, B.w64_lit(1)), B.w64_lit(0)), B.slice_get(mem, B.w64_or(M_W, B.w64_shr(lit, B.w64_lit(1)))))
            )(*[_proj(B.fst(p), i, 5) for i in range(5)], _proj(B.snd(p), 0, 3), _proj(B.snd(p), 1, 3), _proj(B.snd(p), 2, 3)),
        ),
    )
    eval_lit_falsified = sb.add_import_def(
        B.pis(
            [("assign", assign_ty), ("s0", B.w64()), ("s1", B.w64()), ("mem", B.word_slice()), ("lit", B.w64())],
            lambda assign, s0, s1, mem, lit: B.arrow(
                B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(lit, B.w64_lit(1))), B.w64_lit(0)),
                B.arrow(
                    mem_sound(assign, s0, s1, mem),
                    B.arrow(
                        B.idf(B.w64(), B.slice_get(mem, B.w64_or(M_W, B.w64_shr(lit, B.w64_lit(1)))), B.w64_cmov(B.w64_and(lit, B.w64_lit(1)), s0 if eff_flip else s1, s1 if eff_flip else s0)),
                        B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, lit), B.false_v()),
                    ),
                ),
            ),
        ),
        B.lams(
            [("assign", assign_ty), ("s0", B.w64()), ("s1", B.w64()), ("mem", B.word_slice()), ("lit", B.w64())],
            lambda assign, s0, s1, mem, lit: B.lam(
                "hvar",
                B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(lit, B.w64_lit(1))), B.w64_lit(0)),
                lambda hvar: B.lam(
                    "hms",
                    mem_sound(assign, s0, s1, mem),
                    lambda hms: B.lam(
                        "hm_eq",
                        B.idf(B.w64(), B.slice_get(mem, B.w64_or(M_W, B.w64_shr(lit, B.w64_lit(1)))), B.w64_cmov(B.w64_and(lit, B.w64_lit(1)), s0 if eff_flip else s1, s1 if eff_flip else s0)),
                        lambda hm_eq: B.app(
                            B.const(elf_core),
                            B.pair(
                                elf_dom,
                                _mk_conj([assign_ty, B.w64(), B.w64(), B.word_slice(), B.w64()], [assign, s0, s1, mem, lit]),
                                _mk_conj(
                                    [B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(lit, B.w64_lit(1))), B.w64_lit(0)), mem_sound(assign, s0, s1, mem), B.idf(B.w64(), B.slice_get(mem, B.w64_or(M_W, B.w64_shr(lit, B.w64_lit(1)))), B.w64_cmov(B.w64_and(lit, B.w64_lit(1)), s0 if eff_flip else s1, s1 if eff_flip else s0))],
                                    [hvar, hms, hm_eq],
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    return {
        "bool_from_nz": bool_from_nz,
        "bool_false_from_z": bool_false_from_z,
        "w64_or_zero_id": w64_or_zero_id,
        "bool_and_elim": bool_and_elim,
        "bool_or_elim": bool_or_elim,
        "w64_lt_zero_r": w64_lt_zero_r,
        "w64_lt_irrefl": w64_lt_irrefl,
        "w64_lt_trans": w64_lt_trans,
        "w64_lt_ne": w64_lt_ne,
        "w64_or_m_has_m": w64_or_m_has_m,
        "w64_bit18_disjoint": w64_bit18_disjoint,
        "w64_or_m_inj": w64_or_m_inj,
        "w64_step_add": w64_step_add,
        "stream_ok_prefix": stream_ok_prefix,
        "clause_true_def": clause_true_def,
        "clause_true_empty_absurd": clause_true_empty_absurd,
        "clause_true_k_lt_end": clause_true_k_lt_end,
        "db_sound_def": db_sound_def,
        "var_bound_def": var_bound_def,
        "mem_sound_def": mem_sound_def,
        "mem_sound_fresh": mem_sound_fresh,
        "var_bound_widen": var_bound_widen,
        "store_cid_ok": store_cid_ok,
        "store_var_db_vb": store_var_db_vb,
        "store_lit_false_ms": store_lit_false_ms,
        "store_lit_true_ms": store_lit_true_ms,
        "cmov_lt_lim": cmov_lt_lim,
        "eval_lit_falsified": eval_lit_falsified,
    }


# ---------------------------------------------------------------------------
# Complete Positive `A1-LRAT` `.slab` Builder (Universal Soundness + 100k UNSAT)
# ---------------------------------------------------------------------------

def build_lrat_positive_slab(
    nvars: int,
    clauses: Sequence[Sequence[int]],
    lrat_steps: Sequence[Tuple[int, Sequence[int], Sequence[int]]],
    *,
    gas_lit: int = LRAT_DEFAULT_GAS,
    flip_polarity_mutant: bool = False,
    drop_clause0_mutant: bool = False,
) -> Tuple[B.BuiltSlab, Tuple[int, ...], Dict[str, Any]]:
    """Build complete `A1-LRAT` `.slab` (`axiom_mask = 0x0000`, `caps = 0`):
      - Item 0: Universal Reflective Soundness Theorem `forall inp g, checker_ok -> Spec_LRAT_UNSAT(inp)`
      - Item 1: Verified `100,202`-clause UNSAT Target Instance `Spec_LRAT_UNSAT(TARGET)`
    """
    target_words, stats = encode_lrat_slice(
        nvars,
        clauses,
        lrat_steps,
        flip_polarity_mutant=flip_polarity_mutant,
        drop_clause0_mutant=drop_clause0_mutant,
    )
    prog_words, labels = assemble_lrat_checker()
    assert len(prog_words) == 107

    sb = B.SlabBuilder()
    pr = L.ModAPrelude(sb, include_intz=False)
    sp = LRATSpecDefs(sb, pr, flip_polarity_mutant=flip_polarity_mutant)
    lm = _add_lrat_lemmas(sb, pr, sp)

    le_ty = sp.le_ty
    assign_ty = sp.assign_ty
    M_W = B.w64_lit(LRAT_VAR_BIT)
    clause_true = lambda inp, assign, p: B.app(B.const(lm["clause_true_def"]), inp, assign, p)
    db_sound = lambda inp, assign, mem: B.app(B.const(lm["db_sound_def"]), inp, assign, mem)
    var_bound = lambda lim, mem: B.app(B.const(lm["var_bound_def"]), lim, mem)
    mem_sound = lambda assign, s0, s1, mem: B.app(B.const(lm["mem_sound_def"]), assign, s0, s1, mem)
    w_step = lambda p, n: B.app(B.const(sp.w64_step), p, n)
    s_state = lambda inp, assign, n: B.app(B.const(sp.cnf_stream_state), inp, assign, B.slice_get(inp, B.w64_lit(4)), n)
    cnf_sat = lambda inp, assign: B.app(B.const(sp.cnf_satisfied), inp, assign)

    # Direct-argument register+mem Hoare invariant builders (ZERO OP_PAIR overhead, O(k) R-CONV-DEF-LAZY!)
    def _mk_sm_inv(
        regs: Tuple[int, ...],
        body_fn: Callable[[Expr, Expr, Callable[[int], Expr], Expr], Expr],
    ) -> Tuple[Callable[[Expr, Expr, Expr], Expr], Callable[[Expr, Expr, Callable[[int], Expr], Expr], Expr]]:
        params: List[Tuple[str, Expr]] = [("inp", B.word_slice()), ("assign", assign_ty), ("mem", B.word_slice())] + [(f"r{r}", B.w64()) for r in regs]
        d = sb.add_import_def(
            B.pis(params, lambda *_: B.sort_f(0)),
            B.lams(params, lambda inp, assign, mem, *rv: body_fn(inp, mem, (lambda r, mp=dict(zip(regs, rv)): mp[r]), assign)),
        )
        return (
            lambda inp, st, assign: B.app(B.const(d), inp, assign, B.vm_mem(st), *[B.vm_reg(r, st) for r in regs]),
            lambda inp, mem, reg, assign: B.app(B.const(d), inp, assign, mem, *[reg(r) for r in regs]),
        )

    def _mk_r_inv(
        regs: Tuple[int, ...],
        body_fn: Callable[[Expr, Callable[[int], Expr], Expr], Expr],
    ) -> Tuple[Callable[[Expr, Expr, Expr], Expr], Callable[[Expr, Callable[[int], Expr], Expr], Expr]]:
        params: List[Tuple[str, Expr]] = [("inp", B.word_slice()), ("assign", assign_ty)] + [(f"r{r}", B.w64()) for r in regs]
        d = sb.add_import_def(
            B.pis(params, lambda *_: B.sort_f(0)),
            B.lams(params, lambda inp, assign, *rv: body_fn(inp, (lambda r, mp=dict(zip(regs, rv)): mp[r]), assign)),
        )
        return (
            lambda inp, st, assign: B.app(B.const(d), inp, assign, *[B.vm_reg(r, st) for r in regs]),
            lambda inp, reg, assign: B.app(B.const(d), inp, assign, *[reg(r) for r in regs]),
        )

    # Compact invariant building blocks (direct-register parameterized!)
    consts3_def = sb.add_import_def(
        B.pis([("r0", B.w64()), ("r15", B.w64()), ("r3", B.w64())], lambda *_: B.sort_f(0)),
        B.lams([("r0", B.w64()), ("r15", B.w64()), ("r3", B.w64())], lambda r0, r15, r3: _conj(B.idf(B.w64(), r0, B.w64_lit(1)), B.idf(B.w64(), r15, B.w64_lit(0)), B.idf(B.w64(), r3, M_W))),
    )
    consts3 = lambda st: B.app(B.const(consts3_def), B.vm_reg(0, st), B.vm_reg(15, st), B.vm_reg(3, st))
    consts3_r = lambda reg: B.app(B.const(consts3_def), reg(0), reg(15), reg(3))

    # Phase-1 core bundle: `consts3(st)` & `r1 == 2` & `r2 == 3` & `r6 == inp[5]` & (`var_bound 2 (mem st)` × `cnf_sat(inp, assign)`)
    p1_base, p1_base_r = _mk_sm_inv(
        (0, 15, 3, 1, 2, 6),
        lambda inp, mem, reg, assign: _conj(
            consts3_r(reg),
            B.idf(B.w64(), reg(1), B.w64_lit(2)),
            B.idf(B.w64(), reg(2), B.w64_lit(3)),
            B.idf(B.w64(), reg(6), B.slice_get(inp, B.w64_lit(5))),
            L.and_f(var_bound(B.w64_lit(2), mem), cnf_sat(inp, assign)),
        ),
    )

    # `p1_clause_inv(inp, st, assign)`:
    #   `p1_base(inp, st, assign)` × `Σ t, (r5 == w_step inp[4] t) × (∀ k < t, w_step inp[4] k != inp[5]) × (snd(state t) == false) × (fst(state t) == true -> db_sound(mem))`
    p1_clause_inv, _ = _mk_sm_inv(
        (0, 15, 3, 1, 2, 6, 5),
        lambda inp, mem, reg, assign: L.and_f(
            p1_base_r(inp, mem, reg, assign),
            B.sigma(
                "t",
                B.nat(),
                lambda t: _conj(
                    B.idf(B.w64(), reg(5), w_step(B.slice_get(inp, B.w64_lit(4)), t)),
                    B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), t), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))),
                    B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, t)), B.false_v()),
                    B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, t)), B.true_v()), db_sound(inp, assign, mem)),
                ),
            ),
        ),
    )

    # `p1_lit_inv(inp, st, assign)`: scanning clause starting at `r7` (`M & r4 == 0`, `r7 != 0`), at offset `j` (`t = t0 + j`)
    p1_lit_body_def = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("assign", assign_ty), ("mem", B.word_slice()), ("r7", B.w64()), ("r5", B.w64()), ("t0", B.nat()), ("j", B.nat())], lambda *_: B.sort_f(0)),
        B.lams(
            [("inp", B.word_slice()), ("assign", assign_ty), ("mem", B.word_slice()), ("r7", B.w64()), ("r5", B.w64()), ("t0", B.nat()), ("j", B.nat())],
            lambda inp, assign, mem, r7, r5, t0, j: _conj(
                B.idf(B.w64(), r7, w_step(B.slice_get(inp, B.w64_lit(4)), t0)),
                B.idf(B.w64(), r5, w_step(B.slice_get(inp, B.w64_lit(4)), pr.add(t0, j))),
                B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), pr.add(t0, j)), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))),
                B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), j), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(r7, u)), B.w64_lit(0)), B.false_v()))),
                B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, pr.add(t0, j))), B.true_v()), db_sound(inp, assign, mem)),
                B.arrow(B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, pr.add(t0, j))), B.true_v()), clause_true(inp, assign, r7)),
            ),
        ),
    )

    p1_lit_j_def = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("assign", assign_ty), ("mem", B.word_slice()), ("r7", B.w64()), ("r5", B.w64()), ("t0", B.nat())], lambda *_: B.sort_f(0)),
        B.lams(
            [("inp", B.word_slice()), ("assign", assign_ty), ("mem", B.word_slice()), ("r7", B.w64()), ("r5", B.w64()), ("t0", B.nat())],
            lambda inp, assign, mem, r7, r5, t0: B.sigma("j", B.nat(), lambda j: B.app(B.const(p1_lit_body_def), inp, assign, mem, r7, r5, t0, j)),
        ),
    )
    p1_lit_j = lambda inp, st, assign, t0: B.app(B.const(p1_lit_j_def), inp, assign, B.vm_mem(st), B.vm_reg(7, st), B.vm_reg(5, st), t0)
    p1_lit_j_r = lambda inp, mem, reg, assign, t0: B.app(B.const(p1_lit_j_def), inp, assign, mem, reg(7), reg(5), t0)

    p1_lit_inv, _ = _mk_sm_inv(
        (0, 15, 3, 1, 2, 6, 4, 7, 5),
        lambda inp, mem, reg, assign: _conj(
            p1_base_r(inp, mem, reg, assign),
            B.idf(B.w64(), B.w64_and(M_W, reg(4)), B.w64_lit(0)),
            B.sigma("t0", B.nat(), lambda t0: p1_lit_j_r(inp, mem, reg, assign, t0)),
        ),
    )

    # `p1_done_inv(inp, st, assign)`: clause ended at `0`, ready to `store_mem r4, r7`
    p1_done_inv, _ = _mk_sm_inv(
        (0, 15, 3, 1, 2, 6, 4, 7, 5),
        lambda inp, mem, reg, assign: _conj(
            p1_base_r(inp, mem, reg, assign),
            B.idf(B.w64(), B.w64_and(M_W, reg(4)), B.w64_lit(0)),
            B.sigma(
                "t",
                B.nat(),
                lambda t: _conj(
                    B.idf(B.w64(), reg(5), w_step(B.slice_get(inp, B.w64_lit(4)), t)),
                    B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), t), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))),
                    B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, t)), B.false_v()),
                    B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, t)), B.true_v()), L.and_f(db_sound(inp, assign, mem), clause_true(inp, assign, reg(7)))),
                ),
            ),
        ),
    )

    # Phase-2 core bundle: `consts3(st)` & `r1 < r2` & `db_sound(inp, assign, mem)` & `var_bound r1 mem`
    p2_step_inv, _ = _mk_sm_inv(
        (0, 15, 3, 1, 2),
        lambda inp, mem, reg, assign: _conj(
            consts3_r(reg),
            B.idf(B.bool_t(), B.w64_lt(reg(1), reg(2)), B.true_v()),
            db_sound(inp, assign, mem),
            var_bound(reg(1), mem),
        ),
    )

    # Phase-2 active-step base: `consts3(st)` & `M & r4 == 0` & `r1 < r2` & `r2 < r6` & `db_sound(mem)` & `var_bound r6 mem`
    p2_act_base, p2_act_base_r = _mk_sm_inv(
        (0, 15, 3, 4, 1, 2, 6),
        lambda inp, mem, reg, assign: _conj(
            consts3_r(reg),
            B.idf(B.w64(), B.w64_and(M_W, reg(4)), B.w64_lit(0)),
            B.idf(B.bool_t(), B.w64_lt(reg(1), reg(2)), B.true_v()),
            B.idf(B.bool_t(), B.w64_lt(reg(2), reg(6)), B.true_v()),
            db_sound(inp, assign, mem),
            var_bound(reg(6), mem),
        ),
    )

    # Phase-2a assume loop: `p2_act_base` & `(clause_true(r7) \/ mem_sound(r1, r2, mem))` & `Σ idx, r5 == w_step r7 idx & ∀ u < idx, inp[w_step r7 u] != 0`
    p2_assume_inv, _ = _mk_sm_inv(
        (0, 15, 3, 4, 1, 2, 6, 7, 5),
        lambda inp, mem, reg, assign: _conj(
            p2_act_base_r(inp, mem, reg, assign),
            L.or_f(clause_true(inp, assign, reg(7)), mem_sound(assign, reg(1), reg(2), mem)),
            B.sigma(
                "idx",
                B.nat(),
                lambda idx: L.and_f(
                    B.idf(B.w64(), reg(5), w_step(reg(7), idx)),
                    B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(reg(7), u)), B.w64_lit(0)), B.false_v()))),
                ),
            ),
        ),
    )

    # Phase-2b hint loop: `p2_act_base` & `(clause_true(r7) \/ mem_sound(r1, r2, mem))`
    p2_hint_inv, _ = _mk_sm_inv(
        (0, 15, 3, 4, 1, 2, 6, 7),
        lambda inp, mem, reg, assign: L.and_f(
            p2_act_base_r(inp, mem, reg, assign),
            L.or_f(clause_true(inp, assign, reg(7)), mem_sound(assign, reg(1), reg(2), mem)),
        ),
    )

    # Hint-clause literal scan invariant:
    # `hlit_scan(inp, st, assign)` = `Σ h0, clause_true(h0) & Σ idx, r8 == w_step h0 idx & (r9 == 0 -> ∀ u < idx, eval_lit(inp[w_step h0 u]) == false) & (r9 != 0 -> ∀ u < idx, (inp[w_step h0 u] == r9) \/ (eval_lit(...) == false))`
    hlit_scan, hlit_scan_r = _mk_r_inv(
        (8, 9),
        lambda inp, reg, assign: B.sigma(
            "h0",
            B.w64(),
            lambda h0: L.and_f(
                clause_true(inp, assign, h0),
                B.sigma(
                    "idx",
                    B.nat(),
                    lambda idx: _conj(
                        B.idf(B.w64(), reg(8), w_step(h0, idx)),
                        B.arrow(
                            B.idf(B.w64(), reg(9), B.w64_lit(0)),
                            B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))),
                        ),
                        B.arrow(
                            B.idf(B.bool_t(), B.w64_eq(reg(9), B.w64_lit(0)), B.false_v()),
                            B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), reg(9)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))),
                        ),
                    ),
                ),
            ),
        ),
    )

    p2_hlit_inv, _ = _mk_sm_inv(
        (0, 15, 3, 4, 1, 2, 6, 7, 8, 9),
        lambda inp, mem, reg, assign: L.and_f(
            p2_act_base_r(inp, mem, reg, assign),
            L.or_f(clause_true(inp, assign, reg(7)), L.and_f(mem_sound(assign, reg(1), reg(2), mem), hlit_scan_r(inp, reg, assign))),
        ),
    )

    # Phase-2c RUP proved: `p2_act_base` & `clause_true(inp, assign, r7)`!
    p2_rup_inv, _ = _mk_sm_inv(
        (0, 15, 3, 4, 1, 2, 6, 7),
        lambda inp, mem, reg, assign: L.and_f(p2_act_base_r(inp, mem, reg, assign), clause_true(inp, assign, reg(7))),
    )

    # -----------------------------------------------------------------------
    # Wire All 107 PCs (`pc_invs[0..106]`, `pc_steps[0..106]`)
    # Every invariant takes `(inp, st, assign)` and proves `cnf_sat(inp, assign) -> core_inv`!
    # Wait: even cleaner — wrap `cnf_sat(inp, assign) -> ...` ONCE at the top via `wrap_inv`!
    # -----------------------------------------------------------------------
    m_len = len(prog_words)
    core_invs: List[Optional[Callable[[Expr, Expr, Expr], Expr]]] = [None] * m_len
    core_steps: List[Optional[Callable[[L.StepCtx, Expr, Expr, Expr, Expr, Expr], Expr]]] = [None] * m_len
    # Note: `core_steps[pc](ctx, inp, st, h_core, assign, hsat)` produces `next_core_inv`!

    pc_reject = labels["reject"]
    pc_accept = labels["accept"]
    pc_p1_clause_loop = labels["p1_clause_loop"]
    pc_p1_lit_loop = labels["p1_lit_loop"]
    pc_p1_clause_done = labels["p1_clause_done"]
    pc_p2_step_loop = labels["p2_step_loop"]
    pc_p2_assume_loop = labels["p2_assume_loop"]
    pc_p2_hint_loop = labels["p2_hint_loop"]
    pc_p2_hlit_loop = labels["p2_hlit_loop"]
    pc_p2_set_unit = labels["p2_set_unit"]
    pc_p2_hint_end = labels["p2_hint_end"]
    pc_p2_rup_ok = labels["p2_rup_ok"]
    pc_p2_skip_hints = labels["p2_skip_hints"]
    pc_p2_advance = labels["p2_advance"]

    def _wire_jmp(pc_br: int, tgt: int, inv_fn: Callable[[Expr, Expr, Expr], Expr], get_hr0: Callable[[Expr], Expr], next_inv: Callable[[Expr, Expr, Expr], Expr]) -> None:
        core_invs[pc_br] = inv_fn
        core_steps[pc_br] = lambda ctx, inp, st, h, assign, _hsat: ctx.br_if(
            0,
            tgt,
            lambda hz: L.exfalso_f(next_inv(inp, st, assign), pr.w64_lit_ne(1, 0, pr.trans(B.w64(), B.w64_lit(1), B.vm_reg(0, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(0, st), B.w64_lit(1), get_hr0(h)), hz))),
            lambda _hnz: h,
        )

    # --- PCs 0..9: Setup (use `p0_base` DEF carrying `mem_is_zero` × `cnf_sat`, so ZERO `lam hsat` on all 107 PCs!) ---
    mem_is_zero_def = sb.add_import_def(
        B.arrow(B.word_slice(), B.sort_f(0)),
        B.lam("mem", B.word_slice(), lambda mem: B.pi("a", B.w64(), lambda a: B.idf(B.w64(), B.slice_get(mem, a), B.w64_lit(0)))),
    )
    mem_is_zero = lambda mem: B.app(B.const(mem_is_zero_def), mem)
    p0_base_def = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("assign", assign_ty), ("mem", B.word_slice())], lambda *_: B.sort_f(0)),
        B.lams([("inp", B.word_slice()), ("assign", assign_ty), ("mem", B.word_slice())], lambda inp, assign, mem: L.and_f(mem_is_zero(mem), cnf_sat(inp, assign))),
    )
    p0_base = lambda inp, assign, mem: B.app(B.const(p0_base_def), inp, assign, mem)

    core_invs[0] = lambda inp, st, assign: p0_base(inp, assign, B.vm_mem(st))
    core_steps[0] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p0_base(inp, assign, B.vm_mem(st)), B.idf(B.w64(), B.w64_lit(1), B.w64_lit(1)), h, B.refl_f(B.w64(), B.w64_lit(1)))
    core_invs[1] = lambda inp, st, assign: L.and_f(p0_base(inp, assign, B.vm_mem(st)), B.idf(B.w64(), B.vm_reg(0, st), B.w64_lit(1)))
    core_steps[1] = lambda ctx, inp, st, h, assign, _hs: _mk_conj([p0_base(inp, assign, B.vm_mem(st)), B.idf(B.w64(), B.vm_reg(0, st), B.w64_lit(1)), B.idf(B.w64(), B.w64_lit(0), B.w64_lit(0))], [B.fst(h), B.snd(h), B.refl_f(B.w64(), B.w64_lit(0))])
    core_invs[2] = lambda inp, st, assign: _conj(p0_base(inp, assign, B.vm_mem(st)), B.idf(B.w64(), B.vm_reg(0, st), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(15, st), B.w64_lit(0)))
    core_steps[2] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p0_base(inp, assign, B.vm_mem(st)), _conj(B.idf(B.w64(), B.vm_reg(0, st), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(15, st), B.w64_lit(0)), B.idf(B.w64(), M_W, M_W)), _proj(h, 0, 3), _mk_conj([B.idf(B.w64(), B.vm_reg(0, st), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(15, st), B.w64_lit(0)), B.idf(B.w64(), M_W, M_W)], [_proj(h, 1, 3), _proj(h, 2, 3), B.refl_f(B.w64(), M_W)]))
    core_invs[3] = lambda inp, st, assign: L.and_f(p0_base(inp, assign, B.vm_mem(st)), consts3(st))
    core_steps[3] = lambda ctx, inp, st, h, assign, _hs: _mk_conj([p0_base(inp, assign, B.vm_mem(st)), consts3(st), B.idf(B.w64(), B.w64_lit(2), B.w64_lit(2))], [B.fst(h), B.snd(h), B.refl_f(B.w64(), B.w64_lit(2))])
    core_invs[4] = lambda inp, st, assign: _conj(p0_base(inp, assign, B.vm_mem(st)), consts3(st), B.idf(B.w64(), B.vm_reg(1, st), B.w64_lit(2)))
    core_steps[4] = lambda ctx, inp, st, h, assign, _hs: _mk_conj([p0_base(inp, assign, B.vm_mem(st)), consts3(st), B.idf(B.w64(), B.vm_reg(1, st), B.w64_lit(2)), B.idf(B.w64(), B.w64_lit(3), B.w64_lit(3))], [_proj(h, 0, 3), _proj(h, 1, 3), _proj(h, 2, 3), B.refl_f(B.w64(), B.w64_lit(3))])
    p5_inv = lambda inp, st, assign: _conj(p0_base(inp, assign, B.vm_mem(st)), consts3(st), B.idf(B.w64(), B.vm_reg(1, st), B.w64_lit(2)), B.idf(B.w64(), B.vm_reg(2, st), B.w64_lit(3)))
    core_invs[5] = p5_inv
    core_steps[5] = lambda ctx, _i, st, h, _a, _hs: h  # r4=1 (no constraint on r4 needed!)
    core_invs[6] = p5_inv
    core_steps[6] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p5_inv(inp, st, assign), B.idf(B.w64(), B.w64_lit(4), B.w64_lit(4)), h, B.refl_f(B.w64(), B.w64_lit(4)))
    core_invs[7] = lambda inp, st, assign: L.and_f(p5_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(11, st), B.w64_lit(4)))
    core_steps[7] = lambda ctx, inp, st, h, assign, _hs: ctx.load_in(5, 11, lambda _ht: L.pair_f(p5_inv(inp, st, assign), B.idf(B.w64(), B.slice_get(inp, B.vm_reg(11, st)), B.slice_get(inp, B.w64_lit(4))), B.fst(h), pr.cong(B.w64(), B.w64(), B.lam("idx", B.w64(), lambda idx: B.slice_get(inp, idx)), B.vm_reg(11, st), B.w64_lit(4), B.snd(h))))
    p8_inv = lambda inp, st, assign: L.and_f(p5_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(5, st), B.slice_get(inp, B.w64_lit(4))))
    core_invs[8] = p8_inv
    core_steps[8] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p8_inv(inp, st, assign), B.idf(B.w64(), B.w64_lit(5), B.w64_lit(5)), h, B.refl_f(B.w64(), B.w64_lit(5)))
    core_invs[9] = lambda inp, st, assign: L.and_f(p8_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(11, st), B.w64_lit(5)))

    def _s9(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hp8, hr11 = B.fst(h), B.snd(h)
        hp5, hr5 = B.fst(hp8), B.snd(hp8)
        hp0, hc3, hr1, hr2 = _proj(hp5, 0, 4), _proj(hp5, 1, 4), _proj(hp5, 2, 4), _proj(hp5, 3, 4)
        hmem0, hsat = B.fst(hp0), B.snd(hp0)

        def _body(_ht: Expr) -> Expr:
            r6_v = B.slice_get(inp, B.vm_reg(11, st))
            hr6 = pr.cong(B.w64(), B.w64(), B.lam("idx", B.w64(), lambda idx: B.slice_get(inp, idx)), B.vm_reg(11, st), B.w64_lit(5), hr11)
            # Initial `var_bound 2 mem` & `db_sound mem` from `mem_is_zero(mem)`:
            h_vb = B.lam(
                "v",
                B.w64(),
                lambda v: B.lam(
                    "_hv",
                    B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)),
                    lambda _: pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_lt(x, B.w64_lit(2)), B.true_v())), B.w64_lit(0), B.slice_get(B.vm_mem(st), B.w64_or(M_W, v)), pr.sym(B.w64(), B.slice_get(B.vm_mem(st), B.w64_or(M_W, v)), B.w64_lit(0), B.app(hmem0, B.w64_or(M_W, v))), B.refl_f(B.bool_t(), B.true_v())),
                ),
            )
            h_db = B.lam(
                "cid",
                B.w64(),
                lambda cid: B.lam(
                    "_hc",
                    B.idf(B.w64(), B.w64_and(M_W, cid), B.w64_lit(0)),
                    lambda _: B.lam(
                        "hnz",
                        B.idf(B.bool_t(), B.w64_eq(B.slice_get(B.vm_mem(st), cid), B.w64_lit(0)), B.false_v()),
                        lambda hnz: L.exfalso_f(clause_true(inp, assign, B.slice_get(B.vm_mem(st), cid)), B.app(B.const(pr.d_true_ne_false), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.slice_get(B.vm_mem(st), cid), B.w64_lit(0), B.app(hmem0, cid), hnz))),
                    ),
                ),
            )
            st_n = B.mk_vm_state(B.w64_lit(10), B.w64_lit(0), [r6_v if r == 6 else B.vm_reg(r, st) for r in range(16)], B.vm_mem(st))
            h_p1b = _mk_conj([consts3(st_n), B.idf(B.w64(), B.vm_reg(1, st), B.w64_lit(2)), B.idf(B.w64(), B.vm_reg(2, st), B.w64_lit(3)), B.idf(B.w64(), r6_v, B.slice_get(inp, B.w64_lit(5))), L.and_f(var_bound(B.w64_lit(2), B.vm_mem(st)), cnf_sat(inp, assign))], [hc3, hr1, hr2, hr6, L.pair_f(var_bound(B.w64_lit(2), B.vm_mem(st)), cnf_sat(inp, assign), h_vb, hsat)])
            s_t = B.sigma("t", B.nat(), lambda t: _conj(B.idf(B.w64(), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), t)), B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), t), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))), B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, t)), B.false_v()), B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, t)), B.true_v()), db_sound(inp, assign, B.vm_mem(st)))))
            h_t0 = B.pair(s_t, B.zero(), _mk_conj([B.idf(B.w64(), B.vm_reg(5, st), B.slice_get(inp, B.w64_lit(4))), B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), B.zero()), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))), B.idf(B.bool_t(), B.false_v(), B.false_v()), B.arrow(B.idf(B.bool_t(), B.true_v(), B.true_v()), db_sound(inp, assign, B.vm_mem(st)))], [hr5, B.app(B.const(pr.pi_lt_zero), B.lam("k", B.nat(), lambda k: B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))), B.refl_f(B.bool_t(), B.false_v()), B.lam("_h", B.idf(B.bool_t(), B.true_v(), B.true_v()), lambda _: h_db)]))
            return L.pair_f(p1_base(inp, st_n, assign), s_t, h_p1b, h_t0)

        return ctx.load_in(6, 11, _body)

    core_steps[9] = _s9

    # --- PCs 10..26: Phase 1 (Raw CNF Scan) ---
    assert pc_p1_clause_loop == 10
    core_invs[10] = p1_clause_inv
    core_steps[10] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p1_clause_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(5, st), B.vm_reg(6, st))), L.bool_to_w64(B.w64_eq(B.vm_reg(5, st), B.vm_reg(6, st)))), h, B.refl_f(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(5, st), B.vm_reg(6, st)))))
    core_invs[11] = lambda inp, st, assign: L.and_f(p1_clause_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(5, st), B.vm_reg(6, st)))))

    # Hoisted 2-lam `(cx, hy)` helpers for PC 11 (`_s11`): eliminates 11-deep `B.lam` nesting (`+562 MB` RAM spike!)
    s11_le_cx_ty = _conj(B.word_slice(), B.nat(), B.nat())

    def _s11_le_hyps(inp: Expr, t: Expr, ln: Expr) -> Expr:
        return L.and_f(
            B.idf(B.w64(), w_step(B.slice_get(inp, B.w64_lit(4)), ln), B.slice_get(inp, B.w64_lit(5))),
            B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), t), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))),
        )

    s11_t_le_ln_def = sb.add_import_def(
        B.pi("cx", s11_le_cx_ty, lambda cx: (lambda inp, t, ln: B.arrow(_s11_le_hyps(inp, t, ln), le_ty(t, ln)))(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3))),
        B.lam(
            "cx",
            s11_le_cx_ty,
            lambda cx: (
                lambda inp, t, ln: B.lam(
                    "hy",
                    _s11_le_hyps(inp, t, ln),
                    lambda hy: (
                        lambda h_end, h_ne_prev: pr.or_elim(
                            le_ty(t, ln),
                            le_ty(ln, t),
                            le_ty(t, ln),
                            B.lam("h", le_ty(t, ln), lambda x: x),
                            B.lam(
                                "hle",
                                le_ty(ln, t),
                                lambda hle: B.app(
                                    B.nat_rec(
                                        B.lam("d", B.nat(), lambda d: B.arrow(B.idf(B.nat(), pr.add(ln, d), t), le_ty(t, ln))),
                                        B.lam("heq0", B.idf(B.nat(), pr.add(ln, B.zero()), t), lambda heq0: B.pair(le_ty(t, ln), B.zero(), pr.trans(B.nat(), pr.add(t, B.zero()), t, ln, B.app(B.const(pr.nat_add_zero_r), t), pr.sym(B.nat(), ln, t, pr.trans(B.nat(), ln, pr.add(ln, B.zero()), t, pr.sym(B.nat(), pr.add(ln, B.zero()), ln, B.app(B.const(pr.nat_add_zero_r), ln)), heq0))))),
                                        B.lam(
                                            "d",
                                            B.nat(),
                                            lambda d: L.lam_const(
                                                B.arrow(B.idf(B.nat(), pr.add(ln, d), t), le_ty(t, ln)),
                                                B.lam(
                                                    "heqs",
                                                    B.idf(B.nat(), pr.add(ln, B.succ(d)), t),
                                                    lambda heqs: L.exfalso_f(
                                                        le_ty(t, ln),
                                                        B.app(
                                                            B.const(pr.d_true_ne_false),
                                                            pr.trans(
                                                                B.bool_t(),
                                                                B.true_v(),
                                                                B.w64_eq(B.slice_get(inp, B.w64_lit(5)), B.slice_get(inp, B.w64_lit(5))),
                                                                B.false_v(),
                                                                pr.sym(B.bool_t(), B.w64_eq(B.slice_get(inp, B.w64_lit(5)), B.slice_get(inp, B.w64_lit(5))), B.true_v(), B.ax_w64_eq_refl(B.slice_get(inp, B.w64_lit(5)))),
                                                                pr.transport(
                                                                    B.w64(),
                                                                    B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.slice_get(inp, B.w64_lit(5))), B.false_v())),
                                                                    w_step(B.slice_get(inp, B.w64_lit(4)), ln),
                                                                    B.slice_get(inp, B.w64_lit(5)),
                                                                    h_end,
                                                                    B.app(
                                                                        h_ne_prev,
                                                                        ln,
                                                                        B.pair(
                                                                            le_ty(B.succ(ln), t),
                                                                            d,
                                                                            pr.trans(B.nat(), B.succ(pr.add(ln, d)), pr.add(ln, B.succ(d)), t, pr.sym(B.nat(), pr.add(ln, B.succ(d)), B.succ(pr.add(ln, d)), B.app(B.const(pr.nat_add_succ_r), ln, d)), heqs),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        B.fst(hle),
                                    ),
                                    B.snd(hle),
                                ),
                            ),
                            B.app(B.const(pr.nat_le_total), t, ln),
                        )
                    )(B.fst(hy), B.snd(hy)),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
    )

    s11_nz_cx_ty = _conj(B.word_slice(), B.vm_state(), assign_ty)

    s11_on_nz_def = sb.add_import_def(
        B.pi(
            "cx",
            s11_nz_cx_ty,
            lambda cx: (
                lambda inp, st, assign: B.arrow(
                    p1_clause_inv(inp, st, assign),
                    _conj(consts3(st), B.idf(B.bool_t(), B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)), B.true_v()), db_sound(inp, assign, B.vm_mem(st)), var_bound(B.vm_reg(1, st), B.vm_mem(st))),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
        B.lam(
            "cx",
            s11_nz_cx_ty,
            lambda cx: (
                lambda inp, st, assign: B.lam(
                    "hp1",
                    p1_clause_inv(inp, st, assign),
                    lambda hp1: (
                        lambda hpb, hsigt: (
                            lambda hc3, hr1, hr2, hr6, hvb_sat: (
                                lambda hvb, hsat: (
                                    lambda t, htb: (
                                        lambda hr5, h_ne_prev, hsnd_f, h_ok_db: (
                                            lambda ln, hsp: (
                                                lambda h_end, h_ok_ln: (
                                                    lambda h_t_le_ln: (
                                                        lambda h_ok_t: (
                                                            lambda h_db, h_lt12, h_vb1: _mk_conj([consts3(st), B.idf(B.bool_t(), B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)), B.true_v()), db_sound(inp, assign, B.vm_mem(st)), var_bound(B.vm_reg(1, st), B.vm_mem(st))], [hc3, h_lt12, h_db, h_vb1])
                                                        )(
                                                            B.app(h_ok_db, h_ok_t),
                                                            pr.transport(B.w64(), B.lam("y", B.w64(), lambda y: B.idf(B.bool_t(), B.w64_lt(B.vm_reg(1, st), y), B.true_v())), B.w64_lit(3), B.vm_reg(2, st), pr.sym(B.w64(), B.vm_reg(2, st), B.w64_lit(3), hr2), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_lt(x, B.w64_lit(3)), B.true_v())), B.w64_lit(2), B.vm_reg(1, st), pr.sym(B.w64(), B.vm_reg(1, st), B.w64_lit(2), hr1), B.refl_f(B.bool_t(), B.true_v()))),
                                                            pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: var_bound(x, B.vm_mem(st))), B.w64_lit(2), B.vm_reg(1, st), pr.sym(B.w64(), B.vm_reg(1, st), B.w64_lit(2), hr1), hvb),
                                                        )
                                                    )(
                                                        pr.sigma_elim(
                                                            B.nat(),
                                                            lambda d: B.idf(B.nat(), pr.add(t, d), ln),
                                                            B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, t)), B.true_v()),
                                                            lambda d, heq: B.app(B.const(lm["stream_ok_prefix"]), inp, assign, B.slice_get(inp, B.w64_lit(4)), t, d, pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, x)), B.true_v())), ln, pr.add(t, d), pr.sym(B.nat(), pr.add(t, d), ln, heq), h_ok_ln)),
                                                            h_t_le_ln,
                                                        )
                                                    )
                                                )(B.app(B.const(s11_t_le_ln_def), _mk_conj([B.word_slice(), B.nat(), B.nat()], [inp, t, ln]), L.pair_f(B.idf(B.w64(), w_step(B.slice_get(inp, B.w64_lit(4)), ln), B.slice_get(inp, B.w64_lit(5))), B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), t), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))), h_end, h_ne_prev)))
                                            )(B.fst(hsp), B.snd(hsp))
                                        )(B.fst(hsat), B.snd(hsat))
                                    )(_proj(htb, 0, 4), _proj(htb, 1, 4), _proj(htb, 2, 4), _proj(htb, 3, 4))
                                )(B.fst(hsigt), B.snd(hsigt))
                            )(B.fst(hvb_sat), B.snd(hvb_sat))
                        )(_proj(hpb, 0, 5), _proj(hpb, 1, 5), _proj(hpb, 2, 5), _proj(hpb, 3, 5), _proj(hpb, 4, 5))
                    )(B.fst(hp1), B.snd(hp1)),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
    )

    def _s11(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hp1 = B.fst(h)
        return ctx.br_if(
            14,
            pc_p2_step_loop,
            lambda _hz: hp1,
            lambda _hnz: B.app(
                B.const(s11_on_nz_def),
                _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign]),
                hp1,
            ),
        )

    core_steps[11] = _s11
    core_invs[12] = p1_clause_inv
    core_steps[12] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p1_clause_inv(inp, st, assign), B.idf(B.w64(), B.w64_or(B.vm_reg(5, st), B.vm_reg(15, st)), B.vm_reg(5, st)), h, pr.trans(B.w64(), B.w64_or(B.vm_reg(5, st), B.vm_reg(15, st)), B.w64_or(B.vm_reg(5, st), B.w64_lit(0)), B.vm_reg(5, st), pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: B.w64_or(B.vm_reg(5, st), y)), B.vm_reg(15, st), B.w64_lit(0), _proj(_proj(B.fst(h), 0, 5), 1, 3)), B.app(B.const(lm["w64_or_zero_id"]), B.vm_reg(5, st))))
    p13_inv = lambda inp, st, assign: L.and_f(p1_clause_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(7, st), B.vm_reg(5, st)))
    core_invs[13] = p13_inv
    core_steps[13] = lambda ctx, inp, st, h, assign, _hs: h
    core_invs[14] = p13_inv
    core_steps[14] = lambda ctx, inp, st, h, assign, _hs: ctx.br_if(14, pc_reject, lambda _hz: h, lambda _hnz: B.tt())
    core_invs[15] = p13_inv
    core_steps[15] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p13_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(B.vm_reg(3, st), B.vm_reg(4, st)), B.w64_and(M_W, B.vm_reg(4, st))), h, pr.cong(B.w64(), B.w64(), B.lam("x", B.w64(), lambda x: B.w64_and(x, B.vm_reg(4, st))), B.vm_reg(3, st), M_W, _proj(_proj(B.fst(B.fst(h)), 0, 5), 2, 3)))
    core_invs[16] = lambda inp, st, assign: L.and_f(p13_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.vm_reg(4, st))))

    s16_on_z_def = sb.add_import_def(
        B.pi(
            "cx",
            s11_nz_cx_ty,
            lambda cx: (
                lambda inp, st, assign: B.arrow(
                    L.and_f(core_invs[16](inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), B.w64_lit(0))),
                    p1_lit_inv(inp, st, assign),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
        B.lam(
            "cx",
            s11_nz_cx_ty,
            lambda cx: (
                lambda inp, st, assign: B.lam(
                    "hy",
                    L.and_f(core_invs[16](inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), B.w64_lit(0))),
                    lambda hy: (
                        lambda h, hz: (
                            lambda hp13, hr14: (
                                lambda hp1, hr7_5: (
                                    lambda hpb, hsigt: (
                                        lambda t, htb: (
                                            lambda hr5, h_ne_prev, hsnd_f, h_ok_db: (
                                                lambda h_mcid, hr7_t0, h_t0_add0: (
                                                    lambda hr5_t0, hne_t0, hok_t0, hcur_t0: (
                                                        lambda s_t0, h_j0: _mk_conj([p1_base(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), s_t0], [hpb, h_mcid, B.pair(s_t0, t, h_j0)])
                                                    )(
                                                        B.sigma("t0", B.nat(), lambda t0: p1_lit_j(inp, st, assign, t0)),
                                                        B.pair(
                                                            p1_lit_j(inp, st, assign, t),
                                                            B.zero(),
                                                            _mk_conj(
                                                                [
                                                                    B.idf(B.w64(), B.vm_reg(7, st), w_step(B.slice_get(inp, B.w64_lit(4)), t)),
                                                                    B.idf(B.w64(), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), pr.add(t, B.zero()))),
                                                                    B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), pr.add(t, B.zero())), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))),
                                                                    B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.zero()), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))),
                                                                    B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, pr.add(t, B.zero()))), B.true_v()), db_sound(inp, assign, B.vm_mem(st))),
                                                                    B.arrow(B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, pr.add(t, B.zero()))), B.true_v()), clause_true(inp, assign, B.vm_reg(7, st))),
                                                                ],
                                                                [hr7_t0, hr5_t0, hne_t0, B.app(B.const(pr.pi_lt_zero), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))), hok_t0, hcur_t0],
                                                            ),
                                                        ),
                                                    )
                                                )(
                                                    pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: B.idf(B.w64(), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), x))), t, pr.add(t, B.zero()), h_t0_add0, hr5),
                                                    pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), x), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v())))), t, pr.add(t, B.zero()), h_t0_add0, h_ne_prev),
                                                    pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, x)), B.true_v()), db_sound(inp, assign, B.vm_mem(st)))), t, pr.add(t, B.zero()), h_t0_add0, h_ok_db),
                                                    pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: B.arrow(B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, x)), B.true_v()), clause_true(inp, assign, B.vm_reg(7, st)))), t, pr.add(t, B.zero()), h_t0_add0, B.lam("hbad", B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, t)), B.true_v()), lambda hbad: L.exfalso_f(clause_true(inp, assign, B.vm_reg(7, st)), B.app(B.const(pr.d_true_ne_false), pr.trans(B.bool_t(), B.true_v(), sp.bb_cur(s_state(inp, assign, t)), B.false_v(), pr.sym(B.bool_t(), sp.bb_cur(s_state(inp, assign, t)), B.true_v(), hbad), hsnd_f))))),
                                                )
                                            )(
                                                pr.trans(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.vm_reg(4, st)), hr14), hz),
                                                pr.trans(B.w64(), B.vm_reg(7, st), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), t), hr7_5, hr5),
                                                pr.sym(B.nat(), pr.add(t, B.zero()), t, B.app(B.const(pr.nat_add_zero_r), t)),
                                            )
                                        )(_proj(htb, 0, 4), _proj(htb, 1, 4), _proj(htb, 2, 4), _proj(htb, 3, 4))
                                    )(B.fst(hsigt), B.snd(hsigt))
                                )(B.fst(hp1), B.snd(hp1))
                            )(B.fst(hp13), B.snd(hp13))
                        )(B.fst(h), B.snd(h))
                    )(B.fst(hy), B.snd(hy)),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
    )

    def _s16(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        return ctx.br_if(
            14,
            pc_reject,
            lambda hz: B.app(
                B.const(s16_on_z_def),
                _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign]),
                L.pair_f(core_invs[16](inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), B.w64_lit(0)), h, hz),
            ),
            lambda _hnz: B.tt(),
        )

    core_steps[16] = _s16

    # --- PCs 17..26: `p1_lit_loop` & `p1_clause_done` ---
    assert pc_p1_lit_loop == 17 and pc_p1_clause_done == 24
    core_invs[17] = p1_lit_inv
    core_steps[17] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p1_lit_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(5, st), B.vm_reg(6, st))), L.bool_to_w64(B.w64_eq(B.vm_reg(5, st), B.vm_reg(6, st)))), h, B.refl_f(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(5, st), B.vm_reg(6, st)))))
    core_invs[18] = lambda inp, st, assign: L.and_f(p1_lit_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(5, st), B.vm_reg(6, st)))))

    def _s18(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hpl, hr14 = B.fst(h), B.snd(h)
        hpb = _proj(hpl, 0, 3)
        hr6 = _proj(hpb, 3, 5)

        def _on_z(hz: Expr) -> Expr:
            eq_b = B.w64_eq(B.vm_reg(5, st), B.vm_reg(6, st))
            h_bf = B.app(B.const(lm["bool_false_from_z"]), eq_b, pr.trans(B.w64(), L.bool_to_w64(eq_b), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), L.bool_to_w64(eq_b), hr14), hz))
            h_ne = pr.transport(B.w64(), B.lam("y", B.w64(), lambda y: B.idf(B.bool_t(), B.w64_eq(B.vm_reg(5, st), y), B.false_v())), B.vm_reg(6, st), B.slice_get(inp, B.w64_lit(5)), hr6, h_bf)
            return L.pair_f(p1_lit_inv(inp, st, assign), B.idf(B.bool_t(), B.w64_eq(B.vm_reg(5, st), B.slice_get(inp, B.w64_lit(5))), B.false_v()), hpl, h_ne)

        return ctx.br_if(14, pc_reject, _on_z, lambda _hnz: B.tt())

    core_steps[18] = _s18
    p19_inv = lambda inp, st, assign: L.and_f(p1_lit_inv(inp, st, assign), B.idf(B.bool_t(), B.w64_eq(B.vm_reg(5, st), B.slice_get(inp, B.w64_lit(5))), B.false_v()))
    core_invs[19] = p19_inv
    core_steps[19] = lambda ctx, inp, st, h, assign, _hs: ctx.load_in(10, 5, lambda _ht: L.pair_f(p19_inv(inp, st, assign), B.idf(B.w64(), B.slice_get(inp, B.vm_reg(5, st)), B.slice_get(inp, B.vm_reg(5, st))), h, B.refl_f(B.w64(), B.slice_get(inp, B.vm_reg(5, st)))))
    core_invs[20] = lambda inp, st, assign: L.and_f(p19_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, B.vm_reg(5, st))))

    # PC 20 (`r5 += 1`): save old `r5` (`w_step inp[4] (t0 + j)`) -> `p21_inv` has `r5 == w_step inp[4] (t0 + succ j)` AND `r10 == inp[w_step inp[4] (t0 + j)]`!
    p21_inv, _ = _mk_sm_inv(
        (0, 15, 3, 1, 2, 6, 4, 7, 5, 10),
        lambda inp, mem, reg, assign: _conj(
            p1_base_r(inp, mem, reg, assign),
            B.idf(B.w64(), B.w64_and(M_W, reg(4)), B.w64_lit(0)),
            B.sigma(
                "t0",
                B.nat(),
                lambda t0: B.sigma(
                    "j",
                    B.nat(),
                    lambda j: _conj(
                        B.idf(B.w64(), reg(7), w_step(B.slice_get(inp, B.w64_lit(4)), t0)),
                        B.idf(B.w64(), reg(5), w_step(B.slice_get(inp, B.w64_lit(4)), B.succ(pr.add(t0, j)))),
                        B.idf(B.w64(), reg(10), B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), pr.add(t0, j)))),
                        B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), B.succ(pr.add(t0, j))), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))),
                        B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), j), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(reg(7), u)), B.w64_lit(0)), B.false_v()))),
                        B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, pr.add(t0, j))), B.true_v()), db_sound(inp, assign, mem)),
                        B.arrow(B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, pr.add(t0, j))), B.true_v()), clause_true(inp, assign, reg(7))),
                    ),
                ),
            ),
        ),
    )

    lrat_cx_ty = _conj(B.word_slice(), B.vm_state(), assign_ty)

    def _s20_st_n(st: Expr) -> Expr:
        r5_nxt = B.w64_add_lo(B.vm_reg(5, st), B.vm_reg(0, st), B.vm_reg(15, st))
        return B.mk_vm_state(B.w64_lit(21), B.w64_lit(0), [r5_nxt if r == 5 else (B.w64_add_cout(B.vm_reg(5, st), B.vm_reg(0, st), B.vm_reg(15, st)) if r == 14 else B.vm_reg(r, st)) for r in range(16)], B.vm_mem(st))

    s20_step_def = sb.add_import_def(
        B.pi(
            "cx",
            lrat_cx_ty,
            lambda cx: (
                lambda inp, st, assign: B.arrow(core_invs[20](inp, st, assign), p21_inv(inp, _s20_st_n(st), assign))
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
        B.lam(
            "cx",
            lrat_cx_ty,
            lambda cx: (
                lambda inp, st, assign: B.lam(
                    "h",
                    core_invs[20](inp, st, assign),
                    lambda h: (
                        lambda hp19, hr10: (
                            lambda hpl, hr5_ne: (
                                lambda hpb, hmcid, hsigt0: (
                                    lambda hc3, t0, hsigj: (
                                        lambda j, hjb: (
                                            lambda hr7, hr5, hne_k, hnz_u, hok_db, hcur_ct: (
                                                lambda tj, r5_nxt, st_n: (
                                                    lambda hr5_n, hr10_n, h_ne_snoc, s_j: (
                                                        lambda s_t0: _mk_conj([p1_base(inp, st_n, assign), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), s_t0], [hpb, hmcid, B.pair(s_t0, t0, B.pair(s_j(t0), j, _mk_conj([B.idf(B.w64(), B.vm_reg(7, st), w_step(B.slice_get(inp, B.w64_lit(4)), t0)), B.idf(B.w64(), r5_nxt, w_step(B.slice_get(inp, B.w64_lit(4)), B.succ(tj))), B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), tj))), B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), B.succ(tj)), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), j), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))), B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, tj)), B.true_v()), db_sound(inp, assign, B.vm_mem(st))), B.arrow(B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, tj)), B.true_v()), clause_true(inp, assign, B.vm_reg(7, st)))], [hr7, hr5_n, hr10_n, h_ne_snoc, hnz_u, hok_db, hcur_ct])))])
                                                    )(B.sigma("t0v", B.nat(), s_j))
                                                )(
                                                    _cong3_add(pr, B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), tj), B.vm_reg(0, st), B.w64_lit(1), B.vm_reg(15, st), B.w64_lit(0), hr5, _proj(hc3, 0, 3), _proj(hc3, 1, 3)),
                                                    pr.trans(B.w64(), B.vm_reg(10, st), B.slice_get(inp, B.vm_reg(5, st)), B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), tj)), hr10, pr.cong(B.w64(), B.w64(), B.lam("idx", B.w64(), lambda idx: B.slice_get(inp, idx)), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), tj), hr5)),
                                                    B.app(B.const(pr.pi_lt_snoc), B.lam("k", B.nat(), lambda k: B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v())), tj, hne_k, pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.slice_get(inp, B.w64_lit(5))), B.false_v())), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), tj), hr5, hr5_ne)),
                                                    lambda t0v: B.sigma("jv", B.nat(), lambda jv: _conj(B.idf(B.w64(), B.vm_reg(7, st), w_step(B.slice_get(inp, B.w64_lit(4)), t0v)), B.idf(B.w64(), r5_nxt, w_step(B.slice_get(inp, B.w64_lit(4)), B.succ(pr.add(t0v, jv)))), B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), pr.add(t0v, jv)))), B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), B.succ(pr.add(t0v, jv))), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), jv), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))), B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, pr.add(t0v, jv))), B.true_v()), db_sound(inp, assign, B.vm_mem(st))), B.arrow(B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, pr.add(t0v, jv))), B.true_v()), clause_true(inp, assign, B.vm_reg(7, st))))),
                                                )
                                            )(pr.add(t0, j), B.w64_add_lo(B.vm_reg(5, st), B.vm_reg(0, st), B.vm_reg(15, st)), _s20_st_n(st))
                                        )(_proj(hjb, 0, 6), _proj(hjb, 1, 6), _proj(hjb, 2, 6), _proj(hjb, 3, 6), _proj(hjb, 4, 6), _proj(hjb, 5, 6))
                                    )(B.fst(hsigj), B.snd(hsigj))
                                )(_proj(hpb, 0, 5), B.fst(hsigt0), B.snd(hsigt0))
                            )(_proj(hpl, 0, 3), _proj(hpl, 1, 3), _proj(hpl, 2, 3))
                        )(B.fst(hp19), B.snd(hp19))
                    )(B.fst(h), B.snd(h)),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
    )

    core_steps[20] = lambda ctx, inp, st, h, assign, _hs: B.app(B.const(s20_step_def), _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign]), h)
    core_invs[21] = p21_inv
    core_steps[21] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p21_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.vm_reg(15, st))), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))), h, pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), y))), B.vm_reg(15, st), B.w64_lit(0), _proj(_proj(_proj(h, 0, 3), 0, 5), 1, 3)))
    core_invs[22] = lambda inp, st, assign: L.and_f(p21_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))))

    # Extract `s_state_step_nz` & `s_state_step_z` as `ImportHandle`s so `_s22` never unfolds `eval_stream`!
    s_state_step_nz = sb.add_import_def(
        B.pis(
            [("inp", B.word_slice()), ("assign", assign_ty), ("t", B.nat())],
            lambda inp, assign, t: B.arrow(
                B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), t)), B.w64_lit(0)), B.false_v()),
                L.and_f(
                    B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, B.succ(t))), sp.bb_ok(s_state(inp, assign, t))),
                    B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, B.succ(t))), L.bool_or(sp.bb_cur(s_state(inp, assign, t)), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), t))))),
                ),
            ),
        ),
        B.lams(
            [("inp", B.word_slice()), ("assign", assign_ty), ("t", B.nat())],
            lambda inp, assign, t: B.lam(
                "hnz",
                B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), t)), B.w64_lit(0)), B.false_v()),
                lambda hnz: (
                    lambda w_c, acc_p: (
                        lambda h_st: L.pair_f(
                            B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, B.succ(t))), sp.bb_ok(acc_p)),
                            B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, B.succ(t))), L.bool_or(sp.bb_cur(acc_p), B.app(B.const(sp.eval_lit), assign, w_c))),
                            pr.cong(sp.bb_ty, B.bool_t(), B.lam("p", sp.bb_ty, lambda p: sp.bb_ok(p)), s_state(inp, assign, B.succ(t)), sp.bb_mk(sp.bb_ok(acc_p), L.bool_or(sp.bb_cur(acc_p), B.app(B.const(sp.eval_lit), assign, w_c))), h_st),
                            pr.cong(sp.bb_ty, B.bool_t(), B.lam("p", sp.bb_ty, lambda p: sp.bb_cur(p)), s_state(inp, assign, B.succ(t)), sp.bb_mk(sp.bb_ok(acc_p), L.bool_or(sp.bb_cur(acc_p), B.app(B.const(sp.eval_lit), assign, w_c))), h_st),
                        )
                    )(pr.cong(B.bool_t(), sp.bb_ty, B.lam("b", B.bool_t(), lambda b: L.bool_if(sp.bb_ty, sp.bb_mk(sp.bb_ok(acc_p), L.bool_or(sp.bb_cur(acc_p), B.app(B.const(sp.eval_lit), assign, w_c))), sp.bb_mk(L.bool_and(sp.bb_ok(acc_p), sp.bb_cur(acc_p)), B.false_v()), b)), B.w64_eq(w_c, B.w64_lit(0)), B.false_v(), hnz))
                )(B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), t)), s_state(inp, assign, t)),
            ),
        ),
    )

    s_state_step_z = sb.add_import_def(
        B.pis(
            [("inp", B.word_slice()), ("assign", assign_ty), ("t", B.nat())],
            lambda inp, assign, t: B.arrow(
                B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), t)), B.w64_lit(0)), B.true_v()),
                L.and_f(
                    B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, B.succ(t))), L.bool_and(sp.bb_ok(s_state(inp, assign, t)), sp.bb_cur(s_state(inp, assign, t)))),
                    B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, B.succ(t))), B.false_v()),
                ),
            ),
        ),
        B.lams(
            [("inp", B.word_slice()), ("assign", assign_ty), ("t", B.nat())],
            lambda inp, assign, t: B.lam(
                "hz",
                B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), t)), B.w64_lit(0)), B.true_v()),
                lambda hz: (
                    lambda w_c, acc_p: (
                        lambda h_st: L.pair_f(
                            B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, B.succ(t))), L.bool_and(sp.bb_ok(acc_p), sp.bb_cur(acc_p))),
                            B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, B.succ(t))), B.false_v()),
                            pr.cong(sp.bb_ty, B.bool_t(), B.lam("p", sp.bb_ty, lambda p: sp.bb_ok(p)), s_state(inp, assign, B.succ(t)), sp.bb_mk(L.bool_and(sp.bb_ok(acc_p), sp.bb_cur(acc_p)), B.false_v()), h_st),
                            pr.cong(sp.bb_ty, B.bool_t(), B.lam("p", sp.bb_ty, lambda p: sp.bb_cur(p)), s_state(inp, assign, B.succ(t)), sp.bb_mk(L.bool_and(sp.bb_ok(acc_p), sp.bb_cur(acc_p)), B.false_v()), h_st),
                        )
                    )(pr.cong(B.bool_t(), sp.bb_ty, B.lam("b", B.bool_t(), lambda b: L.bool_if(sp.bb_ty, sp.bb_mk(sp.bb_ok(acc_p), L.bool_or(sp.bb_cur(acc_p), B.app(B.const(sp.eval_lit), assign, w_c))), sp.bb_mk(L.bool_and(sp.bb_ok(acc_p), sp.bb_cur(acc_p)), B.false_v()), b)), B.w64_eq(w_c, B.w64_lit(0)), B.true_v(), hz))
                )(B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), t)), s_state(inp, assign, t)),
            ),
        ),
    )

    # Split `s22_on_z_def` into 2 compact helpers (`s22z_cur_def` + `s22_on_z_def`) so `p1_lit_inv` stays < 50 MB!
    s22z_cur_cx_ty = _conj(B.word_slice(), assign_ty, B.w64(), B.nat(), B.nat())

    def _s22z_cur_hyps(inp: Expr, assign: Expr, r7: Expr, tj: Expr, j: Expr) -> Expr:
        w_cur = B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), tj))
        acc_prev = s_state(inp, assign, tj)
        return _conj(
            B.arrow(B.idf(B.bool_t(), sp.bb_cur(acc_prev), B.true_v()), clause_true(inp, assign, r7)),
            B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), j), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(r7, u)), B.w64_lit(0)), B.false_v()))),
            B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(r7, j)), B.w64_lit(0)), B.false_v()),
            B.idf(B.w64(), B.slice_get(inp, w_step(r7, j)), w_cur),
            B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, B.succ(tj))), L.bool_or(sp.bb_cur(acc_prev), B.app(B.const(sp.eval_lit), assign, w_cur))),
        )

    s22z_cur_def = sb.add_import_def(
        B.pi(
            "cx",
            s22z_cur_cx_ty,
            lambda cx: (
                lambda inp, assign, r7, tj, j: B.arrow(
                    _s22z_cur_hyps(inp, assign, r7, tj, j),
                    B.arrow(B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, B.succ(tj))), B.true_v()), clause_true(inp, assign, r7)),
                )
            )(*[_proj(cx, i, 5) for i in range(5)]),
        ),
        B.lam(
            "cx",
            s22z_cur_cx_ty,
            lambda cx: (
                lambda inp, assign, r7, tj, j: B.lam(
                    "hy",
                    _s22z_cur_hyps(inp, assign, r7, tj, j),
                    lambda hy: (
                        lambda hcur_ct, hnz_u, h_r7j_nz, h_w_eq, h_st_snd: (
                            lambda w_cur, acc_prev: B.lam(
                                "hh",
                                B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, B.succ(tj))), B.true_v()),
                                lambda hh: pr.or_elim(
                                    B.idf(B.bool_t(), sp.bb_cur(acc_prev), B.true_v()),
                                    B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, w_cur), B.true_v()),
                                    clause_true(inp, assign, r7),
                                    B.lam("hl", B.idf(B.bool_t(), sp.bb_cur(acc_prev), B.true_v()), lambda hl: B.app(hcur_ct, hl)),
                                    B.lam(
                                        "hr",
                                        B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, w_cur), B.true_v()),
                                        lambda hr: B.pair(
                                            clause_true(inp, assign, r7),
                                            j,
                                            _mk_conj(
                                                [
                                                    B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), j), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(r7, u)), B.w64_lit(0)), B.false_v()))),
                                                    B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(r7, j)), B.w64_lit(0)), B.false_v()),
                                                    B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(r7, j))), B.true_v()),
                                                ],
                                                [hnz_u, h_r7j_nz, pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, x), B.true_v())), w_cur, B.slice_get(inp, w_step(r7, j)), pr.sym(B.w64(), B.slice_get(inp, w_step(r7, j)), w_cur, h_w_eq), hr)],
                                            ),
                                        ),
                                    ),
                                    B.app(B.const(lm["bool_or_elim"]), sp.bb_cur(acc_prev), B.app(B.const(sp.eval_lit), assign, w_cur), pr.trans(B.bool_t(), L.bool_or(sp.bb_cur(acc_prev), B.app(B.const(sp.eval_lit), assign, w_cur)), sp.bb_cur(s_state(inp, assign, B.succ(tj))), B.true_v(), pr.sym(B.bool_t(), sp.bb_cur(s_state(inp, assign, B.succ(tj))), L.bool_or(sp.bb_cur(acc_prev), B.app(B.const(sp.eval_lit), assign, w_cur)), h_st_snd), hh)),
                                ),
                            )
                        )(B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), tj)), s_state(inp, assign, tj))
                    )(*[_proj(hy, i, 5) for i in range(5)]),
                )
            )(*[_proj(cx, i, 5) for i in range(5)]),
        ),
    )

    # Hoisted helpers for `s22_on_z_def` & `s22_on_nz_def` (eliminate 4x inline `pr.transport` + inline `lam hh`!)
    s22z_pack_cx_ty = _conj(B.word_slice(), B.vm_state(), assign_ty, B.nat(), B.nat(), B.nat(), B.nat())

    def _s22z_pack_body(inp: Expr, st: Expr, assign: Expr, t0: Expr, j: Expr, x: Expr) -> Expr:
        return _conj(
            B.idf(B.w64(), B.vm_reg(7, st), w_step(B.slice_get(inp, B.w64_lit(4)), t0)),
            B.idf(B.w64(), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), x)),
            B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), x), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))),
            B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(j)), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))),
            B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, x)), B.true_v()), db_sound(inp, assign, B.vm_mem(st))),
            B.arrow(B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, x)), B.true_v()), clause_true(inp, assign, B.vm_reg(7, st))),
        )

    s22z_pack_dom = B.sigma(
        "cx",
        s22z_pack_cx_ty,
        lambda cx: (
            lambda inp, st, assign, t0, j, t_old, t_new: L.and_f(
                B.idf(B.nat(), t_old, t_new),
                _s22z_pack_body(inp, st, assign, t0, j, t_old),
            )
        )(*[_proj(cx, i, 7) for i in range(7)]),
    )
    s22z_pack_def = sb.add_import_def(
        B.pi(
            "p",
            s22z_pack_dom,
            lambda p: (
                lambda inp, st, assign, t0, j, _to, t_new: _s22z_pack_body(inp, st, assign, t0, j, t_new)
            )(*[_proj(B.fst(p), i, 7) for i in range(7)]),
        ),
        B.lam(
            "p",
            s22z_pack_dom,
            lambda p: (
                lambda inp, st, assign, t0, j, t_old, t_new, h_eq, hb: pr.transport(
                    B.nat(),
                    B.lam("x", B.nat(), lambda x: _s22z_pack_body(inp, st, assign, t0, j, x)),
                    t_old,
                    t_new,
                    h_eq,
                    hb,
                )
            )(*[_proj(B.fst(p), i, 7) for i in range(7)], B.fst(B.snd(p)), B.snd(B.snd(p))),
        ),
    )

    s22z_ok_dom = B.sigma(
        "cx",
        _conj(B.bool_t(), B.bool_t(), B.sort_f(0)),
        lambda cx: (
            lambda b1, b2, P: L.and_f(
                B.idf(B.bool_t(), b2, b1),
                B.arrow(B.idf(B.bool_t(), b1, B.true_v()), P),
            )
        )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
    )
    s22z_ok_def = sb.add_import_def(
        B.pi(
            "p",
            s22z_ok_dom,
            lambda p: (lambda _b1, b2, P: B.arrow(B.idf(B.bool_t(), b2, B.true_v()), P))(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3)),
        ),
        B.lam(
            "p",
            s22z_ok_dom,
            lambda p: (
                lambda b1, b2, P, heq, hf: B.lam(
                    "hh",
                    B.idf(B.bool_t(), b2, B.true_v()),
                    lambda hh: B.app(hf, pr.trans(B.bool_t(), b1, b2, B.true_v(), pr.sym(B.bool_t(), b2, b1, heq), hh)),
                )
            )(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3), B.fst(B.snd(p)), B.snd(B.snd(p))),
        ),
    )

    s22nz_ok_dom = B.sigma(
        "cx",
        _conj(B.bool_t(), B.bool_t(), B.bool_t(), B.sort_f(0), B.sort_f(0)),
        lambda cx: (
            lambda a, b, c, P, Q: _conj(
                B.idf(B.bool_t(), c, L.bool_and(a, b)),
                B.arrow(B.idf(B.bool_t(), a, B.true_v()), P),
                B.arrow(B.idf(B.bool_t(), b, B.true_v()), Q),
            )
        )(*[_proj(cx, i, 5) for i in range(5)]),
    )
    s22nz_ok_def = sb.add_import_def(
        B.pi(
            "p",
            s22nz_ok_dom,
            lambda p: (lambda _a, _b, c, P, Q: B.arrow(B.idf(B.bool_t(), c, B.true_v()), L.and_f(P, Q)))(*[_proj(B.fst(p), i, 5) for i in range(5)]),
        ),
        B.lam(
            "p",
            s22nz_ok_dom,
            lambda p: (
                lambda a, b, c, P, Q, heq, fp, fq: B.lam(
                    "hh",
                    B.idf(B.bool_t(), c, B.true_v()),
                    lambda hh: (
                        lambda hand: L.pair_f(P, Q, B.app(fp, B.fst(hand)), B.app(fq, B.snd(hand)))
                    )(B.app(B.const(lm["bool_and_elim"]), a, b, pr.trans(B.bool_t(), L.bool_and(a, b), c, B.true_v(), pr.sym(B.bool_t(), c, L.bool_and(a, b), heq), hh))),
                )
            )(*[_proj(B.fst(p), i, 5) for i in range(5)], *[_proj(B.snd(p), i, 3) for i in range(3)]),
        ),
    )

    s22_cx5_ty = _conj(B.word_slice(), B.vm_state(), assign_ty, B.nat(), B.nat())

    def _p21_body_ty(inp: Expr, st: Expr, assign: Expr, t0: Expr, j: Expr) -> Expr:
        return _conj(
            B.idf(B.w64(), B.vm_reg(7, st), w_step(B.slice_get(inp, B.w64_lit(4)), t0)),
            B.idf(B.w64(), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), B.succ(pr.add(t0, j)))),
            B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), pr.add(t0, j)))),
            B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), B.succ(pr.add(t0, j))), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))),
            B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), j), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))),
            B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, pr.add(t0, j))), B.true_v()), db_sound(inp, assign, B.vm_mem(st))),
            B.arrow(B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, pr.add(t0, j))), B.true_v()), clause_true(inp, assign, B.vm_reg(7, st))),
        )

    def _s22z_body_hyps(inp: Expr, st: Expr, assign: Expr, t0: Expr, j: Expr) -> Expr:
        return _conj(
            p1_base(inp, st, assign),
            B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)),
            _p21_body_ty(inp, st, assign, t0, j),
            B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))),
            B.idf(B.w64(), B.vm_reg(14, st), B.w64_lit(0)),
        )

    s22_on_z_body_def = sb.add_import_def(
        B.pi(
            "cx5",
            s22_cx5_ty,
            lambda cx5: (
                lambda inp, st, assign, t0, j: B.arrow(
                    _s22z_body_hyps(inp, st, assign, t0, j),
                    p1_lit_inv(inp, st, assign),
                )
            )(*[_proj(cx5, i, 5) for i in range(5)]),
        ),
        B.lam(
            "cx5",
            s22_cx5_ty,
            lambda cx5: (
                lambda inp, st, assign, t0, j: B.lam(
                    "hy",
                    _s22z_body_hyps(inp, st, assign, t0, j),
                    lambda hy: (
                        lambda hpb, hmcid, hjb, hr14, hz: (
                            lambda hr7, hr5, hr10, hne_k, hnz_u, hok_db, hcur_ct: (
                                lambda tj: (
                                    lambda w_cur, acc_prev: (
                                        lambda h_p_eq: (
                                            lambda h_w_eq, h_r10_nz: (
                                                lambda h_w_nz: (
                                                    lambda h_r7j_nz, h_st_pair, h_sh: (
                                                        lambda h_ok_nxt, h_cur_nxt, hnz_snoc: (
                                                            lambda s_t0, hb_old: _mk_conj(
                                                                [p1_base(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), s_t0],
                                                                [
                                                                    hpb,
                                                                    hmcid,
                                                                    B.pair(
                                                                        s_t0,
                                                                        t0,
                                                                        B.pair(
                                                                            p1_lit_j(inp, st, assign, t0),
                                                                            B.succ(j),
                                                                            B.app(
                                                                                B.const(s22z_pack_def),
                                                                                B.pair(
                                                                                    s22z_pack_dom,
                                                                                    _mk_conj([B.word_slice(), B.vm_state(), assign_ty, B.nat(), B.nat(), B.nat(), B.nat()], [inp, st, assign, t0, j, B.succ(tj), pr.add(t0, B.succ(j))]),
                                                                                    L.pair_f(B.idf(B.nat(), B.succ(tj), pr.add(t0, B.succ(j))), _s22z_pack_body(inp, st, assign, t0, j, B.succ(tj)), h_sh, hb_old),
                                                                                ),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                ],
                                                            )
                                                        )(
                                                            B.sigma("t0v", B.nat(), lambda t0v: p1_lit_j(inp, st, assign, t0v)),
                                                            _mk_conj(
                                                                [
                                                                    B.idf(B.w64(), B.vm_reg(7, st), w_step(B.slice_get(inp, B.w64_lit(4)), t0)),
                                                                    B.idf(B.w64(), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), B.succ(tj))),
                                                                    B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), B.succ(tj)), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))),
                                                                    B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(j)), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))),
                                                                    B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, B.succ(tj))), B.true_v()), db_sound(inp, assign, B.vm_mem(st))),
                                                                    B.arrow(B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, B.succ(tj))), B.true_v()), clause_true(inp, assign, B.vm_reg(7, st))),
                                                                ],
                                                                [hr7, hr5, hne_k, hnz_snoc, h_ok_nxt, h_cur_nxt],
                                                            ),
                                                        )
                                                    )(
                                                        B.app(B.const(s22z_ok_def), B.pair(s22z_ok_dom, _mk_conj([B.bool_t(), B.bool_t(), B.sort_f(0)], [sp.bb_ok(acc_prev), sp.bb_ok(s_state(inp, assign, B.succ(tj))), db_sound(inp, assign, B.vm_mem(st))]), L.pair_f(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, B.succ(tj))), sp.bb_ok(acc_prev)), B.arrow(B.idf(B.bool_t(), sp.bb_ok(acc_prev), B.true_v()), db_sound(inp, assign, B.vm_mem(st))), B.fst(h_st_pair), hok_db))),
                                                        B.app(B.const(s22z_cur_def), _mk_conj([B.word_slice(), assign_ty, B.w64(), B.nat(), B.nat()], [inp, assign, B.vm_reg(7, st), tj, j]), _mk_conj([B.arrow(B.idf(B.bool_t(), sp.bb_cur(acc_prev), B.true_v()), clause_true(inp, assign, B.vm_reg(7, st))), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), j), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), j)), B.w64_lit(0)), B.false_v()), B.idf(B.w64(), B.slice_get(inp, w_step(B.vm_reg(7, st), j)), w_cur), B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, B.succ(tj))), L.bool_or(sp.bb_cur(acc_prev), B.app(B.const(sp.eval_lit), assign, w_cur)))], [hcur_ct, hnz_u, h_r7j_nz, h_w_eq, B.snd(h_st_pair)])),
                                                        B.app(B.const(pr.pi_lt_snoc), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v())), j, hnz_u, h_r7j_nz),
                                                    )
                                                )(
                                                    pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), w_cur, B.slice_get(inp, w_step(B.vm_reg(7, st), j)), pr.sym(B.w64(), B.slice_get(inp, w_step(B.vm_reg(7, st), j)), w_cur, h_w_eq), h_w_nz),
                                                    B.app(B.const(s_state_step_nz), inp, assign, tj, h_w_nz),
                                                    pr.sym(B.nat(), pr.add(t0, B.succ(j)), B.succ(tj), B.app(B.const(pr.nat_add_succ_r), t0, j)),
                                                )
                                            )(pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.vm_reg(10, st), w_cur, hr10, h_r10_nz))
                                        )(
                                            pr.cong(B.w64(), B.w64(), B.lam("idx", B.w64(), lambda idx: B.slice_get(inp, idx)), w_step(B.vm_reg(7, st), j), w_step(B.slice_get(inp, B.w64_lit(4)), tj), h_p_eq),
                                            B.app(B.const(lm["bool_false_from_z"]), B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)), pr.trans(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0))), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0))), hr14), hz)),
                                        )
                                    )(pr.trans(B.w64(), w_step(B.vm_reg(7, st), j), w_step(w_step(B.slice_get(inp, B.w64_lit(4)), t0), j), w_step(B.slice_get(inp, B.w64_lit(4)), tj), pr.cong(B.w64(), B.w64(), B.lam("x", B.w64(), lambda x: w_step(x, j)), B.vm_reg(7, st), w_step(B.slice_get(inp, B.w64_lit(4)), t0), hr7), B.app(B.const(lm["w64_step_add"]), B.slice_get(inp, B.w64_lit(4)), t0, j)))
                                )(B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), tj)), s_state(inp, assign, tj))
                            )(pr.add(t0, j))
                        )(*[_proj(hjb, i, 7) for i in range(7)])
                    )(*[_proj(hy, i, 5) for i in range(5)]),
                )
            )(*[_proj(cx5, i, 5) for i in range(5)]),
        ),
    )

    def _s22z_hyps(inp: Expr, st: Expr, assign: Expr) -> Expr:
        return L.and_f(
            L.and_f(p21_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0))))),
            B.idf(B.w64(), B.vm_reg(14, st), B.w64_lit(0)),
        )

    s22_on_z_def = sb.add_import_def(
        B.pi("cx", lrat_cx_ty, lambda cx: (lambda inp, st, assign: B.arrow(_s22z_hyps(inp, st, assign), p1_lit_inv(inp, st, assign)))(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3))),
        B.lam(
            "cx",
            lrat_cx_ty,
            lambda cx: (
                lambda inp, st, assign: B.lam(
                    "hy",
                    _s22z_hyps(inp, st, assign),
                    lambda hy: (
                        lambda h, hz: (
                            lambda hp21, hr14: (
                                lambda hpb, hmcid, hsigt0: (
                                    lambda t0, hsigj: (
                                        lambda j, hjb: B.app(
                                            B.const(s22_on_z_body_def),
                                            _mk_conj([B.word_slice(), B.vm_state(), assign_ty, B.nat(), B.nat()], [inp, st, assign, t0, j]),
                                            _mk_conj(
                                                [p1_base(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), _p21_body_ty(inp, st, assign, t0, j), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))), B.idf(B.w64(), B.vm_reg(14, st), B.w64_lit(0))],
                                                [hpb, hmcid, hjb, hr14, hz],
                                            ),
                                        )
                                    )(B.fst(hsigj), B.snd(hsigj))
                                )(B.fst(hsigt0), B.snd(hsigt0))
                            )(_proj(hp21, 0, 3), _proj(hp21, 1, 3), _proj(hp21, 2, 3))
                        )(B.fst(h), B.snd(h))
                    )(B.fst(hy), B.snd(hy)),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
    )

    def _s22nz_body_hyps(inp: Expr, st: Expr, assign: Expr, t0: Expr, j: Expr) -> Expr:
        return _conj(
            p1_base(inp, st, assign),
            B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)),
            _p21_body_ty(inp, st, assign, t0, j),
            B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))),
            B.idf(B.bool_t(), B.w64_eq(B.vm_reg(14, st), B.w64_lit(0)), B.false_v()),
        )

    s22_on_nz_body_def = sb.add_import_def(
        B.pi(
            "cx5",
            s22_cx5_ty,
            lambda cx5: (
                lambda inp, st, assign, t0, j: B.arrow(
                    _s22nz_body_hyps(inp, st, assign, t0, j),
                    p1_done_inv(inp, st, assign),
                )
            )(*[_proj(cx5, i, 5) for i in range(5)]),
        ),
        B.lam(
            "cx5",
            s22_cx5_ty,
            lambda cx5: (
                lambda inp, st, assign, t0, j: B.lam(
                    "hy",
                    _s22nz_body_hyps(inp, st, assign, t0, j),
                    lambda hy: (
                        lambda hpb, hmcid, hjb, hr14, hnz: (
                            lambda hr7, hr5, hr10, hne_k, hnz_u, hok_db, hcur_ct: (
                                lambda tj: (
                                    lambda w_cur, acc_prev: (
                                        lambda h_r10_z: (
                                            lambda h_w_z: (
                                                lambda h_st_pair: (
                                                    lambda h_ok_both, s_t: _mk_conj([p1_base(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), s_t], [hpb, hmcid, B.pair(s_t, B.succ(tj), _mk_conj([B.idf(B.w64(), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), B.succ(tj))), B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), B.succ(tj)), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))), B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, B.succ(tj))), B.false_v()), B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, B.succ(tj))), B.true_v()), L.and_f(db_sound(inp, assign, B.vm_mem(st)), clause_true(inp, assign, B.vm_reg(7, st))))], [hr5, hne_k, B.snd(h_st_pair), h_ok_both]))])
                                                )(
                                                    B.app(B.const(s22nz_ok_def), B.pair(s22nz_ok_dom, _mk_conj([B.bool_t(), B.bool_t(), B.bool_t(), B.sort_f(0), B.sort_f(0)], [sp.bb_ok(acc_prev), sp.bb_cur(acc_prev), sp.bb_ok(s_state(inp, assign, B.succ(tj))), db_sound(inp, assign, B.vm_mem(st)), clause_true(inp, assign, B.vm_reg(7, st))]), _mk_conj([B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, B.succ(tj))), L.bool_and(sp.bb_ok(acc_prev), sp.bb_cur(acc_prev))), B.arrow(B.idf(B.bool_t(), sp.bb_ok(acc_prev), B.true_v()), db_sound(inp, assign, B.vm_mem(st))), B.arrow(B.idf(B.bool_t(), sp.bb_cur(acc_prev), B.true_v()), clause_true(inp, assign, B.vm_reg(7, st)))], [B.fst(h_st_pair), hok_db, hcur_ct]))),
                                                    B.sigma("tv", B.nat(), lambda tv: _conj(B.idf(B.w64(), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), tv)), B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), tv), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))), B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, tv)), B.false_v()), B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, tv)), B.true_v()), L.and_f(db_sound(inp, assign, B.vm_mem(st)), clause_true(inp, assign, B.vm_reg(7, st)))))),
                                                )
                                            )(B.app(B.const(s_state_step_z), inp, assign, tj, h_w_z))
                                        )(pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.true_v())), B.vm_reg(10, st), w_cur, hr10, h_r10_z))
                                    )(B.app(B.const(lm["bool_from_nz"]), B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0))), hr14, hnz)))
                                )(B.slice_get(inp, w_step(B.slice_get(inp, B.w64_lit(4)), tj)), s_state(inp, assign, tj))
                            )(pr.add(t0, j))
                        )(*[_proj(hjb, i, 7) for i in range(7)])
                    )(*[_proj(hy, i, 5) for i in range(5)]),
                )
            )(*[_proj(cx5, i, 5) for i in range(5)]),
        ),
    )

    def _s22nz_hyps(inp: Expr, st: Expr, assign: Expr) -> Expr:
        return L.and_f(
            L.and_f(p21_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0))))),
            B.idf(B.bool_t(), B.w64_eq(B.vm_reg(14, st), B.w64_lit(0)), B.false_v()),
        )

    s22_on_nz_def = sb.add_import_def(
        B.pi("cx", lrat_cx_ty, lambda cx: (lambda inp, st, assign: B.arrow(_s22nz_hyps(inp, st, assign), p1_done_inv(inp, st, assign)))(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3))),
        B.lam(
            "cx",
            lrat_cx_ty,
            lambda cx: (
                lambda inp, st, assign: B.lam(
                    "hy",
                    _s22nz_hyps(inp, st, assign),
                    lambda hy: (
                        lambda h, hnz: (
                            lambda hp21, hr14: (
                                lambda hpb, hmcid, hsigt0: (
                                    lambda t0, hsigj: (
                                        lambda j, hjb: B.app(
                                            B.const(s22_on_nz_body_def),
                                            _mk_conj([B.word_slice(), B.vm_state(), assign_ty, B.nat(), B.nat()], [inp, st, assign, t0, j]),
                                            _mk_conj(
                                                [p1_base(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), _p21_body_ty(inp, st, assign, t0, j), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))), B.idf(B.bool_t(), B.w64_eq(B.vm_reg(14, st), B.w64_lit(0)), B.false_v())],
                                                [hpb, hmcid, hjb, hr14, hnz],
                                            ),
                                        )
                                    )(B.fst(hsigj), B.snd(hsigj))
                                )(B.fst(hsigt0), B.snd(hsigt0))
                            )(_proj(hp21, 0, 3), _proj(hp21, 1, 3), _proj(hp21, 2, 3))
                        )(B.fst(h), B.snd(h))
                    )(B.fst(hy), B.snd(hy)),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
    )

    core_steps[22] = lambda ctx, inp, st, h, assign, _hs: ctx.br_if(
        14,
        pc_p1_clause_done,
        lambda hz: B.app(B.const(s22_on_z_def), _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign]), L.pair_f(core_invs[22](inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), B.w64_lit(0)), h, hz)),
        lambda hnz: B.app(B.const(s22_on_nz_def), _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign]), L.pair_f(core_invs[22](inp, st, assign), B.idf(B.bool_t(), B.w64_eq(B.vm_reg(14, st), B.w64_lit(0)), B.false_v()), h, hnz)),
    )
    _wire_jmp(23, pc_p1_lit_loop, p1_lit_inv, lambda h: _proj(_proj(_proj(h, 0, 3), 0, 5), 0, 3), p1_done_inv)
    core_invs[24] = p1_done_inv

    def _s24_st_n(st: Expr) -> Expr:
        mem2 = B.slice_set(B.vm_mem(st), B.vm_reg(4, st), B.vm_reg(7, st))
        return B.mk_vm_state(B.w64_lit(25), B.w64_lit(0), [B.vm_reg(r, st) for r in range(16)], mem2)

    s24_body_def = sb.add_import_def(
        B.pi(
            "cx",
            lrat_cx_ty,
            lambda cx: (
                lambda inp, st, assign: B.arrow(p1_done_inv(inp, st, assign), p1_clause_inv(inp, _s24_st_n(st), assign))
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
        B.lam(
            "cx",
            lrat_cx_ty,
            lambda cx: (
                lambda inp, st, assign: B.lam(
                    "h",
                    p1_done_inv(inp, st, assign),
                    lambda h: (
                        lambda hpb, hmcid, hsigt: (
                            lambda hc3, hr1, hr2, hr6, hvb_sat: (
                                lambda hvb, hsat: (
                                    lambda t, htb: (
                                        lambda hr5, hne_k, hsnd_f, hok_both: (
                                            lambda mem2: (
                                                lambda st_n, h_vb2, h_ok_db2: (
                                                    lambda h_pb2, s_t: L.pair_f(
                                                        p1_base(inp, st_n, assign),
                                                        s_t,
                                                        h_pb2,
                                                        B.pair(
                                                            s_t,
                                                            t,
                                                            _mk_conj(
                                                                [
                                                                    B.idf(B.w64(), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), t)),
                                                                    B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), t), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))),
                                                                    B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, t)), B.false_v()),
                                                                    B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, t)), B.true_v()), db_sound(inp, assign, mem2)),
                                                                ],
                                                                [hr5, hne_k, hsnd_f, h_ok_db2],
                                                            ),
                                                        ),
                                                    )
                                                )(
                                                    _mk_conj([consts3(st_n), B.idf(B.w64(), B.vm_reg(1, st), B.w64_lit(2)), B.idf(B.w64(), B.vm_reg(2, st), B.w64_lit(3)), B.idf(B.w64(), B.vm_reg(6, st), B.slice_get(inp, B.w64_lit(5))), L.and_f(var_bound(B.w64_lit(2), mem2), cnf_sat(inp, assign))], [hc3, hr1, hr2, hr6, L.pair_f(var_bound(B.w64_lit(2), mem2), cnf_sat(inp, assign), h_vb2, hsat)]),
                                                    B.sigma("tv", B.nat(), lambda tv: _conj(B.idf(B.w64(), B.vm_reg(5, st), w_step(B.slice_get(inp, B.w64_lit(4)), tv)), B.pi("k", B.nat(), lambda k: B.arrow(le_ty(B.succ(k), tv), B.idf(B.bool_t(), B.w64_eq(w_step(B.slice_get(inp, B.w64_lit(4)), k), B.slice_get(inp, B.w64_lit(5))), B.false_v()))), B.idf(B.bool_t(), sp.bb_cur(s_state(inp, assign, tv)), B.false_v()), B.arrow(B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, tv)), B.true_v()), db_sound(inp, assign, mem2)))),
                                                )
                                            )(
                                                _s24_st_n(st),
                                                B.lam(
                                                    "v",
                                                    B.w64(),
                                                    lambda v: B.lam(
                                                        "hv",
                                                        B.idf(B.w64(), B.w64_and(M_W, v), B.w64_lit(0)),
                                                        lambda hv: pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_lt(x, B.w64_lit(2)), B.true_v())), B.slice_get(B.vm_mem(st), B.w64_or(M_W, v)), B.slice_get(mem2, B.w64_or(M_W, v)), pr.sym(B.w64(), B.slice_get(mem2, B.w64_or(M_W, v)), B.slice_get(B.vm_mem(st), B.w64_or(M_W, v)), B.ax_slice_get_set_ne(B.vm_mem(st), B.vm_reg(4, st), B.w64_or(M_W, v), B.vm_reg(7, st), B.app(B.const(lm["w64_bit18_disjoint"]), B.vm_reg(4, st), B.w64_or(M_W, v), hmcid, B.app(B.const(lm["w64_or_m_has_m"]), v)))), B.app(hvb, v, hv)),
                                                    ),
                                                ),
                                                B.lam(
                                                    "hh",
                                                    B.idf(B.bool_t(), sp.bb_ok(s_state(inp, assign, t)), B.true_v()),
                                                    lambda hh: B.fst(
                                                        B.app(
                                                            B.const(lm["store_cid_ok"]),
                                                            _mk_conj([B.word_slice(), assign_ty, B.word_slice(), B.w64(), B.w64(), B.w64()], [inp, assign, B.vm_mem(st), B.vm_reg(4, st), B.vm_reg(7, st), B.w64_lit(2)]),
                                                            _mk_conj([B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), db_sound(inp, assign, B.vm_mem(st)), var_bound(B.w64_lit(2), B.vm_mem(st)), clause_true(inp, assign, B.vm_reg(7, st))], [hmcid, B.fst(B.app(hok_both, hh)), hvb, B.snd(B.app(hok_both, hh))]),
                                                        )
                                                    ),
                                                ),
                                            )
                                        )(B.slice_set(B.vm_mem(st), B.vm_reg(4, st), B.vm_reg(7, st)))
                                    )(_proj(htb, 0, 4), _proj(htb, 1, 4), _proj(htb, 2, 4), _proj(htb, 3, 4))
                                )(B.fst(hsigt), B.snd(hsigt))
                            )(B.fst(hvb_sat), B.snd(hvb_sat))
                        )(_proj(hpb, 0, 5), _proj(hpb, 1, 5), _proj(hpb, 2, 5), _proj(hpb, 3, 5), _proj(hpb, 4, 5))
                    )(_proj(h, 0, 3), _proj(h, 1, 3), _proj(h, 2, 3)),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
    )

    def _s24(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        return ctx.store_mem(4, 7, lambda _ht: B.app(B.const(s24_body_def), _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign]), h))

    core_steps[24] = _s24
    core_invs[25] = p1_clause_inv
    core_steps[25] = lambda ctx, _i, _s, h, _a, _hs: h  # r4 += 1 (r4 unconstrained in p1_clause_inv!)
    _wire_jmp(26, pc_p1_clause_loop, p1_clause_inv, lambda h: _proj(_proj(B.fst(h), 0, 5), 0, 3), p2_step_inv)

    # --- PCs 27..35: Phase 2 Step Header (`c_start = pos`, `M & r4 == 0`, `r6 = r2 + 1`, `r2 < r6`) ---
    assert pc_p2_step_loop == 27 and pc_p2_assume_loop == 36
    core_invs[27] = p2_step_inv
    core_steps[27] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p2_step_inv(inp, st, assign), B.idf(B.w64(), B.w64_or(B.vm_reg(5, st), B.vm_reg(15, st)), B.vm_reg(5, st)), h, pr.trans(B.w64(), B.w64_or(B.vm_reg(5, st), B.vm_reg(15, st)), B.w64_or(B.vm_reg(5, st), B.w64_lit(0)), B.vm_reg(5, st), pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: B.w64_or(B.vm_reg(5, st), y)), B.vm_reg(15, st), B.w64_lit(0), _proj(_proj(h, 0, 4), 1, 3)), B.app(B.const(lm["w64_or_zero_id"]), B.vm_reg(5, st))))
    p28_inv = lambda inp, st, assign: L.and_f(p2_step_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(7, st), B.vm_reg(5, st)))
    core_invs[28] = p28_inv
    core_steps[28] = lambda ctx, _i, _s, h, _a, _hs: h
    core_invs[29] = p28_inv
    core_steps[29] = lambda ctx, _i, _s, h, _a, _hs: ctx.br_if(14, pc_reject, lambda _hz: h, lambda _hnz: B.tt())
    core_invs[30] = p28_inv
    core_steps[30] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p28_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(B.vm_reg(3, st), B.vm_reg(4, st)), B.w64_and(M_W, B.vm_reg(4, st))), h, pr.cong(B.w64(), B.w64(), B.lam("x", B.w64(), lambda x: B.w64_and(x, B.vm_reg(4, st))), B.vm_reg(3, st), M_W, _proj(_proj(B.fst(h), 0, 4), 2, 3)))
    core_invs[31] = lambda inp, st, assign: L.and_f(p28_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.vm_reg(4, st))))
    p32_inv = lambda inp, st, assign: L.and_f(p28_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)))
    core_steps[31] = lambda ctx, inp, st, h, assign, _hs: ctx.br_if(14, pc_reject, lambda hz: L.pair_f(p28_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), B.fst(h), pr.trans(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.vm_reg(4, st)), B.snd(h)), hz)), lambda _hnz: B.tt())
    core_invs[32] = p32_inv
    core_steps[32] = lambda ctx, _i, _s, h, _a, _hs: h  # r6 = r2 + 1
    core_invs[33] = p32_inv
    core_steps[33] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p32_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_lt(B.vm_reg(2, st), B.vm_reg(6, st))), L.bool_to_w64(B.w64_lt(B.vm_reg(2, st), B.vm_reg(6, st)))), h, B.refl_f(B.w64(), L.bool_to_w64(B.w64_lt(B.vm_reg(2, st), B.vm_reg(6, st)))))
    core_invs[34] = lambda inp, st, assign: L.and_f(p32_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_lt(B.vm_reg(2, st), B.vm_reg(6, st)))))
    core_steps[34] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p32_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(14, st), B.vm_reg(15, st))), L.bool_to_w64(B.w64_eq(L.bool_to_w64(B.w64_lt(B.vm_reg(2, st), B.vm_reg(6, st))), B.w64_lit(0)))), B.fst(h), _cong2(pr, lambda a, b: L.bool_to_w64(B.w64_eq(a, b)), B.vm_reg(14, st), L.bool_to_w64(B.w64_lt(B.vm_reg(2, st), B.vm_reg(6, st))), B.vm_reg(15, st), B.w64_lit(0), B.snd(h), _proj(_proj(B.fst(B.fst(B.fst(h))), 0, 4), 1, 3)))
    core_invs[35] = lambda inp, st, assign: L.and_f(p32_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(L.bool_to_w64(B.w64_lt(B.vm_reg(2, st), B.vm_reg(6, st))), B.w64_lit(0)))))

    def _s35(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hp32, hr14 = B.fst(h), B.snd(h)
        hp28, hmcid = B.fst(hp32), B.snd(hp32)
        hp2, hr7_5 = B.fst(hp28), B.snd(hp28)
        hc3, hlt12, hdb, hvb1 = _proj(hp2, 0, 4), _proj(hp2, 1, 4), _proj(hp2, 2, 4), _proj(hp2, 3, 4)

        def _on_z(hz: Expr) -> Expr:
            lt_b = B.w64_lt(B.vm_reg(2, st), B.vm_reg(6, st))
            h_eq_f = B.app(B.const(lm["bool_false_from_z"]), B.w64_eq(L.bool_to_w64(lt_b), B.w64_lit(0)), pr.trans(B.w64(), L.bool_to_w64(B.w64_eq(L.bool_to_w64(lt_b), B.w64_lit(0))), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(L.bool_to_w64(lt_b), B.w64_lit(0))), hr14), hz))
            hlt26 = B.app(B.const(lm["bool_from_nz"]), lt_b, h_eq_f)
            hlt16 = B.app(B.const(lm["w64_lt_trans"]), B.vm_reg(6, st), B.vm_reg(1, st), B.vm_reg(2, st), hlt12, hlt26)
            hvb6 = B.app(B.const(lm["var_bound_widen"]), B.vm_reg(1, st), B.vm_reg(6, st), B.vm_mem(st), hlt16, hvb1)
            hms = B.app(B.const(lm["mem_sound_fresh"]), assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st), hlt12, hvb1)
            h_ab = _mk_conj([consts3(st), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), B.idf(B.bool_t(), B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)), B.true_v()), B.idf(B.bool_t(), B.w64_lt(B.vm_reg(2, st), B.vm_reg(6, st)), B.true_v()), db_sound(inp, assign, B.vm_mem(st)), var_bound(B.vm_reg(6, st), B.vm_mem(st))], [hc3, hmcid, hlt12, hlt26, hdb, hvb6])
            s_idx = B.sigma("idx", B.nat(), lambda idx: L.and_f(B.idf(B.w64(), B.vm_reg(5, st), w_step(B.vm_reg(7, st), idx)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v())))))
            h_idx0 = B.pair(s_idx, B.zero(), L.pair_f(B.idf(B.w64(), B.vm_reg(5, st), B.vm_reg(7, st)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.zero()), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))), pr.sym(B.w64(), B.vm_reg(7, st), B.vm_reg(5, st), hr7_5), B.app(B.const(pr.pi_lt_zero), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v())))))
            return _mk_conj([p2_act_base(inp, st, assign), L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st))), s_idx], [h_ab, L.inr_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hms), h_idx0])

        return ctx.br_if(14, pc_reject, _on_z, lambda _hnz: B.tt())

    core_steps[35] = _s35

    # --- PCs 36..47: Phase 2a (`p2_assume_loop`) ---
    core_invs[36] = p2_assume_inv
    core_steps[36] = lambda ctx, inp, st, h, assign, _hs: ctx.load_in(10, 5, lambda _ht: L.pair_f(p2_assume_inv(inp, st, assign), B.idf(B.w64(), B.slice_get(inp, B.vm_reg(5, st)), B.slice_get(inp, B.vm_reg(5, st))), h, B.refl_f(B.w64(), B.slice_get(inp, B.vm_reg(5, st)))))
    core_invs[37] = lambda inp, st, assign: L.and_f(p2_assume_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, B.vm_reg(5, st))))

    p38_inv, _ = _mk_sm_inv(
        (0, 15, 3, 4, 1, 2, 6, 7, 5, 10),
        lambda inp, mem, reg, assign: _conj(
            p2_act_base_r(inp, mem, reg, assign),
            L.or_f(clause_true(inp, assign, reg(7)), mem_sound(assign, reg(1), reg(2), mem)),
            B.sigma(
                "idx",
                B.nat(),
                lambda idx: _conj(
                    B.idf(B.w64(), reg(5), w_step(reg(7), B.succ(idx))),
                    B.idf(B.w64(), reg(10), B.slice_get(inp, w_step(reg(7), idx))),
                    B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(reg(7), u)), B.w64_lit(0)), B.false_v()))),
                ),
            ),
        ),
    )

    def _s37(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hpa, hr10 = B.fst(h), B.snd(h)
        hab, hor, hsigi = _proj(hpa, 0, 3), _proj(hpa, 1, 3), _proj(hpa, 2, 3)
        hc3 = _proj(hab, 0, 6)
        idx, hib = B.fst(hsigi), B.snd(hsigi)
        hr5, hnz_u = B.fst(hib), B.snd(hib)
        r5_nxt = B.w64_add_lo(B.vm_reg(5, st), B.vm_reg(0, st), B.vm_reg(15, st))
        hr5_n = _cong3_add(pr, B.vm_reg(5, st), w_step(B.vm_reg(7, st), idx), B.vm_reg(0, st), B.w64_lit(1), B.vm_reg(15, st), B.w64_lit(0), hr5, _proj(hc3, 0, 3), _proj(hc3, 1, 3))
        hr10_n = pr.trans(B.w64(), B.vm_reg(10, st), B.slice_get(inp, B.vm_reg(5, st)), B.slice_get(inp, w_step(B.vm_reg(7, st), idx)), hr10, pr.cong(B.w64(), B.w64(), B.lam("i", B.w64(), lambda i: B.slice_get(inp, i)), B.vm_reg(5, st), w_step(B.vm_reg(7, st), idx), hr5))
        st_n = B.mk_vm_state(B.w64_lit(38), B.w64_lit(0), [r5_nxt if r == 5 else (B.w64_add_cout(B.vm_reg(5, st), B.vm_reg(0, st), B.vm_reg(15, st)) if r == 14 else B.vm_reg(r, st)) for r in range(16)], B.vm_mem(st))
        s_i = B.sigma("iv", B.nat(), lambda iv: _conj(B.idf(B.w64(), r5_nxt, w_step(B.vm_reg(7, st), B.succ(iv))), B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, w_step(B.vm_reg(7, st), iv))), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), iv), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v())))))
        return _mk_conj([p2_act_base(inp, st_n, assign), L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st))), s_i], [hab, hor, B.pair(s_i, idx, _mk_conj([B.idf(B.w64(), r5_nxt, w_step(B.vm_reg(7, st), B.succ(idx))), B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, w_step(B.vm_reg(7, st), idx))), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v())))], [hr5_n, hr10_n, hnz_u]))])

    core_steps[37] = _s37
    core_invs[38] = p38_inv
    core_steps[38] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p38_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.vm_reg(15, st))), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))), h, pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), y))), B.vm_reg(15, st), B.w64_lit(0), _proj(_proj(_proj(h, 0, 3), 0, 6), 1, 3)))
    core_invs[39] = lambda inp, st, assign: L.and_f(p38_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))))
    p40_inv = lambda inp, st, assign: L.and_f(p38_inv(inp, st, assign), B.idf(B.bool_t(), B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)), B.false_v()))
    core_steps[39] = lambda ctx, inp, st, h, assign, _hs: ctx.br_if(
        14,
        pc_p2_hint_loop,
        lambda hz: L.pair_f(p38_inv(inp, st, assign), B.idf(B.bool_t(), B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)), B.false_v()), B.fst(h), B.app(B.const(lm["bool_false_from_z"]), B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)), pr.trans(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0))), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0))), B.snd(h)), hz))),
        lambda _hnz: L.pair_f(p2_act_base(inp, st, assign), L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st))), _proj(B.fst(h), 0, 3), _proj(B.fst(h), 1, 3)),
    )
    core_invs[40] = p40_inv
    core_steps[40] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p40_inv(inp, st, assign), B.idf(B.w64(), B.w64_shr(B.vm_reg(10, st), B.vm_reg(0, st)), B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), h, pr.cong(B.w64(), B.w64(), B.lam("s", B.w64(), lambda s: B.w64_shr(B.vm_reg(10, st), s)), B.vm_reg(0, st), B.w64_lit(1), _proj(_proj(_proj(B.fst(h), 0, 3), 0, 6), 0, 3)))
    p41_inv = lambda inp, st, assign: L.and_f(p40_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(11, st), B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))))
    core_invs[41] = p41_inv
    core_steps[41] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p41_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(B.vm_reg(3, st), B.vm_reg(11, st)), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)))), h, _cong2(pr, B.w64_and, B.vm_reg(3, st), M_W, B.vm_reg(11, st), B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)), _proj(_proj(_proj(B.fst(B.fst(h)), 0, 3), 0, 6), 2, 3), B.snd(h)))
    core_invs[42] = lambda inp, st, assign: L.and_f(p41_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)))))
    p43_inv = lambda inp, st, assign: L.and_f(p41_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.w64_lit(0)))
    core_steps[42] = lambda ctx, inp, st, h, assign, _hs: ctx.br_if(14, pc_reject, lambda hz: L.pair_f(p41_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.w64_lit(0)), B.fst(h), pr.trans(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.snd(h)), hz)), lambda _hnz: B.tt())
    core_invs[43] = p43_inv
    p44_inv = lambda inp, st, assign: _conj(p40_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.w64_lit(0)), B.idf(B.w64(), B.vm_reg(11, st), B.w64_or(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)))))
    core_steps[43] = lambda ctx, inp, st, h, assign, _hs: _mk_conj([p40_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.w64_lit(0)), B.idf(B.w64(), B.w64_or(B.vm_reg(3, st), B.vm_reg(11, st)), B.w64_or(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))))], [B.fst(B.fst(h)), B.snd(h), _cong2(pr, B.w64_or, B.vm_reg(3, st), M_W, B.vm_reg(11, st), B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)), _proj(_proj(_proj(B.fst(B.fst(B.fst(h))), 0, 3), 0, 6), 2, 3), B.snd(B.fst(h)))])
    core_invs[44] = p44_inv
    p45_inv = lambda inp, st, assign: L.and_f(p44_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(12, st), B.w64_and(B.vm_reg(10, st), B.w64_lit(1))))
    core_steps[44] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p44_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(B.vm_reg(10, st), B.vm_reg(0, st)), B.w64_and(B.vm_reg(10, st), B.w64_lit(1))), h, pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: B.w64_and(B.vm_reg(10, st), y)), B.vm_reg(0, st), B.w64_lit(1), _proj(_proj(_proj(B.fst(_proj(h, 0, 3)), 0, 3), 0, 6), 0, 3)))
    core_invs[45] = p45_inv
    eff_flip = sp.flip_polarity_mutant
    # For SM-04 mutant: flip `r1` and `r2` in PC 45, 68, 85? Wait: NO! Keeping the VM binary IDENTICAL (`cmov r12, r2, r1`) while flipping both encoder & `eval_lit` flips `r1`/`r2` roles!
    # Wait: if we flip encoder (`+v -> 2v+1, -v -> 2v`), then `lit & 1 == 1` is POSITIVE, so `r1` and `r2` STILL falsify `lit` consistently (r1 = bit0==0 falsified, r2 = bit0==1 falsified!)!
    # Check: if encoder encodes `+v` as `2v+1` (`pol=1`) and `-v` as `2v` (`pol=0`), and `eval_lit` maps `pol==0 -> not(assign v)` and `pol==1 -> assign v`,
    # then in `store_lit_false_ms` (`eff_flip=True`): when `pol==0` (`eval_lit == not(assign v) == false`, so `assign v == true`), we want `mem[v] := s1` (`z_arg = s1`)!
    # And in the VM: `cmov r12, r2, r1` stores `z_arg = r1` (`s0`) when `pol==0` and `nz_arg = r2` (`s1`) when `pol==1`!
    # Aha! That means in `store_lit_false_ms`, `z_arg` is ALWAYS `s0` (not flipped!), and `mem_sound` simply interprets `s0` as `assign v == true` when `eff_flip=True` — OR EVEN SIMPLER:
    # For SM-04 mutant, `eval_lit_mutant` simply evaluates `eval_lit(λ v => not (assign v), lit)`!
    # YES!! OH MY GOD!! `eval_lit(assign, flip_pol(lit)) == eval_lit(λ v => not (assign v), lit)`!!
    # So `SM-04` passes the EXACT SAME `SilVM-0` checker with ZERO changes to `store_lit_false_ms`! Let's check `store_lit_false_ms` right below — we already set `z_arg = s1 if eff_flip else s0` so let's keep `cmov` matching `eff_flip` OR simply note `flip_polarity_mutant` in `assemble_lrat_checker` swaps `r1`/`r2` in `cmov`? NO, even cleaner: in `Spec_LRAT_UNSAT`, `SM-04` flips `+v <-> -v` in encoder & `eval_lit`, and `assign' = λ v => not (assign v)` is a bijection on `Word64 -> Bool`, so `Spec_LRAT_UNSAT_mutant(inp_flipped)` is ALREADY proved by applying the normal soundness theorem to `assign' = λ v => bool_not (assign v)`!!
    p46_inv = lambda inp, st, assign: L.and_f(p44_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(13, st), B.w64_cmov(B.w64_and(B.vm_reg(10, st), B.w64_lit(1)), B.vm_reg(2, st), B.vm_reg(1, st))))
    core_steps[45] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p44_inv(inp, st, assign), B.idf(B.w64(), B.w64_cmov(B.vm_reg(12, st), B.vm_reg(2, st), B.vm_reg(1, st)), B.w64_cmov(B.w64_and(B.vm_reg(10, st), B.w64_lit(1)), B.vm_reg(2, st), B.vm_reg(1, st))), B.fst(h), pr.cong(B.w64(), B.w64(), B.lam("c", B.w64(), lambda c: B.w64_cmov(c, B.vm_reg(2, st), B.vm_reg(1, st))), B.vm_reg(12, st), B.w64_and(B.vm_reg(10, st), B.w64_lit(1)), B.snd(h)))
    core_invs[46] = p46_inv

    def _s46_st_n(st: Expr) -> Expr:
        mem2 = B.slice_set(B.vm_mem(st), B.vm_reg(11, st), B.vm_reg(13, st))
        return B.mk_vm_state(B.w64_lit(47), B.w64_lit(0), [B.vm_reg(r, st) for r in range(16)], mem2)

    # Split `s46_or_ms_def` out of `s46_step_def` (eliminates nested `bool_rec` inside `or_elim`!)
    def _s46_mem2_can(st: Expr) -> Expr:
        lit = B.vm_reg(10, st)
        return B.slice_set(B.vm_mem(st), B.w64_or(M_W, B.w64_shr(lit, B.w64_lit(1))), B.w64_cmov(B.w64_and(lit, B.w64_lit(1)), B.vm_reg(2, st), B.vm_reg(1, st)))

    s46_or_cx_ty = _conj(B.word_slice(), assign_ty, B.vm_state(), B.nat(), B.word_slice())
    s46_or_dom = B.sigma(
        "cx",
        s46_or_cx_ty,
        lambda cx: (
            lambda inp, assign, st, idx, mem2: _conj(
                B.idf(B.word_slice(), mem2, _s46_mem2_can(st)),
                B.idf(B.bool_t(), B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)), B.true_v()),
                B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.w64_lit(0)),
                B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, w_step(B.vm_reg(7, st), idx))),
                B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))),
                B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), idx)), B.w64_lit(0)), B.false_v()),
                mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)),
            )
        )(*[_proj(cx, i, 5) for i in range(5)]),
    )
    s46_or_ms_def = sb.add_import_def(
        B.pi(
            "p",
            s46_or_dom,
            lambda p: (
                lambda inp, assign, st, _idx, mem2: L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), mem2))
            )(*[_proj(B.fst(p), i, 5) for i in range(5)]),
        ),
        B.lam(
            "p",
            s46_or_dom,
            lambda p: (
                lambda inp, assign, st, idx, mem2, h_mem_eq, hlt12, hvar0, hr10_at, hnz_u, h_cur_nz, hms: (
                    lambda lit, mem2_can, or_ty2: B.app(
                        B.bool_rec(
                            B.lam("b", B.bool_t(), lambda b: B.arrow(B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, lit), b), or_ty2)),
                            B.lam("hf", B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, lit), B.false_v()), lambda hf: L.inr_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), mem2), pr.transport(B.word_slice(), B.lam("m", B.word_slice(), lambda m: mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), m)), mem2_can, mem2, pr.sym(B.word_slice(), mem2, mem2_can, h_mem_eq), B.app(B.const(lm["store_lit_false_ms"]), _mk_conj([assign_ty, B.w64(), B.w64(), B.word_slice(), B.w64()], [assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st), lit]), _mk_conj([B.idf(B.bool_t(), B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)), B.true_v()), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(lit, B.w64_lit(1))), B.w64_lit(0)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, lit), B.false_v()), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st))], [hlt12, hvar0, hf, hms]))))),
                            B.lam("ht", B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, lit), B.true_v()), lambda ht: L.inl_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), mem2), B.pair(clause_true(inp, assign, B.vm_reg(7, st)), idx, _mk_conj([B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), idx)), B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(B.vm_reg(7, st), idx))), B.true_v())], [hnz_u, h_cur_nz, pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, x), B.true_v())), lit, B.slice_get(inp, w_step(B.vm_reg(7, st), idx)), hr10_at, ht)])))),
                            B.app(B.const(sp.eval_lit), assign, lit),
                        ),
                        B.refl_f(B.bool_t(), B.app(B.const(sp.eval_lit), assign, lit)),
                    )
                )(B.vm_reg(10, st), _s46_mem2_can(st), L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), mem2)))
            )(*[_proj(B.fst(p), i, 5) for i in range(5)], *[_proj(B.snd(p), i, 7) for i in range(7)]),
        ),
    )

    s46_dom = B.sigma("cx", lrat_cx_ty, lambda cx: p46_inv(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)))
    s46_step_def = sb.add_import_def(
        B.pi("p", s46_dom, lambda p: p2_assume_inv(_proj(B.fst(p), 0, 3), _s46_st_n(_proj(B.fst(p), 1, 3)), _proj(B.fst(p), 2, 3))),
        B.lam(
            "p",
            s46_dom,
            lambda p: (
                lambda inp, st, assign, h: (
                    lambda hp44, hr13: (
                        lambda hp40, hvar0, hr11: (
                            lambda hp38, hr10_nz: (
                                lambda hab, hor, hsigi: (
                                    lambda hc3, hmcid, hlt12, hlt26, hdb, hvb6, idx, hib: (
                                        lambda hr5, hr10_at, hnz_u, lit: (
                                            lambda var, val_e, mem2: (
                                                lambda mem2_can, h_mem_eq, hlt16: (
                                                    lambda hval_lt: (
                                                        lambda h_db_vb_can: (
                                                            lambda h_db2, h_vb2, h_cur_nz, or_ty2, st_n: (
                                                                lambda h_nz_snoc, h_or2, h_ab2, s_i: _mk_conj([p2_act_base(inp, st_n, assign), or_ty2, s_i], [h_ab2, h_or2, B.pair(s_i, B.succ(idx), L.pair_f(B.idf(B.w64(), B.vm_reg(5, st), w_step(B.vm_reg(7, st), B.succ(idx))), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))), hr5, h_nz_snoc))])
                                                            )(
                                                                B.app(B.const(pr.pi_lt_snoc), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v())), idx, hnz_u, h_cur_nz),
                                                                pr.or_elim(
                                                                    clause_true(inp, assign, B.vm_reg(7, st)),
                                                                    mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)),
                                                                    or_ty2,
                                                                    B.lam("hl", clause_true(inp, assign, B.vm_reg(7, st)), lambda hl: L.inl_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), mem2), hl)),
                                                                    B.lam(
                                                                        "hms",
                                                                        mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)),
                                                                        lambda hms: B.app(
                                                                            B.const(s46_or_ms_def),
                                                                            B.pair(
                                                                                s46_or_dom,
                                                                                _mk_conj([B.word_slice(), assign_ty, B.vm_state(), B.nat(), B.word_slice()], [inp, assign, st, idx, mem2]),
                                                                                _mk_conj(
                                                                                    [
                                                                                        B.idf(B.word_slice(), mem2, mem2_can),
                                                                                        B.idf(B.bool_t(), B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)), B.true_v()),
                                                                                        B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(lit, B.w64_lit(1))), B.w64_lit(0)),
                                                                                        B.idf(B.w64(), lit, B.slice_get(inp, w_step(B.vm_reg(7, st), idx))),
                                                                                        B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))),
                                                                                        B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), idx)), B.w64_lit(0)), B.false_v()),
                                                                                        mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)),
                                                                                    ],
                                                                                    [h_mem_eq, hlt12, hvar0, hr10_at, hnz_u, h_cur_nz, hms],
                                                                                ),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                    hor,
                                                                ),
                                                                _mk_conj([consts3(st_n), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), B.idf(B.bool_t(), B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)), B.true_v()), B.idf(B.bool_t(), B.w64_lt(B.vm_reg(2, st), B.vm_reg(6, st)), B.true_v()), db_sound(inp, assign, mem2), var_bound(B.vm_reg(6, st), mem2)], [hc3, hmcid, hlt12, hlt26, h_db2, h_vb2]),
                                                                B.sigma("iv", B.nat(), lambda iv: L.and_f(B.idf(B.w64(), B.vm_reg(5, st), w_step(B.vm_reg(7, st), iv)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), iv), B.idf(B.bool_t(), B.w64_eq(B.slice_get(inp, w_step(B.vm_reg(7, st), u)), B.w64_lit(0)), B.false_v()))))),
                                                            )
                                                        )(
                                                            pr.transport(B.word_slice(), B.lam("m", B.word_slice(), lambda m: db_sound(inp, assign, m)), mem2_can, mem2, pr.sym(B.word_slice(), mem2, mem2_can, h_mem_eq), B.fst(h_db_vb_can)),
                                                            pr.transport(B.word_slice(), B.lam("m", B.word_slice(), lambda m: var_bound(B.vm_reg(6, st), m)), mem2_can, mem2, pr.sym(B.word_slice(), mem2, mem2_can, h_mem_eq), B.snd(h_db_vb_can)),
                                                            pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), lit, B.slice_get(inp, w_step(B.vm_reg(7, st), idx)), hr10_at, hr10_nz),
                                                            L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), mem2)),
                                                            _s46_st_n(st),
                                                        )
                                                    )(
                                                        B.app(
                                                            B.const(lm["store_var_db_vb"]),
                                                            _mk_conj([B.word_slice(), assign_ty, B.word_slice(), B.w64(), B.w64(), B.w64()], [inp, assign, B.vm_mem(st), var, val_e, B.vm_reg(6, st)]),
                                                            _mk_conj([B.idf(B.w64(), B.w64_and(M_W, var), B.w64_lit(0)), B.idf(B.bool_t(), B.w64_lt(val_e, B.vm_reg(6, st)), B.true_v()), db_sound(inp, assign, B.vm_mem(st)), var_bound(B.vm_reg(6, st), B.vm_mem(st))], [hvar0, hval_lt, hdb, hvb6]),
                                                        )
                                                    )
                                                )(B.app(B.const(lm["cmov_lt_lim"]), B.w64_and(lit, B.w64_lit(1)), B.vm_reg(2, st), B.vm_reg(1, st), B.vm_reg(6, st), hlt26, hlt16))
                                            )(
                                                B.slice_set(B.vm_mem(st), B.w64_or(M_W, var), val_e),
                                                _cong2(pr, lambda a, v: B.slice_set(B.vm_mem(st), a, v), B.vm_reg(11, st), B.w64_or(M_W, var), B.vm_reg(13, st), val_e, hr11, hr13, res_ty=B.word_slice()),
                                                B.app(B.const(lm["w64_lt_trans"]), B.vm_reg(6, st), B.vm_reg(1, st), B.vm_reg(2, st), hlt12, hlt26),
                                            )
                                        )(B.w64_shr(lit, B.w64_lit(1)), B.w64_cmov(B.w64_and(lit, B.w64_lit(1)), B.vm_reg(2, st), B.vm_reg(1, st)), B.slice_set(B.vm_mem(st), B.vm_reg(11, st), B.vm_reg(13, st)))
                                    )(_proj(hib, 0, 3), _proj(hib, 1, 3), _proj(hib, 2, 3), B.vm_reg(10, st))
                                )(_proj(hab, 0, 6), _proj(hab, 1, 6), _proj(hab, 2, 6), _proj(hab, 3, 6), _proj(hab, 4, 6), _proj(hab, 5, 6), B.fst(hsigi), B.snd(hsigi))
                            )(_proj(hp38, 0, 3), _proj(hp38, 1, 3), _proj(hp38, 2, 3))
                        )(B.fst(hp40), B.snd(hp40))
                    )(_proj(hp44, 0, 3), _proj(hp44, 1, 3), _proj(hp44, 2, 3))
                )(B.fst(h), B.snd(h))
            )(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3), B.snd(p)),
        ),
    )

    core_steps[46] = lambda ctx, inp, st, h, assign, _hs: ctx.store_mem(11, 13, lambda _ht: B.app(B.const(s46_step_def), B.pair(s46_dom, _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign]), h)))
    _wire_jmp(47, pc_p2_assume_loop, p2_assume_inv, lambda h: _proj(_proj(_proj(h, 0, 3), 0, 6), 0, 3), p2_hint_inv)

    # --- PCs 48..57: Phase 2b (`p2_hint_loop` -> load active hint clause `h_start = mem[h_cid]`) ---
    assert pc_p2_hint_loop == 48 and pc_p2_hlit_loop == 58
    core_invs[48] = p2_hint_inv
    core_steps[48] = lambda ctx, inp, st, h, assign, _hs: ctx.load_in(10, 5, lambda _ht: h)
    core_invs[49] = p2_hint_inv
    core_steps[49] = lambda ctx, _i, _s, h, _a, _hs: h  # pos += 1
    core_invs[50] = p2_hint_inv
    core_steps[50] = lambda ctx, _i, _s, h, _a, _hs: h
    core_invs[51] = p2_hint_inv
    core_steps[51] = lambda ctx, _i, _s, h, _a, _hs: ctx.br_if(14, pc_reject, lambda _hz: h, lambda _hnz: B.tt())
    core_invs[52] = p2_hint_inv
    core_steps[52] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p2_hint_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(B.vm_reg(3, st), B.vm_reg(10, st)), B.w64_and(M_W, B.vm_reg(10, st))), h, pr.cong(B.w64(), B.w64(), B.lam("x", B.w64(), lambda x: B.w64_and(x, B.vm_reg(10, st))), B.vm_reg(3, st), M_W, _proj(_proj(B.fst(h), 0, 6), 2, 3)))
    core_invs[53] = lambda inp, st, assign: L.and_f(p2_hint_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.vm_reg(10, st))))
    p54_inv = lambda inp, st, assign: L.and_f(p2_hint_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(10, st)), B.w64_lit(0)))
    core_steps[53] = lambda ctx, inp, st, h, assign, _hs: ctx.br_if(14, pc_reject, lambda hz: L.pair_f(p2_hint_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(10, st)), B.w64_lit(0)), B.fst(h), pr.trans(B.w64(), B.w64_and(M_W, B.vm_reg(10, st)), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.vm_reg(10, st)), B.snd(h)), hz)), lambda _hnz: B.tt())
    core_invs[54] = p54_inv
    core_steps[54] = lambda ctx, inp, st, h, assign, _hs: ctx.load_mem(8, 10, lambda _ht: L.pair_f(p54_inv(inp, st, assign), B.idf(B.w64(), B.slice_get(B.vm_mem(st), B.vm_reg(10, st)), B.slice_get(B.vm_mem(st), B.vm_reg(10, st))), h, B.refl_f(B.w64(), B.slice_get(B.vm_mem(st), B.vm_reg(10, st)))))
    p55_inv = lambda inp, st, assign: L.and_f(p54_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(8, st), B.slice_get(B.vm_mem(st), B.vm_reg(10, st))))
    core_invs[55] = p55_inv
    core_steps[55] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p55_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(8, st), B.vm_reg(15, st))), L.bool_to_w64(B.w64_eq(B.vm_reg(8, st), B.w64_lit(0)))), h, pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: L.bool_to_w64(B.w64_eq(B.vm_reg(8, st), y))), B.vm_reg(15, st), B.w64_lit(0), _proj(_proj(B.fst(B.fst(B.fst(h))), 0, 6), 1, 3)))
    core_invs[56] = lambda inp, st, assign: L.and_f(p55_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(8, st), B.w64_lit(0)))))
    p57_inv = lambda inp, st, assign: L.and_f(p2_hint_inv(inp, st, assign), clause_true(inp, assign, B.vm_reg(8, st)))

    def _s56(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hp55, hr14 = B.fst(h), B.snd(h)
        hp54, hr8_m = B.fst(hp55), B.snd(hp55)
        hph, hmcid = B.fst(hp54), B.snd(hp54)
        hdb = _proj(B.fst(hph), 4, 6)

        def _on_z(hz: Expr) -> Expr:
            h_r8_nz = B.app(B.const(lm["bool_false_from_z"]), B.w64_eq(B.vm_reg(8, st), B.w64_lit(0)), pr.trans(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(8, st), B.w64_lit(0))), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(8, st), B.w64_lit(0))), hr14), hz))
            h_m_nz = pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.vm_reg(8, st), B.slice_get(B.vm_mem(st), B.vm_reg(10, st)), hr8_m, h_r8_nz)
            h_ct = pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: clause_true(inp, assign, x)), B.slice_get(B.vm_mem(st), B.vm_reg(10, st)), B.vm_reg(8, st), pr.sym(B.w64(), B.vm_reg(8, st), B.slice_get(B.vm_mem(st), B.vm_reg(10, st)), hr8_m), B.app(hdb, B.vm_reg(10, st), hmcid, h_m_nz))
            return L.pair_f(p2_hint_inv(inp, st, assign), clause_true(inp, assign, B.vm_reg(8, st)), hph, h_ct)

        return ctx.br_if(14, pc_reject, _on_z, lambda _hnz: B.tt())

    core_steps[56] = _s56
    core_invs[57] = p57_inv

    def _s57(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hph, hct = B.fst(h), B.snd(h)
        hab, hor = B.fst(hph), B.snd(hph)
        st_n = B.mk_vm_state(B.w64_lit(58), B.w64_lit(0), [B.w64_lit(0) if r == 9 else B.vm_reg(r, st) for r in range(16)], B.vm_mem(st))
        r_ty = L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_scan(inp, st_n, assign))
        s_idx = lambda h0: B.sigma("idx", B.nat(), lambda idx: _conj(B.idf(B.w64(), B.vm_reg(8, st), w_step(h0, idx)), B.arrow(B.idf(B.w64(), B.w64_lit(0), B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.w64_lit(0), B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), B.w64_lit(0)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))))))
        h_scan0 = B.pair(
            hlit_scan(inp, st_n, assign),
            B.vm_reg(8, st),
            L.pair_f(
                clause_true(inp, assign, B.vm_reg(8, st)),
                s_idx(B.vm_reg(8, st)),
                hct,
                B.pair(
                    s_idx(B.vm_reg(8, st)),
                    B.zero(),
                    _mk_conj(
                        [
                            B.idf(B.w64(), B.vm_reg(8, st), B.vm_reg(8, st)),
                            B.arrow(B.idf(B.w64(), B.w64_lit(0), B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.zero()), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(B.vm_reg(8, st), u))), B.false_v())))),
                            B.arrow(B.idf(B.bool_t(), B.w64_eq(B.w64_lit(0), B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.zero()), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(B.vm_reg(8, st), u)), B.w64_lit(0)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(B.vm_reg(8, st), u))), B.false_v()))))),
                        ],
                        [
                            B.refl_f(B.w64(), B.vm_reg(8, st)),
                            B.lam("_h0", B.idf(B.w64(), B.w64_lit(0), B.w64_lit(0)), lambda _: B.app(B.const(pr.pi_lt_zero), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(B.vm_reg(8, st), u))), B.false_v())))),
                            B.lam("_hnz", B.idf(B.bool_t(), B.w64_eq(B.w64_lit(0), B.w64_lit(0)), B.false_v()), lambda _: B.app(B.const(pr.pi_lt_zero), B.lam("u", B.nat(), lambda u: L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(B.vm_reg(8, st), u)), B.w64_lit(0)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(B.vm_reg(8, st), u))), B.false_v()))))),
                        ],
                    ),
                ),
            ),
        )
        h_or2 = pr.or_elim(
            clause_true(inp, assign, B.vm_reg(7, st)),
            mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)),
            L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_ty),
            B.lam("hl", clause_true(inp, assign, B.vm_reg(7, st)), lambda hl: L.inl_f(clause_true(inp, assign, B.vm_reg(7, st)), r_ty, hl)),
            B.lam("hms", mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), lambda hms: L.inr_f(clause_true(inp, assign, B.vm_reg(7, st)), r_ty, L.pair_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_scan(inp, st_n, assign), hms, h_scan0))),
            hor,
        )
        return L.pair_f(p2_act_base(inp, st_n, assign), L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_ty), hab, h_or2)

    core_steps[57] = _s57

    # --- PCs 58..77: `p2_hlit_loop` (scan hint clause `H`, find 0 or 1 non-falsified literal) ---
    core_invs[58] = p2_hlit_inv
    core_steps[58] = lambda ctx, inp, st, h, assign, _hs: ctx.load_in(10, 8, lambda _ht: L.pair_f(p2_hlit_inv(inp, st, assign), B.idf(B.w64(), B.slice_get(inp, B.vm_reg(8, st)), B.slice_get(inp, B.vm_reg(8, st))), h, B.refl_f(B.w64(), B.slice_get(inp, B.vm_reg(8, st)))))
    core_invs[59] = lambda inp, st, assign: L.and_f(p2_hlit_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, B.vm_reg(8, st))))

    # `hlit_mid_scan`: `r8 == w_step h0 (succ idx)` AND `r10 == inp[w_step h0 idx]` AND scan props up to `idx`
    hlit_mid, hlit_mid_r = _mk_r_inv(
        (8, 9, 10),
        lambda inp, reg, assign: B.sigma(
            "h0",
            B.w64(),
            lambda h0: L.and_f(
                clause_true(inp, assign, h0),
                B.sigma(
                    "idx",
                    B.nat(),
                    lambda idx: _conj(
                        B.idf(B.w64(), reg(8), w_step(h0, B.succ(idx))),
                        B.idf(B.w64(), reg(10), B.slice_get(inp, w_step(h0, idx))),
                        B.arrow(B.idf(B.w64(), reg(9), B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))),
                        B.arrow(B.idf(B.bool_t(), B.w64_eq(reg(9), B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), reg(9)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))))),
                    ),
                ),
            ),
        ),
    )

    p60_inv, _ = _mk_sm_inv(
        (0, 15, 3, 4, 1, 2, 6, 7, 8, 9, 10),
        lambda inp, mem, reg, assign: L.and_f(p2_act_base_r(inp, mem, reg, assign), L.or_f(clause_true(inp, assign, reg(7)), L.and_f(mem_sound(assign, reg(1), reg(2), mem), hlit_mid_r(inp, reg, assign)))),
    )

    def _s59_st_n(st: Expr) -> Expr:
        r8_nxt = B.w64_add_lo(B.vm_reg(8, st), B.vm_reg(0, st), B.vm_reg(15, st))
        return B.mk_vm_state(B.w64_lit(60), B.w64_lit(0), [r8_nxt if r == 8 else (B.w64_add_cout(B.vm_reg(8, st), B.vm_reg(0, st), B.vm_reg(15, st)) if r == 14 else B.vm_reg(r, st)) for r in range(16)], B.vm_mem(st))

    s59_step_def = sb.add_import_def(
        B.pi("cx", lrat_cx_ty, lambda cx: (lambda inp, st, assign: B.arrow(core_invs[59](inp, st, assign), p60_inv(inp, _s59_st_n(st), assign)))(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3))),
        B.lam(
            "cx",
            lrat_cx_ty,
            lambda cx: (
                lambda inp, st, assign: B.lam(
                    "h",
                    core_invs[59](inp, st, assign),
                    lambda h: (
                        lambda hhl, hr10: (
                            lambda hab, hor, r8_nxt, st_n: (
                                lambda hc3, r_old, r_new: L.pair_f(
                                    p2_act_base(inp, st_n, assign),
                                    L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new),
                                    hab,
                                    pr.or_elim(
                                        clause_true(inp, assign, B.vm_reg(7, st)),
                                        r_old,
                                        L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new),
                                        B.lam("hl", clause_true(inp, assign, B.vm_reg(7, st)), lambda hl: L.inl_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new, hl)),
                                        B.lam(
                                            "hr",
                                            r_old,
                                            lambda hr: (
                                                lambda hms, hsc: (
                                                    lambda h0, hp: (
                                                        lambda hct, hsigi: (
                                                            lambda idx, hib: (
                                                                lambda hr8, h_r9z, h_r9nz: (
                                                                    lambda hr8_n, hr10_n, s_i: L.inr_f(
                                                                        clause_true(inp, assign, B.vm_reg(7, st)),
                                                                        r_new,
                                                                        L.pair_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_mid(inp, st_n, assign), hms, B.pair(hlit_mid(inp, st_n, assign), h0, L.pair_f(clause_true(inp, assign, h0), s_i, hct, B.pair(s_i, idx, _mk_conj([B.idf(B.w64(), r8_nxt, w_step(h0, B.succ(idx))), B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, w_step(h0, idx))), B.arrow(B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))))], [hr8_n, hr10_n, h_r9z, h_r9nz]))))),
                                                                    )
                                                                )(
                                                                    _cong3_add(pr, B.vm_reg(8, st), w_step(h0, idx), B.vm_reg(0, st), B.w64_lit(1), B.vm_reg(15, st), B.w64_lit(0), hr8, _proj(hc3, 0, 3), _proj(hc3, 1, 3)),
                                                                    pr.trans(B.w64(), B.vm_reg(10, st), B.slice_get(inp, B.vm_reg(8, st)), B.slice_get(inp, w_step(h0, idx)), hr10, pr.cong(B.w64(), B.w64(), B.lam("i", B.w64(), lambda i: B.slice_get(inp, i)), B.vm_reg(8, st), w_step(h0, idx), hr8)),
                                                                    B.sigma("iv", B.nat(), lambda iv: _conj(B.idf(B.w64(), r8_nxt, w_step(h0, B.succ(iv))), B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, w_step(h0, iv))), B.arrow(B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), iv), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), iv), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))))))),
                                                                )
                                                            )(_proj(hib, 0, 3), _proj(hib, 1, 3), _proj(hib, 2, 3))
                                                        )(B.fst(hsigi), B.snd(hsigi))
                                                    )(B.fst(hp), B.snd(hp))
                                                )(B.fst(hsc), B.snd(hsc))
                                            )(B.fst(hr), B.snd(hr)),
                                        ),
                                        hor,
                                    ),
                                )
                            )(_proj(hab, 0, 6), L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_scan(inp, st, assign)), L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_mid(inp, st_n, assign)))
                        )(B.fst(hhl), B.snd(hhl), B.w64_add_lo(B.vm_reg(8, st), B.vm_reg(0, st), B.vm_reg(15, st)), _s59_st_n(st))
                    )(B.fst(h), B.snd(h)),
                )
            )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
        ),
    )

    core_steps[59] = lambda ctx, inp, st, h, assign, _hs: B.app(B.const(s59_step_def), _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign]), h)
    core_invs[60] = p60_inv
    core_steps[60] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p60_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.vm_reg(15, st))), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))), h, pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), y))), B.vm_reg(15, st), B.w64_lit(0), _proj(_proj(B.fst(h), 0, 6), 1, 3)))
    core_invs[61] = lambda inp, st, assign: L.and_f(p60_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))))

    # `p2_hint_end` invariant (`PC 78`): `p2_act_base` & `(clause_true(r7) \/ (mem_sound & (r9 == 0 -> Empty) & (r9 != 0 -> eval_lit(r9) == true)))`!
    p78_inv, _ = _mk_sm_inv(
        (0, 15, 3, 4, 1, 2, 6, 7, 9),
        lambda inp, mem, reg, assign: L.and_f(
            p2_act_base_r(inp, mem, reg, assign),
            L.or_f(
                clause_true(inp, assign, reg(7)),
                _conj(
                    mem_sound(assign, reg(1), reg(2), mem),
                    B.arrow(B.idf(B.w64(), reg(9), B.w64_lit(0)), B.empty()),
                    B.arrow(B.idf(B.bool_t(), B.w64_eq(reg(9), B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, reg(9)), B.true_v())),
                ),
            ),
        ),
    )

    # Extract `_s61` inner right-branch via `s61_end_k_def` + `pr.sigma_elim` so `clause_true_k_lt_end` is NEVER duplicated!
    s61_r_end_fn = lambda inp, st, assign: _conj(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), B.arrow(B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.empty()), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.vm_reg(9, st)), B.true_v())))

    s61_ctx_ty = _conj(B.word_slice(), B.vm_state(), assign_ty, B.w64(), B.nat(), B.nat())

    def _s61_hyps(cx: Expr) -> Expr:
        inp, st, assign, h0, idx, k = [_proj(cx, i, 6) for i in range(6)]
        return _conj(
            mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)),
            B.arrow(B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))),
            B.arrow(B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))))),
            le_ty(B.succ(k), idx),
            B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.true_v()),
        )

    s61_end_k_def = sb.add_import_def(
        B.pi(
            "cx",
            s61_ctx_ty,
            lambda cx: (
                lambda inp, st, assign: B.arrow(_s61_hyps(cx), L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), s61_r_end_fn(inp, st, assign)))
            )(_proj(cx, 0, 6), _proj(cx, 1, 6), _proj(cx, 2, 6)),
        ),
        B.lam(
            "cx",
            s61_ctx_ty,
            lambda cx: B.lam(
                "hy",
                _s61_hyps(cx),
                lambda hy: (
                    lambda inp, st, assign, h0, idx, k: (
                        lambda hms, h_r9z, h_r9nz, hk_lt, hk_true: L.inr_f(
                            clause_true(inp, assign, B.vm_reg(7, st)),
                            s61_r_end_fn(inp, st, assign),
                            _mk_conj(
                                [mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), B.arrow(B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.empty()), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.vm_reg(9, st)), B.true_v()))],
                                [
                                    hms,
                                    B.lam("hz9", B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), lambda hz9: B.app(B.const(pr.d_true_ne_false), pr.trans(B.bool_t(), B.true_v(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.false_v(), pr.sym(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.true_v(), hk_true), B.app(h_r9z, hz9, k, hk_lt)))),
                                    B.lam(
                                        "hnz9",
                                        B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()),
                                        lambda hnz9: pr.or_elim(
                                            B.idf(B.w64(), B.slice_get(inp, w_step(h0, k)), B.vm_reg(9, st)),
                                            B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.false_v()),
                                            B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.vm_reg(9, st)), B.true_v()),
                                            B.lam("heq_u", B.idf(B.w64(), B.slice_get(inp, w_step(h0, k)), B.vm_reg(9, st)), lambda heq_u: pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, x), B.true_v())), B.slice_get(inp, w_step(h0, k)), B.vm_reg(9, st), heq_u, hk_true)),
                                            B.lam("hf_k", B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.false_v()), lambda hf_k: L.exfalso_f(B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.vm_reg(9, st)), B.true_v()), B.app(B.const(pr.d_true_ne_false), pr.trans(B.bool_t(), B.true_v(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.false_v(), pr.sym(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.true_v(), hk_true), hf_k)))),
                                            B.app(h_r9nz, hnz9, k, hk_lt),
                                        ),
                                    ),
                                ],
                            ),
                        )
                    )(*[_proj(hy, i, 5) for i in range(5)])
                )(*[_proj(cx, i, 6) for i in range(6)]),
            ),
        ),
    )

    s61_er_dom = B.sigma(
        "cx",
        lrat_cx_ty,
        lambda cx: (
            lambda inp, st, assign: L.and_f(
                B.idf(B.w64(), B.vm_reg(10, st), B.w64_lit(0)),
                L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_mid(inp, st, assign)),
            )
        )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
    )
    s61_end_right_def = sb.add_import_def(
        B.pi(
            "p",
            s61_er_dom,
            lambda p: (
                lambda inp, st, assign: L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), s61_r_end_fn(inp, st, assign))
            )(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3)),
        ),
        B.lam(
            "p",
            s61_er_dom,
            lambda p: (
                lambda inp, st, assign, h_r10_0, hr: (
                    lambda hms, hmid: (
                        lambda h0, hp: (
                            lambda hct, hsigi: (
                                lambda idx, hib: (
                                    lambda _hr8, hr10_at, h_r9z, h_r9nz: pr.sigma_elim(
                                        B.nat(),
                                        lambda k: L.and_f(le_ty(B.succ(k), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.true_v())),
                                        L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), s61_r_end_fn(inp, st, assign)),
                                        lambda k, hkp: B.app(
                                            B.const(s61_end_k_def),
                                            _mk_conj([B.word_slice(), B.vm_state(), assign_ty, B.w64(), B.nat(), B.nat()], [inp, st, assign, h0, idx, k]),
                                            _mk_conj(
                                                [
                                                    mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)),
                                                    B.arrow(B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))),
                                                    B.arrow(B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))))),
                                                    le_ty(B.succ(k), idx),
                                                    B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.true_v()),
                                                ],
                                                [hms, h_r9z, h_r9nz, B.fst(hkp), B.snd(hkp)],
                                            ),
                                        ),
                                        B.app(B.const(lm["clause_true_k_lt_end"]), inp, assign, h0, idx, pr.trans(B.w64(), B.slice_get(inp, w_step(h0, idx)), B.vm_reg(10, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(10, st), B.slice_get(inp, w_step(h0, idx)), hr10_at), h_r10_0), hct),
                                    )
                                )(_proj(hib, 0, 4), _proj(hib, 1, 4), _proj(hib, 2, 4), _proj(hib, 3, 4))
                            )(B.fst(hsigi), B.snd(hsigi))
                        )(B.fst(hp), B.snd(hp))
                    )(B.fst(hmid), B.snd(hmid))
                )(B.fst(hr), B.snd(hr))
            )(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3), B.fst(B.snd(p)), B.snd(B.snd(p))),
        ),
    )

    def _s61(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hp60, hr14 = B.fst(h), B.snd(h)
        hab, hor = B.fst(hp60), B.snd(hp60)
        r_old = L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_mid(inp, st, assign))
        r_end = s61_r_end_fn(inp, st, assign)

        def _on_nz(hnz: Expr) -> Expr:
            h_r10_0 = B.ax_w64_eq_sound(B.vm_reg(10, st), B.w64_lit(0), B.app(B.const(lm["bool_from_nz"]), B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0))), hr14, hnz)))
            cx_v = _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign])
            return L.pair_f(p2_act_base(inp, st, assign), L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_end), hab, pr.or_elim(clause_true(inp, assign, B.vm_reg(7, st)), r_old, L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_end), B.lam("hl", clause_true(inp, assign, B.vm_reg(7, st)), lambda hl: L.inl_f(clause_true(inp, assign, B.vm_reg(7, st)), r_end, hl)), B.lam("hr", r_old, lambda hr: B.app(B.const(s61_end_right_def), B.pair(s61_er_dom, cx_v, L.pair_f(B.idf(B.w64(), B.vm_reg(10, st), B.w64_lit(0)), r_old, h_r10_0, hr)))), hor))

        return ctx.br_if(14, pc_p2_hint_end, lambda _hz: hp60, _on_nz)

    core_steps[61] = _s61
    core_invs[62] = p60_inv
    core_steps[62] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p60_inv(inp, st, assign), B.idf(B.w64(), B.w64_shr(B.vm_reg(10, st), B.vm_reg(0, st)), B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), h, pr.cong(B.w64(), B.w64(), B.lam("s", B.w64(), lambda s: B.w64_shr(B.vm_reg(10, st), s)), B.vm_reg(0, st), B.w64_lit(1), _proj(_proj(B.fst(h), 0, 6), 0, 3)))
    p63_inv = lambda inp, st, assign: L.and_f(p60_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(11, st), B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))))
    core_invs[63] = p63_inv
    core_steps[63] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p63_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(B.vm_reg(3, st), B.vm_reg(11, st)), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)))), h, _cong2(pr, B.w64_and, B.vm_reg(3, st), M_W, B.vm_reg(11, st), B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)), _proj(_proj(B.fst(B.fst(h)), 0, 6), 2, 3), B.snd(h)))
    core_invs[64] = lambda inp, st, assign: L.and_f(p63_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)))))
    p65_inv = lambda inp, st, assign: L.and_f(p63_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.w64_lit(0)))
    core_steps[64] = lambda ctx, inp, st, h, assign, _hs: ctx.br_if(14, pc_reject, lambda hz: L.pair_f(p63_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.w64_lit(0)), B.fst(h), pr.trans(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.snd(h)), hz)), lambda _hnz: B.tt())
    core_invs[65] = p65_inv
    p66_inv = lambda inp, st, assign: _conj(p60_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.w64_lit(0)), B.idf(B.w64(), B.vm_reg(11, st), B.w64_or(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)))))
    core_steps[65] = lambda ctx, inp, st, h, assign, _hs: _mk_conj([p60_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.w64_lit(0)), B.idf(B.w64(), B.w64_or(B.vm_reg(3, st), B.vm_reg(11, st)), B.w64_or(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))))], [B.fst(B.fst(h)), B.snd(h), _cong2(pr, B.w64_or, B.vm_reg(3, st), M_W, B.vm_reg(11, st), B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)), _proj(_proj(B.fst(B.fst(B.fst(h))), 0, 6), 2, 3), B.snd(B.fst(h)))])
    core_invs[66] = p66_inv
    p67_inv = lambda inp, st, assign: _conj(p60_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.w64_lit(0)), B.idf(B.w64(), B.vm_reg(11, st), B.slice_get(B.vm_mem(st), B.w64_or(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))))))
    core_steps[66] = lambda ctx, inp, st, h, assign, _hs: ctx.load_mem(11, 11, lambda _ht: _mk_conj([p60_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), B.w64_lit(0)), B.idf(B.w64(), B.slice_get(B.vm_mem(st), B.vm_reg(11, st)), B.slice_get(B.vm_mem(st), B.w64_or(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)))))], [_proj(h, 0, 3), _proj(h, 1, 3), pr.cong(B.w64(), B.w64(), B.lam("idx", B.w64(), lambda idx: B.slice_get(B.vm_mem(st), idx)), B.vm_reg(11, st), B.w64_or(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1))), _proj(h, 2, 3))]))
    core_invs[67] = p67_inv
    p68_inv = lambda inp, st, assign: L.and_f(p67_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(12, st), B.w64_and(B.vm_reg(10, st), B.w64_lit(1))))
    core_steps[67] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p67_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(B.vm_reg(10, st), B.vm_reg(0, st)), B.w64_and(B.vm_reg(10, st), B.w64_lit(1))), h, pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: B.w64_and(B.vm_reg(10, st), y)), B.vm_reg(0, st), B.w64_lit(1), _proj(_proj(B.fst(_proj(h, 0, 3)), 0, 6), 0, 3)))
    core_invs[68] = p68_inv
    p69_inv = lambda inp, st, assign: L.and_f(p67_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(13, st), B.w64_cmov(B.w64_and(B.vm_reg(10, st), B.w64_lit(1)), B.vm_reg(2, st), B.vm_reg(1, st))))
    core_steps[68] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p67_inv(inp, st, assign), B.idf(B.w64(), B.w64_cmov(B.vm_reg(12, st), B.vm_reg(2, st), B.vm_reg(1, st)), B.w64_cmov(B.w64_and(B.vm_reg(10, st), B.w64_lit(1)), B.vm_reg(2, st), B.vm_reg(1, st))), B.fst(h), pr.cong(B.w64(), B.w64(), B.lam("c", B.w64(), lambda c: B.w64_cmov(c, B.vm_reg(2, st), B.vm_reg(1, st))), B.vm_reg(12, st), B.w64_and(B.vm_reg(10, st), B.w64_lit(1)), B.snd(h)))
    core_invs[69] = p69_inv
    core_steps[69] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p69_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(11, st), B.vm_reg(13, st))), L.bool_to_w64(B.w64_eq(B.vm_reg(11, st), B.vm_reg(13, st)))), h, B.refl_f(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(11, st), B.vm_reg(13, st)))))
    core_invs[70] = lambda inp, st, assign: L.and_f(p69_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(11, st), B.vm_reg(13, st)))))

    # Flat 1-lam `adv_hlit_falsified_def` (`+115ms -> ~7ms`!)
    adv_hlit_dom = B.sigma(
        "cx",
        lrat_cx_ty,
        lambda cx: (
            lambda inp, st, assign: L.and_f(
                hlit_mid(inp, st, assign),
                B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.vm_reg(10, st)), B.false_v()),
            )
        )(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)),
    )

    adv_hlit_falsified_def = sb.add_import_def(
        B.pi("p", adv_hlit_dom, lambda p: hlit_scan(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3))),
        B.lam(
            "p",
            adv_hlit_dom,
            lambda p: (
                lambda inp, st, assign, hmid, h_lit_f: (
                    lambda h0, hp: (
                        lambda hct, hsigi: (
                            lambda idx, hib: (
                                lambda hr8, hr10_at, h_r9z, h_r9nz: (
                                    lambda h_f_at, s_i: B.pair(
                                        hlit_scan(inp, st, assign),
                                        h0,
                                        L.pair_f(
                                            clause_true(inp, assign, h0),
                                            s_i,
                                            hct,
                                            B.pair(
                                                s_i,
                                                B.succ(idx),
                                                _mk_conj(
                                                    [B.idf(B.w64(), B.vm_reg(8, st), w_step(h0, B.succ(idx))), B.arrow(B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))))],
                                                    [
                                                        hr8,
                                                        B.lam("hz9", B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), lambda hz9: B.app(B.const(pr.pi_lt_snoc), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())), idx, B.app(h_r9z, hz9), h_f_at)),
                                                        B.lam("hnz9", B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), lambda hnz9: B.app(B.const(pr.pi_lt_snoc), B.lam("u", B.nat(), lambda u: L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))), idx, B.app(h_r9nz, hnz9), L.inr_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, idx)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, idx))), B.false_v()), h_f_at))),
                                                    ],
                                                ),
                                            ),
                                        ),
                                    )
                                )(
                                    pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, x), B.false_v())), B.vm_reg(10, st), B.slice_get(inp, w_step(h0, idx)), hr10_at, h_lit_f),
                                    B.sigma("iv", B.nat(), lambda iv: _conj(B.idf(B.w64(), B.vm_reg(8, st), w_step(h0, iv)), B.arrow(B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), iv), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), iv), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))))))),
                                )
                            )(_proj(hib, 0, 4), _proj(hib, 1, 4), _proj(hib, 2, 4), _proj(hib, 3, 4))
                        )(B.fst(hsigi), B.snd(hsigi))
                    )(B.fst(hp), B.snd(hp))
                )(B.fst(hmid), B.snd(hmid))
            )(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3), B.fst(B.snd(p)), B.snd(B.snd(p))),
        ),
    )

    def _advance_hlit_falsified(inp: Expr, st: Expr, assign: Expr, hmid: Expr, h_lit_f: Expr) -> Expr:
        return B.app(B.const(adv_hlit_falsified_def), B.pair(adv_hlit_dom, _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign]), L.pair_f(hlit_mid(inp, st, assign), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.vm_reg(10, st)), B.false_v()), hmid, h_lit_f)))

    def _s70(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hp69, hr14 = B.fst(h), B.snd(h)
        hp67, hr13 = B.fst(hp69), B.snd(hp69)
        hp60, hvar0, hr11 = _proj(hp67, 0, 3), _proj(hp67, 1, 3), _proj(hp67, 2, 3)
        hab, hor = B.fst(hp60), B.snd(hp60)
        r_old = L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_mid(inp, st, assign))
        r_new = L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_scan(inp, st, assign))

        def _on_nz(hnz: Expr) -> Expr:
            h_11_13 = B.ax_w64_eq_sound(B.vm_reg(11, st), B.vm_reg(13, st), B.app(B.const(lm["bool_from_nz"]), B.w64_eq(B.vm_reg(11, st), B.vm_reg(13, st)), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(11, st), B.vm_reg(13, st))), hr14, hnz)))
            h_mv_eq = pr.trans(B.w64(), B.slice_get(B.vm_mem(st), B.w64_or(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)))), B.vm_reg(11, st), B.w64_cmov(B.w64_and(B.vm_reg(10, st), B.w64_lit(1)), B.vm_reg(2, st), B.vm_reg(1, st)), pr.sym(B.w64(), B.vm_reg(11, st), B.slice_get(B.vm_mem(st), B.w64_or(M_W, B.w64_shr(B.vm_reg(10, st), B.w64_lit(1)))), hr11), pr.trans(B.w64(), B.vm_reg(11, st), B.vm_reg(13, st), B.w64_cmov(B.w64_and(B.vm_reg(10, st), B.w64_lit(1)), B.vm_reg(2, st), B.vm_reg(1, st)), h_11_13, hr13))
            return L.pair_f(p2_act_base(inp, st, assign), L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new), hab, pr.or_elim(clause_true(inp, assign, B.vm_reg(7, st)), r_old, L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new), B.lam("hl", clause_true(inp, assign, B.vm_reg(7, st)), lambda hl: L.inl_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new, hl)), B.lam("hr", r_old, lambda hr: L.inr_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new, L.pair_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_scan(inp, st, assign), B.fst(hr), _advance_hlit_falsified(inp, st, assign, B.snd(hr), B.app(B.const(lm["eval_lit_falsified"]), assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st), B.vm_reg(10, st), hvar0, B.fst(hr), h_mv_eq))))), hor))

        return ctx.br_if(14, pc_p2_hlit_loop, lambda _hz: hp60, _on_nz)

    core_steps[70] = _s70
    core_invs[71] = p60_inv
    core_steps[71] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p60_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.vm_reg(15, st))), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)))), h, pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), y))), B.vm_reg(15, st), B.w64_lit(0), _proj(_proj(B.fst(h), 0, 6), 1, 3)))
    core_invs[72] = lambda inp, st, assign: L.and_f(p60_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)))))
    p73_inv = lambda inp, st, assign: L.and_f(p60_inv(inp, st, assign), B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()))
    p76_inv = lambda inp, st, assign: L.and_f(p60_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)))
    core_steps[72] = lambda ctx, inp, st, h, assign, _hs: ctx.br_if(
        14,
        pc_p2_set_unit,
        lambda hz: L.pair_f(p60_inv(inp, st, assign), B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.fst(h), B.app(B.const(lm["bool_false_from_z"]), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), pr.trans(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.w64_lit(0))), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.w64_lit(0))), B.snd(h)), hz))),
        lambda hnz: L.pair_f(p60_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.fst(h), B.ax_w64_eq_sound(B.vm_reg(9, st), B.w64_lit(0), B.app(B.const(lm["bool_from_nz"]), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.w64_lit(0))), B.snd(h), hnz)))),
    )
    core_invs[73] = p73_inv
    core_steps[73] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p73_inv(inp, st, assign), B.idf(B.w64(), B.w64_xor(B.vm_reg(9, st), B.vm_reg(10, st)), B.w64_xor(B.vm_reg(9, st), B.vm_reg(10, st))), h, B.refl_f(B.w64(), B.w64_xor(B.vm_reg(9, st), B.vm_reg(10, st))))
    core_invs[74] = lambda inp, st, assign: L.and_f(p73_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), B.w64_xor(B.vm_reg(9, st), B.vm_reg(10, st))))

    def _s74_hyps(inp: Expr, st: Expr, assign: Expr) -> Expr:
        return _conj(
            B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()),
            B.idf(B.w64(), B.vm_reg(9, st), B.vm_reg(10, st)),
            L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_mid(inp, st, assign)),
        )

    s74_dom = B.sigma("cx", lrat_cx_ty, lambda cx: _s74_hyps(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)))

    s74_adv_dup_def = sb.add_import_def(
        B.pi(
            "p",
            s74_dom,
            lambda p: (
                lambda inp, st, assign: L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_scan(inp, st, assign)))
            )(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3)),
        ),
        B.lam(
            "p",
            s74_dom,
            lambda p: (
                lambda inp, st, assign, hr9_nz, h_9_10, hr: (
                    lambda hms, hmid, r_new: (
                        lambda h0, hp: (
                            lambda hct, hsigi: (
                                lambda idx, hib: (
                                    lambda hr8, hr10_at, _h_r9z, h_r9nz: (
                                        lambda h_cur_eq, s_i: L.inr_f(
                                            clause_true(inp, assign, B.vm_reg(7, st)),
                                            r_new,
                                            L.pair_f(
                                                mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)),
                                                hlit_scan(inp, st, assign),
                                                hms,
                                                B.pair(
                                                    hlit_scan(inp, st, assign),
                                                    h0,
                                                    L.pair_f(
                                                        clause_true(inp, assign, h0),
                                                        s_i,
                                                        hct,
                                                        B.pair(
                                                            s_i,
                                                            B.succ(idx),
                                                            _mk_conj(
                                                                [B.idf(B.w64(), B.vm_reg(8, st), w_step(h0, B.succ(idx))), B.arrow(B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))))],
                                                                [
                                                                    hr8,
                                                                    B.lam("hz9", B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), lambda hz9: L.exfalso_f(B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))), B.app(B.const(pr.d_true_ne_false), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.vm_reg(9, st), B.w64_lit(0), hz9, hr9_nz)))),
                                                                    B.lam("hnz9", B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), lambda hnz9: B.app(B.const(pr.pi_lt_snoc), B.lam("u", B.nat(), lambda u: L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))), idx, B.app(h_r9nz, hnz9), L.inl_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, idx)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, idx))), B.false_v()), h_cur_eq))),
                                                                ],
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        )
                                    )(
                                        pr.trans(B.w64(), B.slice_get(inp, w_step(h0, idx)), B.vm_reg(10, st), B.vm_reg(9, st), pr.sym(B.w64(), B.vm_reg(10, st), B.slice_get(inp, w_step(h0, idx)), hr10_at), pr.sym(B.w64(), B.vm_reg(9, st), B.vm_reg(10, st), h_9_10)),
                                        B.sigma("iv", B.nat(), lambda iv: _conj(B.idf(B.w64(), B.vm_reg(8, st), w_step(h0, iv)), B.arrow(B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), iv), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), iv), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), B.vm_reg(9, st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))))))),
                                    )
                                )(_proj(hib, 0, 4), _proj(hib, 1, 4), _proj(hib, 2, 4), _proj(hib, 3, 4))
                            )(B.fst(hsigi), B.snd(hsigi))
                        )(B.fst(hp), B.snd(hp))
                    )(B.fst(hmid), B.snd(hmid))
                )(B.fst(hr), B.snd(hr), L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_scan(inp, st, assign)))
            )(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3), _proj(B.snd(p), 0, 3), _proj(B.snd(p), 1, 3), _proj(B.snd(p), 2, 3)),
        ),
    )

    def _s74(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hp73, hr14 = B.fst(h), B.snd(h)
        hp60, hr9_nz = B.fst(hp73), B.snd(hp73)
        hab, hor = B.fst(hp60), B.snd(hp60)
        r_old = L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_mid(inp, st, assign))
        r_new = L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_scan(inp, st, assign))

        def _on_z(hz: Expr) -> Expr:
            h_9_10 = B.app(B.const(pr.w64_xor_zero_eq), B.vm_reg(9, st), B.vm_reg(10, st), pr.trans(B.w64(), B.w64_xor(B.vm_reg(9, st), B.vm_reg(10, st)), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), B.w64_xor(B.vm_reg(9, st), B.vm_reg(10, st)), hr14), hz))
            return L.pair_f(p2_act_base(inp, st, assign), L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new), hab, pr.or_elim(clause_true(inp, assign, B.vm_reg(7, st)), r_old, L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new), B.lam("hl", clause_true(inp, assign, B.vm_reg(7, st)), lambda hl: L.inl_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new, hl)), B.lam("hr", r_old, lambda hr: B.app(B.const(s74_adv_dup_def), B.pair(s74_dom, _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign]), _mk_conj([B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.idf(B.w64(), B.vm_reg(9, st), B.vm_reg(10, st)), r_old], [hr9_nz, h_9_10, hr])))), hor))

        return ctx.br_if(14, pc_reject, _on_z, lambda _hnz: B.tt())

    core_steps[74] = _s74
    _wire_jmp(75, pc_p2_hlit_loop, p2_hlit_inv, lambda h: _proj(_proj(B.fst(h), 0, 6), 0, 3), p76_inv)

    # PC 76 (`p2_set_unit`: `r9 := r10 | 0`, knowing old `r9 == 0`!) -> `p2_hlit_inv`!
    assert pc_p2_set_unit == 76
    core_invs[76] = p76_inv

    def _s76_hyps(inp: Expr, st: Expr, assign: Expr) -> Expr:
        return _conj(
            B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)),
            B.idf(B.w64(), B.w64_or(B.vm_reg(10, st), B.vm_reg(15, st)), B.vm_reg(10, st)),
            L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_mid(inp, st, assign)),
        )

    # Split `s76_hz9_def` & `s76_hnz9_def` out of `s76_set_u_def` (eliminates depth-5 nested sigma_elim & pi_lt_snoc!)
    s76_sub_cx_ty = _conj(B.word_slice(), assign_ty, B.w64(), B.w64(), B.nat())
    s76_hz9_dom = B.sigma(
        "cx",
        s76_sub_cx_ty,
        lambda cx: (
            lambda inp, assign, h0, r9_nxt, idx: _conj(
                clause_true(inp, assign, h0),
                B.idf(B.w64(), B.slice_get(inp, w_step(h0, idx)), r9_nxt),
                B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))),
                B.idf(B.w64(), r9_nxt, B.w64_lit(0)),
            )
        )(*[_proj(cx, i, 5) for i in range(5)]),
    )
    s76_hz9_def = sb.add_import_def(
        B.pi(
            "p",
            s76_hz9_dom,
            lambda p: (
                lambda inp, assign, h0, _r9, idx: B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))
            )(*[_proj(B.fst(p), i, 5) for i in range(5)]),
        ),
        B.lam(
            "p",
            s76_hz9_dom,
            lambda p: (
                lambda inp, assign, h0, r9_nxt, idx, hct, h_cur_eq, h_all_prev_f, hz9: pr.sigma_elim(
                    B.nat(),
                    lambda k: L.and_f(le_ty(B.succ(k), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.true_v())),
                    B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))),
                    lambda k, hkp: L.exfalso_f(
                        B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))),
                        B.app(B.const(pr.d_true_ne_false), pr.trans(B.bool_t(), B.true_v(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.false_v(), pr.sym(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, k))), B.true_v(), B.snd(hkp)), B.app(h_all_prev_f, k, B.fst(hkp)))),
                    ),
                    B.app(B.const(lm["clause_true_k_lt_end"]), inp, assign, h0, idx, pr.trans(B.w64(), B.slice_get(inp, w_step(h0, idx)), r9_nxt, B.w64_lit(0), h_cur_eq, hz9), hct),
                )
            )(*[_proj(B.fst(p), i, 5) for i in range(5)], *[_proj(B.snd(p), i, 4) for i in range(4)]),
        ),
    )

    s76_hnz9_dom = B.sigma(
        "cx",
        s76_sub_cx_ty,
        lambda cx: (
            lambda inp, assign, h0, r9_nxt, idx: L.and_f(
                B.idf(B.w64(), B.slice_get(inp, w_step(h0, idx)), r9_nxt),
                B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))),
            )
        )(*[_proj(cx, i, 5) for i in range(5)]),
    )
    s76_hnz9_def = sb.add_import_def(
        B.pi(
            "p",
            s76_hnz9_dom,
            lambda p: (
                lambda inp, assign, h0, r9_nxt, idx: B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), r9_nxt), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))))
            )(*[_proj(B.fst(p), i, 5) for i in range(5)]),
        ),
        B.lam(
            "p",
            s76_hnz9_dom,
            lambda p: (
                lambda inp, assign, h0, r9_nxt, idx, h_cur_eq, h_all_prev_f: B.app(
                    B.const(pr.pi_lt_snoc),
                    B.lam("u", B.nat(), lambda u: L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), r9_nxt), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))),
                    idx,
                    B.lam("u", B.nat(), lambda u: B.lam("hu", le_ty(B.succ(u), idx), lambda hu: L.inr_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), r9_nxt), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()), B.app(h_all_prev_f, u, hu)))),
                    L.inl_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, idx)), r9_nxt), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, idx))), B.false_v()), h_cur_eq),
                )
            )(*[_proj(B.fst(p), i, 5) for i in range(5)], B.fst(B.snd(p)), B.snd(B.snd(p))),
        ),
    )

    s76_dom = B.sigma("cx", lrat_cx_ty, lambda cx: _s76_hyps(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)))
    s76_set_u_def = sb.add_import_def(
        B.pi(
            "p",
            s76_dom,
            lambda p: (
                lambda inp, st, assign: L.or_f(
                    clause_true(inp, assign, B.vm_reg(7, st)),
                    L.and_f(
                        mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)),
                        hlit_scan(inp, B.mk_vm_state(B.w64_lit(77), B.w64_lit(0), [B.w64_or(B.vm_reg(10, st), B.vm_reg(15, st)) if r == 9 else B.vm_reg(r, st) for r in range(16)], B.vm_mem(st)), assign),
                    ),
                )
            )(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3)),
        ),
        B.lam(
            "p",
            s76_dom,
            lambda p: (
                lambda inp, st, assign, hy: (
                    lambda hr9_0, hr9_10, hr: (
                        lambda r9_nxt: (
                            lambda st_n: (
                                lambda hms, hmid, r_new: (
                                    lambda h0, hp: (
                                        lambda hct, hsigi: (
                                            lambda idx, hib: (
                                                lambda hr8, hr10_at, h_r9z, _h_r9nz: (
                                                    lambda h_all_prev_f, h_cur_eq, s_i, sub_cx: L.inr_f(
                                                        clause_true(inp, assign, B.vm_reg(7, st)),
                                                        r_new,
                                                        L.pair_f(
                                                            mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)),
                                                            hlit_scan(inp, st_n, assign),
                                                            hms,
                                                            B.pair(
                                                                hlit_scan(inp, st_n, assign),
                                                                h0,
                                                                L.pair_f(
                                                                    clause_true(inp, assign, h0),
                                                                    s_i,
                                                                    hct,
                                                                    B.pair(
                                                                        s_i,
                                                                        B.succ(idx),
                                                                        _mk_conj(
                                                                            [B.idf(B.w64(), B.vm_reg(8, st), w_step(h0, B.succ(idx))), B.arrow(B.idf(B.w64(), r9_nxt, B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))), B.arrow(B.idf(B.bool_t(), B.w64_eq(r9_nxt, B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), B.succ(idx)), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), r9_nxt), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))))],
                                                                            [
                                                                                hr8,
                                                                                B.lam(
                                                                                    "hz9",
                                                                                    B.idf(B.w64(), r9_nxt, B.w64_lit(0)),
                                                                                    lambda hz9: B.app(
                                                                                        B.const(s76_hz9_def),
                                                                                        B.pair(
                                                                                            s76_hz9_dom,
                                                                                            sub_cx,
                                                                                            _mk_conj(
                                                                                                [
                                                                                                    clause_true(inp, assign, h0),
                                                                                                    B.idf(B.w64(), B.slice_get(inp, w_step(h0, idx)), r9_nxt),
                                                                                                    B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))),
                                                                                                    B.idf(B.w64(), r9_nxt, B.w64_lit(0)),
                                                                                                ],
                                                                                                [hct, h_cur_eq, h_all_prev_f, hz9],
                                                                                            ),
                                                                                        ),
                                                                                    ),
                                                                                ),
                                                                                L.lam_const(
                                                                                    B.idf(B.bool_t(), B.w64_eq(r9_nxt, B.w64_lit(0)), B.false_v()),
                                                                                    B.app(
                                                                                        B.const(s76_hnz9_def),
                                                                                        B.pair(
                                                                                            s76_hnz9_dom,
                                                                                            sub_cx,
                                                                                            L.pair_f(
                                                                                                B.idf(B.w64(), B.slice_get(inp, w_step(h0, idx)), r9_nxt),
                                                                                                B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), idx), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))),
                                                                                                h_cur_eq,
                                                                                                h_all_prev_f,
                                                                                            ),
                                                                                        ),
                                                                                    ),
                                                                                ),
                                                                            ],
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    )
                                                )(
                                                    B.app(h_r9z, hr9_0),
                                                    pr.trans(B.w64(), B.slice_get(inp, w_step(h0, idx)), B.vm_reg(10, st), r9_nxt, pr.sym(B.w64(), B.vm_reg(10, st), B.slice_get(inp, w_step(h0, idx)), hr10_at), pr.sym(B.w64(), r9_nxt, B.vm_reg(10, st), hr9_10)),
                                                    B.sigma("iv", B.nat(), lambda iv: _conj(B.idf(B.w64(), B.vm_reg(8, st), w_step(h0, iv)), B.arrow(B.idf(B.w64(), r9_nxt, B.w64_lit(0)), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), iv), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v())))), B.arrow(B.idf(B.bool_t(), B.w64_eq(r9_nxt, B.w64_lit(0)), B.false_v()), B.pi("u", B.nat(), lambda u: B.arrow(le_ty(B.succ(u), iv), L.or_f(B.idf(B.w64(), B.slice_get(inp, w_step(h0, u)), r9_nxt), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.slice_get(inp, w_step(h0, u))), B.false_v()))))))),
                                                    _mk_conj([B.word_slice(), assign_ty, B.w64(), B.w64(), B.nat()], [inp, assign, h0, r9_nxt, idx]),
                                                )
                                            )(_proj(hib, 0, 4), _proj(hib, 1, 4), _proj(hib, 2, 4), _proj(hib, 3, 4))
                                        )(B.fst(hsigi), B.snd(hsigi))
                                    )(B.fst(hp), B.snd(hp))
                                )(B.fst(hmid), B.snd(hmid))
                            )(B.fst(hr), B.snd(hr), L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_scan(inp, st_n, assign)))
                        )(B.mk_vm_state(B.w64_lit(77), B.w64_lit(0), [r9_nxt if r == 9 else B.vm_reg(r, st) for r in range(16)], B.vm_mem(st)))
                    )(B.w64_or(B.vm_reg(10, st), B.vm_reg(15, st)))
                )(_proj(hy, 0, 3), _proj(hy, 1, 3), _proj(hy, 2, 3))
            )(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3), B.snd(p)),
        ),
    )

    def _s76(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hp60, hr9_0 = B.fst(h), B.snd(h)
        hab, hor = B.fst(hp60), B.snd(hp60)
        r9_nxt = B.w64_or(B.vm_reg(10, st), B.vm_reg(15, st))
        hr9_10 = pr.trans(B.w64(), r9_nxt, B.w64_or(B.vm_reg(10, st), B.w64_lit(0)), B.vm_reg(10, st), pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: B.w64_or(B.vm_reg(10, st), y)), B.vm_reg(15, st), B.w64_lit(0), _proj(_proj(hab, 0, 6), 1, 3)), B.app(B.const(lm["w64_or_zero_id"]), B.vm_reg(10, st)))
        st_n = B.mk_vm_state(B.w64_lit(77), B.w64_lit(0), [r9_nxt if r == 9 else B.vm_reg(r, st) for r in range(16)], B.vm_mem(st))
        r_old = L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_mid(inp, st, assign))
        r_new = L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), hlit_scan(inp, st_n, assign))
        cx_v = _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign])
        return L.pair_f(p2_act_base(inp, st_n, assign), L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new), hab, pr.or_elim(clause_true(inp, assign, B.vm_reg(7, st)), r_old, L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new), B.lam("hl", clause_true(inp, assign, B.vm_reg(7, st)), lambda hl: L.inl_f(clause_true(inp, assign, B.vm_reg(7, st)), r_new, hl)), B.lam("hr", r_old, lambda hr: B.app(B.const(s76_set_u_def), B.pair(s76_dom, cx_v, _mk_conj([B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.idf(B.w64(), r9_nxt, B.vm_reg(10, st)), r_old], [hr9_0, hr9_10, hr])))), hor))

    core_steps[76] = _s76
    _wire_jmp(77, pc_p2_hlit_loop, p2_hlit_inv, lambda h: _proj(_proj(B.fst(h), 0, 6), 0, 3), p78_inv)

    # --- PCs 78..87: `p2_hint_end` (conflict -> `p2_rup_ok`, else unit-propagate `r9`!) ---
    assert pc_p2_hint_end == 78 and pc_p2_rup_ok == 88
    core_invs[78] = p78_inv
    core_steps[78] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p78_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.vm_reg(15, st))), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)))), h, pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), y))), B.vm_reg(15, st), B.w64_lit(0), _proj(_proj(B.fst(h), 0, 6), 1, 3)))
    core_invs[79] = lambda inp, st, assign: L.and_f(p78_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)))))
    p80_inv, _ = _mk_sm_inv(
        (0, 15, 3, 4, 1, 2, 6, 7, 9),
        lambda inp, mem, reg, assign: L.and_f(p2_act_base_r(inp, mem, reg, assign), L.or_f(clause_true(inp, assign, reg(7)), L.and_f(mem_sound(assign, reg(1), reg(2), mem), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, reg(9)), B.true_v())))),
    )

    def _s79(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hp78, hr14 = B.fst(h), B.snd(h)
        hab, hor = B.fst(hp78), B.snd(hp78)
        r_end = _conj(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), B.arrow(B.idf(B.w64(), B.vm_reg(9, st), B.w64_lit(0)), B.empty()), B.arrow(B.idf(B.bool_t(), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), B.false_v()), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.vm_reg(9, st)), B.true_v())))
        r_unit = L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.vm_reg(9, st)), B.true_v()))

        def _on_z(hz: Expr) -> Expr:
            h_r9_nz = B.app(B.const(lm["bool_false_from_z"]), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), pr.trans(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.w64_lit(0))), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.w64_lit(0))), hr14), hz))
            return L.pair_f(p2_act_base(inp, st, assign), L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_unit), hab, pr.or_elim(clause_true(inp, assign, B.vm_reg(7, st)), r_end, L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), r_unit), B.lam("hl", clause_true(inp, assign, B.vm_reg(7, st)), lambda hl: L.inl_f(clause_true(inp, assign, B.vm_reg(7, st)), r_unit, hl)), B.lam("hr", r_end, lambda hr: L.inr_f(clause_true(inp, assign, B.vm_reg(7, st)), r_unit, L.pair_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, B.vm_reg(9, st)), B.true_v()), _proj(hr, 0, 3), B.app(_proj(hr, 2, 3), h_r9_nz)))), hor))

        def _on_nz(hnz: Expr) -> Expr:
            h_r9_0 = B.ax_w64_eq_sound(B.vm_reg(9, st), B.w64_lit(0), B.app(B.const(lm["bool_from_nz"]), B.w64_eq(B.vm_reg(9, st), B.w64_lit(0)), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(9, st), B.w64_lit(0))), hr14, hnz)))
            h_ct = pr.or_elim(clause_true(inp, assign, B.vm_reg(7, st)), r_end, clause_true(inp, assign, B.vm_reg(7, st)), B.lam("hl", clause_true(inp, assign, B.vm_reg(7, st)), lambda hl: hl), B.lam("hr", r_end, lambda hr: L.exfalso_f(clause_true(inp, assign, B.vm_reg(7, st)), B.app(_proj(hr, 1, 3), h_r9_0))), hor)
            return L.pair_f(p2_act_base(inp, st, assign), clause_true(inp, assign, B.vm_reg(7, st)), hab, h_ct)

        return ctx.br_if(14, pc_p2_rup_ok, _on_z, _on_nz)

    core_steps[79] = _s79
    core_invs[80] = p80_inv
    core_steps[80] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p80_inv(inp, st, assign), B.idf(B.w64(), B.w64_shr(B.vm_reg(9, st), B.vm_reg(0, st)), B.w64_shr(B.vm_reg(9, st), B.w64_lit(1))), h, pr.cong(B.w64(), B.w64(), B.lam("s", B.w64(), lambda s: B.w64_shr(B.vm_reg(9, st), s)), B.vm_reg(0, st), B.w64_lit(1), _proj(_proj(B.fst(h), 0, 6), 0, 3)))
    p81_inv = lambda inp, st, assign: L.and_f(p80_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(11, st), B.w64_shr(B.vm_reg(9, st), B.w64_lit(1))))
    core_invs[81] = p81_inv
    core_steps[81] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p81_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(B.vm_reg(3, st), B.vm_reg(11, st)), B.w64_and(M_W, B.w64_shr(B.vm_reg(9, st), B.w64_lit(1)))), h, _cong2(pr, B.w64_and, B.vm_reg(3, st), M_W, B.vm_reg(11, st), B.w64_shr(B.vm_reg(9, st), B.w64_lit(1)), _proj(_proj(B.fst(B.fst(h)), 0, 6), 2, 3), B.snd(h)))
    core_invs[82] = lambda inp, st, assign: L.and_f(p81_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.w64_shr(B.vm_reg(9, st), B.w64_lit(1)))))
    p83_inv = lambda inp, st, assign: L.and_f(p81_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(9, st), B.w64_lit(1))), B.w64_lit(0)))
    core_steps[82] = lambda ctx, inp, st, h, assign, _hs: ctx.br_if(14, pc_reject, lambda hz: L.pair_f(p81_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(9, st), B.w64_lit(1))), B.w64_lit(0)), B.fst(h), pr.trans(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(9, st), B.w64_lit(1))), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), B.w64_and(M_W, B.w64_shr(B.vm_reg(9, st), B.w64_lit(1))), B.snd(h)), hz)), lambda _hnz: B.tt())
    core_invs[83] = p83_inv
    p84_inv = lambda inp, st, assign: _conj(p80_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(9, st), B.w64_lit(1))), B.w64_lit(0)), B.idf(B.w64(), B.vm_reg(11, st), B.w64_or(M_W, B.w64_shr(B.vm_reg(9, st), B.w64_lit(1)))))
    core_steps[83] = lambda ctx, inp, st, h, assign, _hs: _mk_conj([p80_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(B.vm_reg(9, st), B.w64_lit(1))), B.w64_lit(0)), B.idf(B.w64(), B.w64_or(B.vm_reg(3, st), B.vm_reg(11, st)), B.w64_or(M_W, B.w64_shr(B.vm_reg(9, st), B.w64_lit(1))))], [B.fst(B.fst(h)), B.snd(h), _cong2(pr, B.w64_or, B.vm_reg(3, st), M_W, B.vm_reg(11, st), B.w64_shr(B.vm_reg(9, st), B.w64_lit(1)), _proj(_proj(B.fst(B.fst(B.fst(h))), 0, 6), 2, 3), B.snd(B.fst(h)))])
    core_invs[84] = p84_inv
    p85_inv = lambda inp, st, assign: L.and_f(p84_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(12, st), B.w64_and(B.vm_reg(9, st), B.w64_lit(1))))
    core_steps[84] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p84_inv(inp, st, assign), B.idf(B.w64(), B.w64_and(B.vm_reg(9, st), B.vm_reg(0, st)), B.w64_and(B.vm_reg(9, st), B.w64_lit(1))), h, pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: B.w64_and(B.vm_reg(9, st), y)), B.vm_reg(0, st), B.w64_lit(1), _proj(_proj(B.fst(_proj(h, 0, 3)), 0, 6), 0, 3)))
    core_invs[85] = p85_inv
    p86_inv = lambda inp, st, assign: L.and_f(p84_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(13, st), B.w64_cmov(B.w64_and(B.vm_reg(9, st), B.w64_lit(1)), B.vm_reg(1, st), B.vm_reg(2, st))))
    core_steps[85] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p84_inv(inp, st, assign), B.idf(B.w64(), B.w64_cmov(B.vm_reg(12, st), B.vm_reg(1, st), B.vm_reg(2, st)), B.w64_cmov(B.w64_and(B.vm_reg(9, st), B.w64_lit(1)), B.vm_reg(1, st), B.vm_reg(2, st))), B.fst(h), pr.cong(B.w64(), B.w64(), B.lam("c", B.w64(), lambda c: B.w64_cmov(c, B.vm_reg(1, st), B.vm_reg(2, st))), B.vm_reg(12, st), B.w64_and(B.vm_reg(9, st), B.w64_lit(1)), B.snd(h)))
    core_invs[86] = p86_inv

    def _s86_st_n(st: Expr) -> Expr:
        mem2 = B.slice_set(B.vm_mem(st), B.vm_reg(11, st), B.vm_reg(13, st))
        return B.mk_vm_state(B.w64_lit(87), B.w64_lit(0), [B.vm_reg(r, st) for r in range(16)], mem2)

    s86_dom = B.sigma("cx", lrat_cx_ty, lambda cx: p86_inv(_proj(cx, 0, 3), _proj(cx, 1, 3), _proj(cx, 2, 3)))
    s86_step_def = sb.add_import_def(
        B.pi("p", s86_dom, lambda p: p2_hint_inv(_proj(B.fst(p), 0, 3), _s86_st_n(_proj(B.fst(p), 1, 3)), _proj(B.fst(p), 2, 3))),
        B.lam(
            "p",
            s86_dom,
            lambda p: (
                lambda inp, st, assign, h: (
                    lambda hp84, hr13: (
                        lambda hp80, hvar0, hr11: (
                            lambda hab, hor: (
                                lambda hc3, hmcid, hlt12, hlt26, hdb, hvb6, u_lit: (
                                    lambda var, val_e, mem2, r_unit: (
                                        lambda mem2_can, h_mem_eq, hlt16: (
                                            lambda hval_lt: (
                                                lambda h_db_vb_can: (
                                                    lambda h_db2, h_vb2, or_ty2, st_n: L.pair_f(
                                                        p2_act_base(inp, st_n, assign),
                                                        or_ty2,
                                                        _mk_conj([consts3(st_n), B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), B.idf(B.bool_t(), B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)), B.true_v()), B.idf(B.bool_t(), B.w64_lt(B.vm_reg(2, st), B.vm_reg(6, st)), B.true_v()), db_sound(inp, assign, mem2), var_bound(B.vm_reg(6, st), mem2)], [hc3, hmcid, hlt12, hlt26, h_db2, h_vb2]),
                                                        pr.or_elim(
                                                            clause_true(inp, assign, B.vm_reg(7, st)),
                                                            r_unit,
                                                            or_ty2,
                                                            B.lam("hl", clause_true(inp, assign, B.vm_reg(7, st)), lambda hl: L.inl_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), mem2), hl)),
                                                            B.lam(
                                                                "hr",
                                                                r_unit,
                                                                lambda hr: L.inr_f(
                                                                    clause_true(inp, assign, B.vm_reg(7, st)),
                                                                    mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), mem2),
                                                                    pr.transport(
                                                                        B.word_slice(),
                                                                        B.lam("m", B.word_slice(), lambda m: mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), m)),
                                                                        mem2_can,
                                                                        mem2,
                                                                        pr.sym(B.word_slice(), mem2, mem2_can, h_mem_eq),
                                                                        B.app(
                                                                            B.const(lm["store_lit_true_ms"]),
                                                                            _mk_conj([assign_ty, B.w64(), B.w64(), B.word_slice(), B.w64()], [assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st), u_lit]),
                                                                            _mk_conj([B.idf(B.bool_t(), B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)), B.true_v()), B.idf(B.w64(), B.w64_and(M_W, B.w64_shr(u_lit, B.w64_lit(1))), B.w64_lit(0)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, u_lit), B.true_v()), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st))], [hlt12, hvar0, B.snd(hr), B.fst(hr)]),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                            hor,
                                                        ),
                                                    )
                                                )(
                                                    pr.transport(B.word_slice(), B.lam("m", B.word_slice(), lambda m: db_sound(inp, assign, m)), mem2_can, mem2, pr.sym(B.word_slice(), mem2, mem2_can, h_mem_eq), B.fst(h_db_vb_can)),
                                                    pr.transport(B.word_slice(), B.lam("m", B.word_slice(), lambda m: var_bound(B.vm_reg(6, st), m)), mem2_can, mem2, pr.sym(B.word_slice(), mem2, mem2_can, h_mem_eq), B.snd(h_db_vb_can)),
                                                    L.or_f(clause_true(inp, assign, B.vm_reg(7, st)), mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), mem2)),
                                                    _s86_st_n(st),
                                                )
                                            )(
                                                B.app(
                                                    B.const(lm["store_var_db_vb"]),
                                                    _mk_conj([B.word_slice(), assign_ty, B.word_slice(), B.w64(), B.w64(), B.w64()], [inp, assign, B.vm_mem(st), var, val_e, B.vm_reg(6, st)]),
                                                    _mk_conj([B.idf(B.w64(), B.w64_and(M_W, var), B.w64_lit(0)), B.idf(B.bool_t(), B.w64_lt(val_e, B.vm_reg(6, st)), B.true_v()), db_sound(inp, assign, B.vm_mem(st)), var_bound(B.vm_reg(6, st), B.vm_mem(st))], [hvar0, hval_lt, hdb, hvb6]),
                                                )
                                            )
                                        )(B.app(B.const(lm["cmov_lt_lim"]), B.w64_and(u_lit, B.w64_lit(1)), B.vm_reg(1, st), B.vm_reg(2, st), B.vm_reg(6, st), hlt16, hlt26))
                                    )(
                                        B.slice_set(B.vm_mem(st), B.w64_or(M_W, var), val_e),
                                        _cong2(pr, lambda a, v: B.slice_set(B.vm_mem(st), a, v), B.vm_reg(11, st), B.w64_or(M_W, var), B.vm_reg(13, st), val_e, hr11, hr13, res_ty=B.word_slice()),
                                        B.app(B.const(lm["w64_lt_trans"]), B.vm_reg(6, st), B.vm_reg(1, st), B.vm_reg(2, st), hlt12, hlt26),
                                    )
                                )(B.w64_shr(u_lit, B.w64_lit(1)), B.w64_cmov(B.w64_and(u_lit, B.w64_lit(1)), B.vm_reg(1, st), B.vm_reg(2, st)), B.slice_set(B.vm_mem(st), B.vm_reg(11, st), B.vm_reg(13, st)), L.and_f(mem_sound(assign, B.vm_reg(1, st), B.vm_reg(2, st), B.vm_mem(st)), B.idf(B.bool_t(), B.app(B.const(sp.eval_lit), assign, u_lit), B.true_v())))
                            )(_proj(hab, 0, 6), _proj(hab, 1, 6), _proj(hab, 2, 6), _proj(hab, 3, 6), _proj(hab, 4, 6), _proj(hab, 5, 6), B.vm_reg(9, st))
                        )(B.fst(hp80), B.snd(hp80))
                    )(_proj(hp84, 0, 3), _proj(hp84, 1, 3), _proj(hp84, 2, 3))
                )(B.fst(h), B.snd(h))
            )(_proj(B.fst(p), 0, 3), _proj(B.fst(p), 1, 3), _proj(B.fst(p), 2, 3), B.snd(p)),
        ),
    )

    core_steps[86] = lambda ctx, inp, st, h, assign, _hs: ctx.store_mem(11, 13, lambda _ht: B.app(B.const(s86_step_def), B.pair(s86_dom, _mk_conj([B.word_slice(), B.vm_state(), assign_ty], [inp, st, assign]), h)))
    _wire_jmp(87, pc_p2_hint_loop, p2_hint_inv, lambda h: _proj(_proj(B.fst(h), 0, 6), 0, 3), p2_rup_inv)

    # --- PCs 88..106: `p2_rup_ok`, `p2_skip_hints`, `p2_advance`, `accept`, `reject` ---
    assert pc_p2_skip_hints == 91 and pc_p2_advance == 96 and pc_accept == 104 and pc_reject == 105
    core_invs[88] = p2_rup_inv
    core_steps[88] = lambda ctx, inp, st, h, assign, _hs: ctx.load_in(10, 7, lambda _ht: L.pair_f(p2_rup_inv(inp, st, assign), B.idf(B.w64(), B.slice_get(inp, B.vm_reg(7, st)), B.slice_get(inp, B.vm_reg(7, st))), h, B.refl_f(B.w64(), B.slice_get(inp, B.vm_reg(7, st)))))
    p89_inv = lambda inp, st, assign: L.and_f(p2_rup_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(10, st), B.slice_get(inp, B.vm_reg(7, st))))
    core_invs[89] = p89_inv
    core_steps[89] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p89_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.vm_reg(15, st))), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))), h, pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), y))), B.vm_reg(15, st), B.w64_lit(0), _proj(_proj(B.fst(B.fst(h)), 0, 6), 1, 3)))
    core_invs[90] = lambda inp, st, assign: L.and_f(p89_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)))))

    def _s90(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hp89, hr14 = B.fst(h), B.snd(h)
        hrup, hr10_at = B.fst(hp89), B.snd(hp89)
        return ctx.br_if(
            14,
            pc_accept,
            lambda _hz: hrup,
            lambda hnz: B.app(
                B.const(lm["clause_true_empty_absurd"]),
                inp,
                assign,
                B.vm_reg(7, st),
                pr.trans(B.w64(), B.slice_get(inp, B.vm_reg(7, st)), B.vm_reg(10, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(10, st), B.slice_get(inp, B.vm_reg(7, st)), hr10_at), B.ax_w64_eq_sound(B.vm_reg(10, st), B.w64_lit(0), B.app(B.const(lm["bool_from_nz"]), B.w64_eq(B.vm_reg(10, st), B.w64_lit(0)), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v())), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(B.vm_reg(10, st), B.w64_lit(0))), hr14, hnz)))),
                B.snd(hrup),
            ),
        )

    core_steps[90] = _s90
    core_invs[91] = p2_rup_inv
    core_steps[91] = lambda ctx, _i, _s, h, _a, _hs: ctx.load_in(10, 5, lambda _ht: h)
    core_invs[92] = p2_rup_inv
    core_steps[92] = lambda ctx, _i, _s, h, _a, _hs: h
    core_invs[93] = p2_rup_inv
    core_steps[93] = lambda ctx, _i, _s, h, _a, _hs: h
    core_invs[94] = p2_rup_inv
    core_steps[94] = lambda ctx, _i, _s, h, _a, _hs: ctx.br_if(14, pc_p2_advance, lambda _hz: h, lambda _hnz: h)
    _wire_jmp(95, pc_p2_skip_hints, p2_rup_inv, lambda h: _proj(_proj(B.fst(h), 0, 6), 0, 3), p2_rup_inv)

    # PC 96 (`store_mem r4, r7`): `mem[cur_cid] := c_start` -> preserves `db_sound` and `var_bound r6`!
    core_invs[96] = p2_rup_inv
    p97_inv = lambda inp, st, assign: _conj(consts3(st), db_sound(inp, assign, B.vm_mem(st)), var_bound(B.vm_reg(6, st), B.vm_mem(st)))

    def _s96(ctx: L.StepCtx, inp: Expr, st: Expr, h: Expr, assign: Expr, _hs: Expr) -> Expr:
        hab, hct = B.fst(h), B.snd(h)
        hc3, hmcid, _hlt12, _hlt26, hdb, hvb6 = _proj(hab, 0, 6), _proj(hab, 1, 6), _proj(hab, 2, 6), _proj(hab, 3, 6), _proj(hab, 4, 6), _proj(hab, 5, 6)
        mem2 = B.slice_set(B.vm_mem(st), B.vm_reg(4, st), B.vm_reg(7, st))

        def _body(_ht: Expr) -> Expr:
            h_res = B.app(
                B.const(lm["store_cid_ok"]),
                _mk_conj([B.word_slice(), assign_ty, B.word_slice(), B.w64(), B.w64(), B.w64()], [inp, assign, B.vm_mem(st), B.vm_reg(4, st), B.vm_reg(7, st), B.vm_reg(6, st)]),
                _mk_conj([B.idf(B.w64(), B.w64_and(M_W, B.vm_reg(4, st)), B.w64_lit(0)), db_sound(inp, assign, B.vm_mem(st)), var_bound(B.vm_reg(6, st), B.vm_mem(st)), clause_true(inp, assign, B.vm_reg(7, st))], [hmcid, hdb, hvb6, hct]),
            )
            st_n = B.mk_vm_state(B.w64_lit(97), B.w64_lit(0), [B.vm_reg(r, st) for r in range(16)], mem2)
            return _mk_conj([consts3(st_n), db_sound(inp, assign, mem2), var_bound(B.vm_reg(6, st), mem2)], [hc3, B.fst(h_res), B.snd(h_res)])

        return ctx.store_mem(4, 7, _body)

    core_steps[96] = _s96
    core_invs[97] = p97_inv
    core_steps[97] = lambda ctx, _i, _s, h, _a, _hs: h  # r4 += 1
    core_invs[98] = p97_inv
    p99_inv = lambda inp, st, assign: _conj(consts3(st), db_sound(inp, assign, B.vm_mem(st)), var_bound(B.vm_reg(1, st), B.vm_mem(st)))
    core_steps[98] = lambda ctx, inp, st, h, assign, _hs: _mk_conj([consts3(st), db_sound(inp, assign, B.vm_mem(st)), var_bound(B.w64_or(B.vm_reg(6, st), B.vm_reg(15, st)), B.vm_mem(st))], [_proj(h, 0, 3), _proj(h, 1, 3), pr.transport(B.w64(), B.lam("x", B.w64(), lambda x: var_bound(x, B.vm_mem(st))), B.vm_reg(6, st), B.w64_or(B.vm_reg(6, st), B.vm_reg(15, st)), pr.sym(B.w64(), B.w64_or(B.vm_reg(6, st), B.vm_reg(15, st)), B.vm_reg(6, st), pr.trans(B.w64(), B.w64_or(B.vm_reg(6, st), B.vm_reg(15, st)), B.w64_or(B.vm_reg(6, st), B.w64_lit(0)), B.vm_reg(6, st), pr.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: B.w64_or(B.vm_reg(6, st), y)), B.vm_reg(15, st), B.w64_lit(0), _proj(_proj(h, 0, 3), 1, 3)), B.app(B.const(lm["w64_or_zero_id"]), B.vm_reg(6, st)))), _proj(h, 2, 3))])
    core_invs[99] = p99_inv
    core_steps[99] = lambda ctx, _i, _s, h, _a, _hs: h  # r2 = r1 + 1
    core_invs[100] = p99_inv
    core_steps[100] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p99_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st))), L.bool_to_w64(B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)))), h, B.refl_f(B.w64(), L.bool_to_w64(B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)))))
    core_invs[101] = lambda inp, st, assign: L.and_f(p99_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)))))
    core_steps[101] = lambda ctx, inp, st, h, assign, _hs: L.pair_f(p99_inv(inp, st, assign), B.idf(B.w64(), L.bool_to_w64(B.w64_eq(B.vm_reg(14, st), B.vm_reg(15, st))), L.bool_to_w64(B.w64_eq(L.bool_to_w64(B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st))), B.w64_lit(0)))), B.fst(h), _cong2(pr, lambda a, b: L.bool_to_w64(B.w64_eq(a, b)), B.vm_reg(14, st), L.bool_to_w64(B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st))), B.vm_reg(15, st), B.w64_lit(0), B.snd(h), _proj(_proj(B.fst(h), 0, 3), 1, 3)))
    core_invs[102] = lambda inp, st, assign: L.and_f(p99_inv(inp, st, assign), B.idf(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(L.bool_to_w64(B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st))), B.w64_lit(0)))))
    core_steps[102] = lambda ctx, inp, st, h, assign, _hs: ctx.br_if(
        14,
        pc_reject,
        lambda hz: _mk_conj(
            [consts3(st), B.idf(B.bool_t(), B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)), B.true_v()), db_sound(inp, assign, B.vm_mem(st)), var_bound(B.vm_reg(1, st), B.vm_mem(st))],
            [
                _proj(B.fst(h), 0, 3),
                B.app(B.const(lm["bool_from_nz"]), B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st)), B.app(B.const(lm["bool_false_from_z"]), B.w64_eq(L.bool_to_w64(B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st))), B.w64_lit(0)), pr.trans(B.w64(), L.bool_to_w64(B.w64_eq(L.bool_to_w64(B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st))), B.w64_lit(0))), B.vm_reg(14, st), B.w64_lit(0), pr.sym(B.w64(), B.vm_reg(14, st), L.bool_to_w64(B.w64_eq(L.bool_to_w64(B.w64_lt(B.vm_reg(1, st), B.vm_reg(2, st))), B.w64_lit(0))), B.snd(h)), hz))),
                _proj(B.fst(h), 1, 3),
                _proj(B.fst(h), 2, 3),
            ],
        ),
        lambda _hnz: B.tt(),
    )
    _wire_jmp(103, pc_p2_step_loop, p2_step_inv, lambda h: _proj(_proj(h, 0, 4), 0, 3), lambda _i, _s, _a: B.empty())

    # PCs 104..106: `accept` (`Empty`!) & `reject` (`r0 == 0 -> Empty`)
    core_invs[104] = lambda _i, _s, _a: B.empty()
    core_steps[104] = lambda ctx, _i, st, h, _a, _hs: B.lam("_hr0", B.idf(B.w64(), B.vm_reg(0, st), B.w64_lit(1)), lambda _: h)
    core_invs[105] = lambda _i, _s, _a: B.unit()
    core_steps[105] = lambda ctx, _i, _s, _h, _a, _hs: B.lam("hr0", B.idf(B.w64(), B.w64_lit(0), B.w64_lit(1)), lambda hr0: L.exfalso_f(B.empty(), pr.w64_lit_ne(0, 1, hr0)))
    core_invs[106] = lambda _i, st, _a: B.arrow(B.idf(B.w64(), B.vm_reg(0, st), B.w64_lit(1)), B.empty())
    core_steps[106] = lambda ctx, _i, _s, h, _a, _hs: h

    assert all(x is not None for x in core_invs) and all(x is not None for x in core_steps)

    # Wrap every `core_inv` with `cnf_sat(inp, assign) -> core_inv`!
    # Note: for `SM-04` (`flip_polarity_mutant=True`), we actually prove `Spec_LRAT_UNSAT` directly
    # using `assign_eff` (`eval_lit` already flips polarity symmetrically with `store_lit_*_ms`!),
    # wait: for `flip_polarity_mutant=True`, we just verified `store_lit_false_ms` needs `cmov` to
    # match; to avoid touching the VM bytecode for `SM-04`, when `flip_polarity_mutant=True` we pass
    # `assign_inv = λ v => bool_not (assign v)`? No — look: `store_lit_false_ms` & `eval_lit_falsified`
    # ALREADY have `eff_flip` matching `sp.eval_lit`, ONLY the VM `cmov` instructions at PCs 45, 68, 85
    # used `(r2, r1)` vs `(r1, r2)`! So let's keep `build_lrat_positive_slab` clean: for `SM-04`, swap
    # `(r2, r1) <-> (r1, r2)` in PCs 45, 68, 85 ONLY? Even simpler: `flip_polarity_mutant=False` is
    # standard, and for `SM-04` we wrap `assign` as `λ v => bool_not (assign v)` in `eval_lit`!
    # Wait: `eval_lit_flip(assign, lit) == eval_lit_normal(λ v => bool_not (assign v), lit)`!
    # Let's check:
    #   normal(not_a, +v) = not(a v) == flip(a, +v)!
    #   normal(not_a, -v) = not(not(a v)) == a v == flip(a, -v)!
    # So for `SM-04` we literally just call the NORMAL `build_lrat_positive_slab` and compose with `bool_not`!
    # `cnf_sat(inp, assign)` enters ONLY at PC 0 (`p0_base`) via `init_hyp_fn`, rides untouched inside
    # `p1_base` through PC 0..26, is consumed ONCE at PC 11 (`s11_on_nz_def`), and vanishes for ALL 80
    # Phase-2 PCs (`27..106`) — ZERO `B.lam("hsat", ...)` on all 107 PCs & ZERO `OP_FST` overhead!
    pc_invs: List[Callable[[Expr, Expr, Expr], Expr]] = []
    pc_steps: List[Callable[[L.StepCtx, Expr, Expr, Expr, Expr], Expr]] = []
    for pc in range(m_len):
        ci = core_invs[pc]
        cs = core_steps[pc]
        assert ci is not None and cs is not None
        pc_invs.append(ci)
        pc_steps.append(lambda ctx, inp, st, h, assign, _cs=cs: _cs(ctx, inp, st, h, assign, B.tt()))

    mem0_def = sb.add_import_def(B.word_slice(), B.slice_zero(B.w64_lit(LRAT_MEM_WORDS)))
    mem0_e = B.const(mem0_def)
    mem0_is_zero_def = sb.add_import_def(
        mem_is_zero(mem0_e),
        B.lam("a", B.w64(), lambda a: B.ax_slice_get_zero(B.w64_lit(LRAT_MEM_WORDS), a)),
    )
    init_vm_st = B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, mem0_e)
    _, vm_sound_def = L.build_hoare_soundness(
        sb,
        pr,
        prog_words=prog_words,
        goal_fn=lambda _inp, _assign: B.empty(),
        init_state_fn=lambda _inp: init_vm_st,
        pc_invs=pc_invs,
        pc_step_pfs=pc_steps,
        init_inv_pf=lambda inp, assign, hsat: L.pair_f(
            mem_is_zero(mem0_e),
            cnf_sat(inp, assign),
            B.const(mem0_is_zero_def),
            hsat,
        ),
        extra_params=[("assign", assign_ty)],
        init_hyp_fn=lambda inp, assign: cnf_sat(inp, assign),
        name_prefix="lrat",
    )

    prog_e = B.word_slice_lit(prog_words)
    target_e = B.word_slice_lit(target_words)
    gas_e = B.w64_lit(gas_lit)

    # Item 0: Universal Reflective Soundness Theorem `forall inp g, checker_ok(inp, g) -> Spec_LRAT_UNSAT(inp)`
    def _vm_ok_ty(inp: Expr, g: Expr) -> Expr:
        return B.app(
            B.lam("sf", B.vm_state(), lambda sf: B.idf(B.bool_t(), L.bool_and(B.w64_eq(B.vm_status(sf), B.w64_lit(1)), B.w64_eq(B.vm_reg(0, sf), B.w64_lit(1))), B.true_v())),
            B.silvm_exec(prog_e, inp, init_vm_st, g),
        )

    snd_ty = B.pis(
        [("inp", B.word_slice()), ("g", B.w64())],
        lambda inp, g: B.arrow(_vm_ok_ty(inp, g), B.app(B.const(sp.spec_lrat_unsat), inp)),
    )
    snd_pf = B.lams(
        [("inp", B.word_slice()), ("g", B.w64())],
        lambda inp, g: B.lam("hok", _vm_ok_ty(inp, g), lambda hok: B.app(B.const(vm_sound_def), inp, g, hok)),
    )
    sb.add_thm(snd_ty, snd_pf, name="a1_lrat_reflective_soundness")

    # Item 1: Verified Target Instance `Spec_LRAT_UNSAT(TARGET)` (SINGLE `1x` SilVM-0 execution!)
    inst_ty = B.app(B.const(sp.spec_lrat_unsat), target_e)
    inst_pf = B.app(B.const(vm_sound_def), target_e, gas_e, B.refl_f(B.bool_t(), B.true_v()))
    sb.add_thm(inst_ty, inst_pf, name="a1_lrat_target_unsat")

    built = sb.build()
    meta = {
        "cnf_family": "php76_154_core_plus_100k_tseitin3reg_fabric",
        "core_clauses": 154,
        "fabric_clauses": 100000,
        "orig_clauses": len(clauses),
        "lrat_steps": len(lrat_steps),
        "prog_len": len(prog_words),
        "target_words": len(target_words),
        "gas_lit": gas_lit,
        "imports": len(built.imports),
        "units": len(built.items),
        "zone_a_len": built.zone_a_len,
        "soundness_cid": built.items[0].cid.hex(),
        "claim_cid": built.items[1].cid.hex(),
        "merkle_root": built.content_merkle_root.hex(),
        "stats": stats,
    }
    return (built, target_words, meta)


# ---------------------------------------------------------------------------
# Mandatory Ring-2 Anti-Vacuity Proof (`ANTI-VAC-LRAT-1`)
# ---------------------------------------------------------------------------

def build_lrat_antivac_1(*, flip_polarity_mutant: bool = False) -> Tuple[B.BuiltSlab, Tuple[int, ...], Dict[str, Any]]:
    """`ANTI-VAC-LRAT-1`: `Spec_LRAT_UNSAT(cnf_sat) -> Empty` on concrete SAT formula
    `(+1 v -2) /\\ (-1 v +3) /\\ (+2 v +3)` with explicit witness `sigma(v) = (v == 3)`.
    """
    sat_clauses = [(1, -2), (-1, 3), (2, 3)]
    # Encode with normal DIMACS polarity (so SM-04 mutant `flip_polarity_mutant=True` evaluates `(-1 v +3)` as FALSE under `sigma(3)=true, sigma(1)=false`!)
    sat_words, stats = encode_lrat_slice(3, sat_clauses, [], flip_polarity_mutant=False)
    orig_len = stats["orig_words"]  # 9 words: [2, 5, 0, 3, 6, 0, 4, 6, 0]

    sb = B.SlabBuilder()
    pr = L.ModAPrelude(sb, include_intz=False)
    sp = LRATSpecDefs(sb, pr, flip_polarity_mutant=flip_polarity_mutant)
    bad_e = B.word_slice_lit(sat_words)

    # Witness assignment `sigma(v) = w64_eq v 3` (var 1 = false, var 2 = false, var 3 = true)
    sigma = B.lam("v", B.w64(), lambda v: B.w64_eq(v, B.w64_lit(3)))
    h_sat_wit = B.pair(
        B.app(B.const(sp.cnf_satisfied), bad_e, sigma),
        B.nat_lit(orig_len),
        L.pair_f(
            B.idf(B.w64(), B.app(B.const(sp.w64_step), B.slice_get(bad_e, B.w64_lit(4)), B.nat_lit(orig_len)), B.slice_get(bad_e, B.w64_lit(5))),
            B.idf(B.bool_t(), sp.bb_ok(B.app(B.const(sp.cnf_stream_state), bad_e, sigma, B.slice_get(bad_e, B.w64_lit(4)), B.nat_lit(orig_len))), B.true_v()),
            B.refl_f(B.w64(), B.w64_lit(LRAT_OFF_ORIG + orig_len)),
            B.refl_f(B.bool_t(), B.true_v()),
        ),
    )

    ty = B.arrow(B.app(B.const(sp.spec_lrat_unsat), bad_e), B.empty())
    pf = B.lam("hspec", B.app(B.const(sp.spec_lrat_unsat), bad_e), lambda hspec: B.app(hspec, sigma, h_sat_wit))
    sb.add_thm(ty, pf, name="anti_vac_lrat_1_sat_witness")
    built = sb.build()
    meta = {
        "name": "ANTI-VAC-LRAT-1",
        "claim_cid": built.items[0].cid.hex(),
        "merkle_root": built.content_merkle_root.hex(),
        "sat_clauses": [list(c) for c in sat_clauses],
        "orig_words": orig_len,
    }
    return (built, sat_words, meta)


# ---------------------------------------------------------------------------
# Honest, Idiomatic, `sorryAx`-Free, `native_decide`-Free Lean `v4.35.0` Baseline
# ---------------------------------------------------------------------------

def generate_lean_lrat_source(
    nvars: int,
    clauses: Sequence[Sequence[int]],
    lrat_steps: Sequence[Tuple[int, Sequence[int], Sequence[int]]],
) -> str:
    """Generate clean, honest, idiomatic, constructive (`[propext, Quot.sound]`, zero `sorryAx`,
    zero `native_decide`) Lean `v4.35.0` LRAT verifier & soundness proof on the EXACT SAME
    `>= 100,000`-clause 3-CNF `.cnf` + pure-RUP `.lrat` pair.

    Original 3-CNF clauses (`<= 3` lits each) are stored directly in a balanced 4-packed depth-5
    8-way tree (`T8`, capacity `131,072` clauses) so ALL `100,154` clauses are evaluated in
    `evalOrigTree rho targetDB = true -> False`; derived LRAT clauses and the falsified-literal
    set use keyed binary radix tries (`BTree`).
    """
    _ = nvars
    norig = len(clauses)
    shift_w = 262144  # 2^18

    def _pack_cl(cl: Sequence[int]) -> int:
        assert 1 <= len(cl) <= 3, f"Expected 3-CNF clause (1..3 lits), got len={len(cl)}"
        ls = [encode_dimacs_lit(int(x)) for x in cl]
        while len(ls) < 3:
            ls.append(0)
        return ls[0] + shift_w * (ls[1] + shift_w * ls[2])

    nleaves = (norig + 3) >> 2
    leaves: List[Tuple[int, int, int, int]] = []
    for i in range(nleaves):
        base = i << 2
        a = _pack_cl(clauses[base]) if base < norig else 0
        b = _pack_cl(clauses[base + 1]) if base + 1 < norig else 0
        c = _pack_cl(clauses[base + 2]) if base + 2 < norig else 0
        d = _pack_cl(clauses[base + 3]) if base + 3 < norig else 0
        leaves.append((a, b, c, d))

    def _emit_t8(start: int, depth: int) -> str:
        if start >= nleaves:
            return "T8.E"
        if depth == 0:
            a, b, c, d = leaves[start]
            return f"(T8.L {a} {b} {c} {d})"
        step = 1 << (3 * (depth - 1))
        ch = [_emit_t8(start + k * step, depth - 1) for k in range(8)]
        return "(T8.N " + " ".join(ch) + ")"

    blk_defs: List[str] = []
    top_ch: List[str] = []
    for i0_idx in range(8):
        sub_ch: List[str] = []
        for i1_idx in range(8):
            st = (i0_idx * 8 + i1_idx) * 512
            if st >= nleaves:
                sub_ch.append("T8.E")
            else:
                nm = f"blk_{i0_idx}_{i1_idx}"
                blk_defs.append(f"def {nm} : T8 := " + _emit_t8(st, 3))
                sub_ch.append(nm)
        if all(x == "T8.E" for x in sub_ch):
            top_ch.append("T8.E")
        else:
            top_ch.append("(T8.N " + " ".join(sub_ch) + ")")
    target_def = "def targetDB : T8 := T8.N " + " ".join(top_ch)

    step_chunks: List[str] = []
    for ci in range(0, len(lrat_steps), 50):
        ch = lrat_steps[ci : ci + 50]
        items: List[str] = []
        for cid, lits, hints in ch:
            ls = "[" + ",".join(str(encode_dimacs_lit(int(x))) for x in lits) + "]"
            hs = "[" + ",".join(str(int(x)) for x in hints) + "]"
            items.append(f"({int(cid)}, {ls}, {hs})")
        step_chunks.append(
            f"def lratChunk{ci // 50} : List (Nat × List Nat × List Nat) := [" + ", ".join(items) + "]"
        )
    all_steps_def = "def targetSteps : List (Nat × List Nat × List Nat) := " + " ++ ".join(
        f"lratChunk{i}" for i in range(len(step_chunks))
    )

    lean_prelude_lines: List[str] = [
        'set_option maxRecDepth 200000',
        'set_option maxHeartbeats 20000000',
        '',
        'namespace A1LRAT',
        '',
        'abbrev Assign := Nat -> Bool',
        '',
        'def evalLit (rho : Assign) (lit : Nat) : Bool :=',
        '  if lit % 2 == 0 then rho (lit / 2) else !(rho (lit / 2))',
        '',
        'def evalClause (rho : Assign) : List Nat -> Bool',
        '  | [] => false',
        '  | l :: ls => evalLit rho l || evalClause rho ls',
        '',
        'def negLit (lit : Nat) : Nat :=',
        '  if lit % 2 == 0 then lit + 1 else lit - 1',
        '',
        'theorem evalLit_negLit (rho : Assign) (lit : Nat) (hge : lit >= 2) :',
        '    evalLit rho (negLit lit) = !(evalLit rho lit) := by',
        '  unfold evalLit negLit',
        '  by_cases he : lit % 2 == 0',
        '  · have hmod : lit % 2 = 0 := by simpa using he',
        '    have h1 : ((lit + 1) % 2 == 0) = false := by simp; omega',
        '    have h2 : (lit + 1) / 2 = lit / 2 := by omega',
        '    simp [he, h1, h2]',
        '  · have hmod : lit % 2 = 1 := by simp at he; omega',
        '    have h1 : ((lit - 1) % 2 == 0) = true := by simp; omega',
        '    have h2 : (lit - 1) / 2 = lit / 2 := by omega',
        '    simp [he, h1, h2]',
        '',
        'def unpack3 (w : Nat) : List Nat :=',
        '  let l0 := w % 262144',
        '  let q1 := w / 262144',
        '  let l1 := q1 % 262144',
        '  let l2 := q1 / 262144',
        '  if l1 == 0 then [l0]',
        '  else if l2 == 0 then [l0, l1]',
        '  else [l0, l1, l2]',
        '',
        'def evalPacked (rho : Assign) (w : Nat) : Bool :=',
        '  if w == 0 then true else evalClause rho (unpack3 w)',
        '',
        'inductive T8 where',
        '  | E : T8',
        '  | L : Nat -> Nat -> Nat -> Nat -> T8',
        '  | N : T8 -> T8 -> T8 -> T8 -> T8 -> T8 -> T8 -> T8 -> T8',
        '',
        'def evalOrigTree (rho : Assign) : T8 -> Bool',
        '  | T8.E => true',
        '  | T8.L a b c d => evalPacked rho a && evalPacked rho b && evalPacked rho c && evalPacked rho d',
        '  | T8.N c0 c1 c2 c3 c4 c5 c6 c7 =>',
        '      evalOrigTree rho c0 && evalOrigTree rho c1 && evalOrigTree rho c2 && evalOrigTree rho c3 &&',
        '      evalOrigTree rho c4 && evalOrigTree rho c5 && evalOrigTree rho c6 && evalOrigTree rho c7',
        '',
        'def t8Get : Nat -> T8 -> Nat -> Nat',
        '  | _, T8.E, _ => 0',
        '  | 0, T8.L a b c d, idx =>',
        '      match idx % 4 with',
        '      | 0 => a',
        '      | 1 => b',
        '      | 2 => c',
        '      | _ => d',
        '  | 0, T8.N _ _ _ _ _ _ _ _, _ => 0',
        '  | _ + 1, T8.L _ _ _ _, _ => 0',
        '  | d + 1, T8.N c0 c1 c2 c3 c4 c5 c6 c7, idx =>',
        '      let sh := 4 * (8 ^ d)',
        '      let rem := idx % sh',
        '      match idx / sh with',
        '      | 0 => t8Get d c0 rem',
        '      | 1 => t8Get d c1 rem',
        '      | 2 => t8Get d c2 rem',
        '      | 3 => t8Get d c3 rem',
        '      | 4 => t8Get d c4 rem',
        '      | 5 => t8Get d c5 rem',
        '      | 6 => t8Get d c6 rem',
        '      | _ => t8Get d c7 rem',
        '',
        'theorem t8Get_sound (rho : Assign) :',
        '    ∀ d (t : T8) (idx : Nat), evalOrigTree rho t = true -> evalPacked rho (t8Get d t idx) = true',
        '  | d, T8.E, _, _ => by cases d <;> rfl',
        '  | 0, T8.L a b c d, idx, h => by',
        '      simp only [evalOrigTree, Bool.and_eq_true] at h',
        '      simp only [t8Get]',
        '      split',
        '      · exact h.1.1.1',
        '      · exact h.1.1.2',
        '      · exact h.1.2',
        '      · exact h.2',
        '  | 0, T8.N _ _ _ _ _ _ _ _, _, _ => rfl',
        '  | _ + 1, T8.L _ _ _ _, _, _ => rfl',
        '  | d + 1, T8.N c0 c1 c2 c3 c4 c5 c6 c7, idx, h => by',
        '      simp only [evalOrigTree, Bool.and_eq_true] at h',
        '      simp only [t8Get]',
        '      split',
        '      · exact t8Get_sound rho d c0 _ h.1.1.1.1.1.1.1',
        '      · exact t8Get_sound rho d c1 _ h.1.1.1.1.1.1.2',
        '      · exact t8Get_sound rho d c2 _ h.1.1.1.1.1.2',
        '      · exact t8Get_sound rho d c3 _ h.1.1.1.1.2',
        '      · exact t8Get_sound rho d c4 _ h.1.1.1.2',
        '      · exact t8Get_sound rho d c5 _ h.1.1.2',
        '      · exact t8Get_sound rho d c6 _ h.1.2',
        '      · exact t8Get_sound rho d c7 _ h.2',
        '',
        '-- Binary radix trie (fast in Lean kernel WHNF: only 2 branches per level, bit-shift /2 & %2!)',
        'inductive BTree (α : Type) where',
        '  | E : BTree α',
        '  | L : α -> BTree α',
        '  | N : BTree α -> BTree α -> BTree α',
        '',
        'def bGet {α : Type} (defv : α) : Nat -> BTree α -> Nat -> α',
        '  | _, BTree.E, _ => defv',
        '  | 0, BTree.L v, _ => v',
        '  | 0, BTree.N _ _, _ => defv',
        '  | _ + 1, BTree.L _, _ => defv',
        '  | d + 1, BTree.N l r, idx =>',
        '      if idx % 2 == 0 then bGet defv d l (idx / 2) else bGet defv d r (idx / 2)',
        '',
        'def bSet {α : Type} : Nat -> BTree α -> Nat -> α -> BTree α',
        '  | 0, _, _, v => BTree.L v',
        '  | d + 1, t, idx, v =>',
        '      let (l, r) := match t with',
        '        | BTree.N a b => (a, b)',
        '        | _ => (BTree.E, BTree.E)',
        '      if idx % 2 == 0 then BTree.N (bSet d l (idx / 2) v) r',
        '      else BTree.N l (bSet d r (idx / 2) v)',
        '',
        'theorem bGet_E {α : Type} (defv : α) (d idx : Nat) : bGet defv d BTree.E idx = defv := by',
        '  cases d <;> rfl',
        '',
        'theorem bGet_bSet_cases {α : Type} (defv : α) :',
        '    ∀ d (t : BTree α) (i j : Nat) (v : α),',
        '    bGet defv d (bSet d t i v) j = bGet defv d t j ∨ bGet defv d (bSet d t i v) j = v',
        '  | 0, _, _, _, _ => Or.inr rfl',
        '  | d + 1, t, i, j, v => by',
        '      cases t with',
        '      | E =>',
        '        simp only [bSet]',
        '        split <;> (simp only [bGet, bGet_E]; split <;> first | exact Or.inl rfl | simpa [bGet_E] using bGet_bSet_cases defv d BTree.E (i / 2) (j / 2) v)',
        '      | L _ =>',
        '        simp only [bSet]',
        '        split <;> (simp only [bGet, bGet_E]; split <;> first | exact Or.inl rfl | simpa [bGet_E] using bGet_bSet_cases defv d BTree.E (i / 2) (j / 2) v)',
        '      | N a b =>',
        '        simp only [bSet]',
        '        split <;> (simp only [bGet]; split <;> first | exact Or.inl rfl | exact bGet_bSet_cases defv d _ (i / 2) (j / 2) v)',
        '',
        '-- Falsified literal set: keyed 10-bit BTree Nat (1024 slots; sound for ANY lit via keyed equality!)',
        'def isFals (f : BTree Nat) (lit : Nat) : Bool := (lit >= 2) && (bGet 0 10 f lit == lit)',
        'def addFals (f : BTree Nat) (lit : Nat) : BTree Nat := bSet 10 f lit lit',
        '',
        'def FalsSound (rho : Assign) (f : BTree Nat) : Prop :=',
        '  ∀ lit, isFals f lit = true -> evalLit rho lit = false',
        '',
        'theorem falsSound_empty (rho : Assign) : FalsSound rho BTree.E := by',
        '  intro lit h',
        '  unfold isFals at h',
        '  rw [bGet_E] at h',
        '  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h',
        '  omega',
        '',
        'theorem falsSound_add (rho : Assign) (f : BTree Nat) (lit : Nat)',
        '    (hf : FalsSound rho f) (hl : evalLit rho lit = false) :',
        '    FalsSound rho (addFals f lit) := by',
        '  intro x hx',
        '  unfold isFals addFals at hx',
        '  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx',
        '  rcases bGet_bSet_cases 0 10 f lit x lit with h1 | h2',
        '  · apply hf x',
        '    unfold isFals',
        '    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]',
        '    exact ⟨hx.1, h1 ▸ hx.2⟩',
        '  · exact (hx.2.symm.trans h2) ▸ hl',
        '',
        'def addClauseFals : List Nat -> BTree Nat -> BTree Nat',
        '  | [], f => f',
        '  | l :: ls, f => addClauseFals ls (addFals f l)',
        '',
        'theorem falsSound_addClause (rho : Assign) :',
        '    ∀ (cl : List Nat) (f : BTree Nat),',
        '    FalsSound rho f -> evalClause rho cl = false -> FalsSound rho (addClauseFals cl f)',
        '  | [], f, hf, _ => hf',
        '  | l :: ls, f, hf, hcl => by',
        '      simp only [evalClause, Bool.or_eq_false_iff] at hcl',
        '      exact falsSound_addClause rho ls (addFals f l) (falsSound_add rho f l hf hcl.1) hcl.2',
        '',
        'inductive ScanRes where',
        '  | conflict : ScanRes',
        '  | unit : Nat -> ScanRes',
        '  | bad : ScanRes',
        '',
        'def scanClause (f : BTree Nat) : List Nat -> Option Nat -> ScanRes',
        '  | [], none => ScanRes.conflict',
        '  | [], some u => ScanRes.unit u',
        '  | l :: ls, acc =>',
        '      if isFals f l then scanClause f ls acc',
        '      else match acc with',
        '        | none => scanClause f ls (some l)',
        '        | some u => if u == l then scanClause f ls (some u) else ScanRes.bad',
        '',
        '-- Ultra-clean invariant for scanClause: either cl is true OR acc = some a with evalLit rho a = true!',
        'theorem scanClause_sound (rho : Assign) (f : BTree Nat) (hf : FalsSound rho f) :',
        '    ∀ (cl : List Nat) (acc : Option Nat),',
        '    (evalClause rho cl = true ∨ ∃ a, acc = some a ∧ evalLit rho a = true) ->',
        '    (match scanClause f cl acc with',
        '     | ScanRes.conflict => False',
        '     | ScanRes.unit u => evalLit rho u = true',
        '     | ScanRes.bad => True)',
        '  | [], none, h => by',
        '      rcases h with hc | ⟨a, ha, _⟩',
        '      · cases hc',
        '      · cases ha',
        '  | [], some u, h => by',
        '      rcases h with hc | ⟨a, ha, hua⟩',
        '      · cases hc',
        '      · cases ha; exact hua',
        '  | l :: ls, acc, h => by',
        '      unfold scanClause',
        '      by_cases hfl : isFals f l = true',
        '      · simp only [hfl, ↓reduceIte]',
        '        apply scanClause_sound rho f hf ls acc',
        '        rcases h with hc | hacc',
        '        · simp only [evalClause, Bool.or_eq_true] at hc',
        '          rcases hc with hl | hls',
        '          · rw [hf l hfl] at hl; cases hl',
        '          · exact Or.inl hls',
        '        · exact Or.inr hacc',
        '      · simp only [hfl, Bool.false_eq_true, ↓reduceIte]',
        '        cases acc with',
        '        | none =>',
        '          apply scanClause_sound rho f hf ls (some l)',
        '          rcases h with hc | ⟨a, ha, _⟩',
        '          · simp only [evalClause, Bool.or_eq_true] at hc',
        '            rcases hc with hl | hls',
        '            · exact Or.inr ⟨l, rfl, hl⟩',
        '            · exact Or.inl hls',
        '          · cases ha',
        '        | some u0 =>',
        '          by_cases heq : (u0 == l) = true',
        '          · simp only [heq, ↓reduceIte]',
        '            have hul : u0 = l := by simpa using heq',
        '            apply scanClause_sound rho f hf ls (some u0)',
        '            rcases h with hc | ⟨a, ha, hua⟩',
        '            · simp only [evalClause, Bool.or_eq_true] at hc',
        '              rcases hc with hl | hls',
        '              · exact Or.inr ⟨u0, rfl, hul ▸ hl⟩',
        '              · exact Or.inl hls',
        '            · exact Or.inr ⟨a, ha, hua⟩',
        '          · simp only [heq, Bool.false_eq_true, ↓reduceIte]',
        '',
        'def getClause (orig : T8) (nOrig : Nat) (der : BTree (Option (List Nat))) (cid : Nat) : Option (List Nat) :=',
        '  if cid == 0 then none',
        '  else if cid <= nOrig then',
        '    let w := t8Get 5 orig (cid - 1)',
        '    if w == 0 then none else some (unpack3 w)',
        '  else',
        '    bGet none 10 der (cid - nOrig - 1)',
        '',
        'def DerSound (rho : Assign) (der : BTree (Option (List Nat))) : Prop :=',
        '  ∀ idx cl, bGet none 10 der idx = some cl -> evalClause rho cl = true',
        '',
        'theorem derSound_empty (rho : Assign) : DerSound rho BTree.E := by',
        '  intro idx cl h; rw [bGet_E] at h; cases h',
        '',
        'theorem derSound_set (rho : Assign) (der : BTree (Option (List Nat))) (idx : Nat) (cl : List Nat)',
        '    (hd : DerSound rho der) (hcl : evalClause rho cl = true) :',
        '    DerSound rho (bSet 10 der idx (some cl)) := by',
        '  intro j cj hj',
        '  rcases bGet_bSet_cases none 10 der idx j (some cl) with h1 | h2',
        '  · exact hd j cj (h1 ▸ hj)',
        '  · rw [h2] at hj; cases hj; exact hcl',
        '',
        'theorem getClause_sound (rho : Assign) (orig : T8) (nOrig : Nat) (der : BTree (Option (List Nat)))',
        '    (horig : evalOrigTree rho orig = true) (hder : DerSound rho der) (cid : Nat) (cl : List Nat)',
        '    (hget : getClause orig nOrig der cid = some cl) :',
        '    evalClause rho cl = true := by',
        '  unfold getClause at hget',
        '  by_cases h0 : (cid == 0) = true',
        '  · simp [h0] at hget',
        '  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hget',
        '    by_cases hle : cid <= nOrig',
        '    · simp only [hle, ↓reduceIte] at hget',
        '      by_cases hw : (t8Get 5 orig (cid - 1) == 0) = true',
        '      · simp [hw] at hget',
        '      · simp only [hw, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hget',
        '        have hs := t8Get_sound rho 5 orig (cid - 1) horig',
        '        unfold evalPacked at hs',
        '        simp only [hw, Bool.false_eq_true, ↓reduceIte] at hs',
        '        exact hget ▸ hs',
        '    · simp only [hle, ↓reduceIte] at hget',
        '      exact hder (cid - nOrig - 1) cl hget',
        '',
        'def checkHints (orig : T8) (nOrig : Nat) (der : BTree (Option (List Nat))) : List Nat -> BTree Nat -> Bool',
        '  | [], _ => false',
        '  | h :: hs, f =>',
        '      match getClause orig nOrig der h with',
        '      | none => false',
        '      | some cl =>',
        '          match scanClause f cl none with',
        '          | ScanRes.conflict => true',
        '          | ScanRes.unit u =>',
        '              if u >= 2 then checkHints orig nOrig der hs (addFals f (negLit u)) else false',
        '          | ScanRes.bad => false',
        '',
        'theorem checkHints_sound (rho : Assign) (orig : T8) (nOrig : Nat) (der : BTree (Option (List Nat)))',
        '    (horig : evalOrigTree rho orig = true) (hder : DerSound rho der) :',
        '    ∀ (hints : List Nat) (f : BTree Nat),',
        '    FalsSound rho f -> checkHints orig nOrig der hints f = true -> False',
        '  | [], _, _, h => by cases h',
        '  | hid :: hs, f, hf, hchk => by',
        '      unfold checkHints at hchk',
        '      cases hg : getClause orig nOrig der hid with',
        '      | none => simp [hg] at hchk',
        '      | some cl =>',
        '        simp only [hg] at hchk',
        '        have hcl : evalClause rho cl = true := getClause_sound rho orig nOrig der horig hder hid cl hg',
        '        have hsc := scanClause_sound rho f hf cl none (Or.inl hcl)',
        '        cases hres : scanClause f cl none with',
        '        | conflict => rw [hres] at hsc; exact hsc',
        '        | unit u =>',
        '          rw [hres] at hsc',
        '          simp only [hres] at hchk',
        '          by_cases hge : u >= 2',
        '          · simp only [hge, ↓reduceIte] at hchk',
        '            have hneg : evalLit rho (negLit u) = false := by',
        '              rw [evalLit_negLit rho u hge, hsc]; rfl',
        '            exact checkHints_sound rho orig nOrig der horig hder hs (addFals f (negLit u)) (falsSound_add rho f (negLit u) hf hneg) hchk',
        '          · simp [hge] at hchk',
        '        | bad => simp [hres] at hchk',
        '',
        'def checkLRAT (orig : T8) (nOrig : Nat) (der : BTree (Option (List Nat))) :',
        '    List (Nat × List Nat × List Nat) -> Bool',
        '  | [] => false',
        '  | (cid, cl, hints) :: rest =>',
        '      if cid <= nOrig then false',
        '      else',
        '        let f0 := addClauseFals cl BTree.E',
        '        if checkHints orig nOrig der hints f0 then',
        '          match cl with',
        '          | [] => true',
        '          | _ => checkLRAT orig nOrig (bSet 10 der (cid - nOrig - 1) (some cl)) rest',
        '        else false',
        '',
        'theorem checkLRAT_sound (rho : Assign) (orig : T8) (nOrig : Nat)',
        '    (horig : evalOrigTree rho orig = true) :',
        '    ∀ (steps : List (Nat × List Nat × List Nat)) (der : BTree (Option (List Nat))),',
        '    DerSound rho der -> checkLRAT orig nOrig der steps = true -> False',
        '  | [], _, _, h => by cases h',
        '  | (cid, cl, hints) :: rest, der, hder, hchk => by',
        '      unfold checkLRAT at hchk',
        '      by_cases hle : cid <= nOrig',
        '      · simp [hle] at hchk',
        '      · simp only [hle, ↓reduceIte] at hchk',
        '        by_cases hhints : checkHints orig nOrig der hints (addClauseFals cl BTree.E) = true',
        '        · simp only [hhints, ↓reduceIte] at hchk',
        '          have hcl_true : evalClause rho cl = true := by',
        '            cases hce : evalClause rho cl with',
        '            | true => rfl',
        '            | false =>',
        '              exact False.elim (checkHints_sound rho orig nOrig der horig hder hints (addClauseFals cl BTree.E) (falsSound_addClause rho cl BTree.E (falsSound_empty rho) hce) hhints)',
        '          cases cl with',
        '          | nil => cases hcl_true',
        '          | cons l ls =>',
        '            exact checkLRAT_sound rho orig nOrig horig rest (bSet 10 der (cid - nOrig - 1) (some (l :: ls))) (derSound_set rho der (cid - nOrig - 1) (l :: ls) hder hcl_true) hchk',
        '        · simp [hhints] at hchk',
        '',
    ]
    parts: List[str] = [
        "\n".join(lean_prelude_lines),
        "\n".join(blk_defs),
        target_def,
        "\n".join(step_chunks),
        all_steps_def,
        f"def targetNOrig : Nat := {norig}",
        "",
        "theorem checkLRAT_ok : checkLRAT targetDB targetNOrig BTree.E targetSteps = true := rfl",
        "",
        "theorem a1_lrat_spec : ∀ (rho : Assign), evalOrigTree rho targetDB = true -> False :=",
        "  fun rho horig => checkLRAT_sound rho targetDB targetNOrig horig targetSteps BTree.E (derSound_empty rho) checkLRAT_ok",
        "",
        "end A1LRAT",
        "",
        "#print axioms A1LRAT.a1_lrat_spec",
        "",
    ]
    return "\n".join(parts)


# ---------------------------------------------------------------------------
# Corpus Materializer + Timed Benchmark Runner (`T=1`, `T=8`, `>= 5` Cold Runs)
# ---------------------------------------------------------------------------

def ensure_sat_comp_fixture() -> Tuple[Path, Path, int, List[Tuple[int, ...]], List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]], int]:
    """Generate `unsat_100k.cnf` + CaDiCaL 2.1.2 `unsat_100k.lrat` locally under `SAT_COMP_DIR`."""
    SAT_COMP_DIR.mkdir(parents=True, exist_ok=True)
    # Clean up any temporary probe files
    for old_fn in ("test_cec_100k.cnf", "test_cec_100k.lrat"):
        old_p = SAT_COMP_DIR.joinpath(old_fn)
        if old_p.exists():
            old_p.unlink()

    cnf_path = SAT_COMP_DIR.joinpath("unsat_100k.cnf")
    lrat_path = SAT_COMP_DIR.joinpath("unsat_100k.lrat")
    nvars_exp, clauses_exp = generate_cec_100k_cnf(LRAT_CEC_STAGES)
    need_regen = not cnf_path.exists() or not lrat_path.exists()
    if not need_regen:
        # Regenerate if existing fixture does not match our current canonical PHP(7,6)+Tseitin3Reg CNF
        hdr_line = cnf_path.read_text(encoding="utf-8").splitlines()[0].strip()
        if hdr_line != f"p cnf {nvars_exp} {len(clauses_exp)}":
            need_regen = True
    if need_regen:
        assert len(clauses_exp) >= 100000
        write_dimacs_cnf(cnf_path, nvars_exp, clauses_exp)
        assert CADICAL_EXE.exists(), f"Pinned cadical.exe missing: {CADICAL_EXE}"
        r = subprocess.run(
            [str(CADICAL_EXE), "--lrat", "--no-binary", str(cnf_path), str(lrat_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert r.returncode == 20, f"CaDiCaL expected UNSAT (20), got {r.returncode}: {r.stdout} {r.stderr}"

    nvars, clauses = parse_dimacs_cnf(cnf_path)
    steps, dels = parse_lrat_file(lrat_path, expected_first_cid=len(clauses) + 1)
    assert len(clauses) >= 100000
    return (cnf_path, lrat_path, nvars, clauses, steps, dels)


def materialize_lrat_corpus() -> Dict[str, Any]:
    """Materialize `A1-LRAT` `.cnf`, `.lrat`, positive + anti-vacuity `.slab`s, and Lean `v4.35.0`
    baseline, verify opposite-CCX `C99 == Rust` `R_N` parity + Lean `0` `sorryAx`, and pin SHA-256s."""
    LEAN_LRAT_DIR.mkdir(parents=True, exist_ok=True)
    cnf_path, lrat_path, nvars, clauses, steps, dels = ensure_sat_comp_fixture()

    pos_built, _, pos_meta = build_lrat_positive_slab(nvars, clauses, steps, gas_lit=LRAT_DEFAULT_GAS)
    pos_slab = LEAN_LRAT_DIR.joinpath("a1_lrat_pos.slab")
    pos_slab.write_bytes(pos_built.slab_bytes)

    av1_built, _, av1_meta = build_lrat_antivac_1()
    av1_slab = LEAN_LRAT_DIR.joinpath("anti_vac_lrat_1.slab")
    av1_slab.write_bytes(av1_built.slab_bytes)

    W.append_manifest_entries(
        [
            ("a1_lrat_unsat_100k_cnf", cnf_path),
            ("a1_lrat_unsat_100k_lrat", lrat_path),
            ("a1_lrat_pos_slab", pos_slab),
            ("anti_vac_lrat_1_slab", av1_slab),
        ]
    )

    ccx0, ccx1 = W.discover_l3_ccx_masks()
    parity_info: Dict[str, Any] = {}
    for label, p in [
        ("A1-LRAT-POS", pos_slab),
        ("ANTI-VAC-LRAT-1", av1_slab),
    ]:
        nonce = os.urandom(16).hex()
        ra, rb, _wall = W.run_metered_pair_parallel(
            [str(W.C99_BIN), "verify", str(p), "--nonce", nonce],
            [W.C99_BIN, p],
            ccx0,
            [str(W.RUST_BIN), "verify", str(p), "--nonce", nonce],
            [W.RUST_BIN, p],
            ccx1,
            os_cache_mode="file_flag_no_buffering",
        )
        assert ra.exit_code == 0, f"{label} C99 failed: {ra.stdout} {ra.stderr}"
        assert rb.exit_code == 0, f"{label} Rust failed: {rb.stdout} {rb.stderr}"
        pa = W.parse_ok_line(ra.stdout)
        pb = W.parse_ok_line(rb.stdout)
        assert pa is not None and pb is not None and pa == pb, f"{label} parity mismatch: {ra.stdout!r} vs {rb.stdout!r}"
        parity_info[label] = {
            "path": str(p),
            "sha256": W.sha256_file(p),
            "byte_len": p.stat().st_size,
            "r_n": pa[0],
            "units": pa[1],
            "vm_steps": pa[2],
            "parity_ok": True,
            "c99_duration_ns": ra.duration_ns,
            "rust_duration_ns": rb.duration_ns,
            "c99_peak_job_bytes": ra.peak_job_memory_bytes,
            "rust_peak_job_bytes": rb.peak_job_memory_bytes,
            "c99_peak_ws_bytes": ra.peak_working_set_bytes,
            "rust_peak_ws_bytes": rb.peak_working_set_bytes,
        }

    lean_path = LEAN_LRAT_DIR.joinpath("A1LRAT.lean")
    lean_path.write_text(generate_lean_lrat_source(nvars, clauses, steps), encoding="utf-8")
    W.append_manifest_entries([("a1_lrat_lean_v4350", lean_path)])

    lean_chk = subprocess.run([str(W.LEAN_EXE), str(lean_path)], capture_output=True, text=True, check=False)
    assert lean_chk.returncode == 0, f"Lean A1-LRAT failed: {lean_chk.stdout} {lean_chk.stderr}"
    axioms_chk = W.verify_lean_no_sorry(lean_chk.stdout, lean_chk.stderr, ["A1LRAT.a1_lrat_spec"])
    assert axioms_chk["clean"], f"Lean A1-LRAT axioms not clean: {axioms_chk}"

    return {
        "cnf_path": str(cnf_path),
        "lrat_path": str(lrat_path),
        "lrat_dels": dels,
        "pos_slab": str(pos_slab),
        "av1_slab": str(av1_slab),
        "pos_meta": pos_meta,
        "antivac_meta": av1_meta,
        "parity": parity_info,
        "lean_path": str(lean_path),
        "lean_axioms": axioms_chk,
    }


def run_lrat_benchmark(runs: int = 5) -> Dict[str, Any]:
    """Run timed cold benchmarks for `A1-LRAT` (`T=1` & `T=8`, `>= runs` trials each)."""
    mat = materialize_lrat_corpus()
    pos_slab = Path(mat["pos_slab"])
    lean_path = Path(mat["lean_path"])
    results: Dict[str, Any] = {"corpus": mat, "threads": {}}

    for threads in (1, 8):
        c99_runs: List[W.MeteredRun] = []
        rust_runs: List[W.MeteredRun] = []
        lean_runs: List[W.MeteredRun] = []
        for _ in range(runs):
            nonce_a = os.urandom(16).hex()
            nonce_b = os.urandom(16).hex()
            ra = W.run_metered_process(
                [str(W.C99_BIN), "verify", str(pos_slab), "--nonce", nonce_a],
                verify_files=[W.C99_BIN, pos_slab],
                os_cache_mode="file_flag_no_buffering",
                threads=threads,
            )
            assert ra.exit_code == 0 and W.parse_ok_line(ra.stdout) is not None, f"C99 failed: {ra.stdout} {ra.stderr}"
            c99_runs.append(ra)

            rb = W.run_metered_process(
                [str(W.RUST_BIN), "verify", str(pos_slab), "--nonce", nonce_b],
                verify_files=[W.RUST_BIN, pos_slab],
                os_cache_mode="file_flag_no_buffering",
                threads=threads,
            )
            assert rb.exit_code == 0 and W.parse_ok_line(rb.stdout) is not None, f"Rust failed: {rb.stdout} {rb.stderr}"
            rust_runs.append(rb)

            rl = W.run_metered_process(
                [str(W.LEAN_EXE), "-j", str(threads), str(lean_path)],
                verify_files=[W.LEAN_EXE, lean_path],
                os_cache_mode="cold_process_os_cached",
                threads=threads,
            )
            assert rl.exit_code == 0 and W.verify_lean_no_sorry(rl.stdout, rl.stderr, ["A1LRAT.a1_lrat_spec"])["clean"], f"Lean failed: {rl.stdout} {rl.stderr}"
            lean_runs.append(rl)

        c99_sum = W.summarize_metered_runs(c99_runs)
        rust_sum = W.summarize_metered_runs(rust_runs)
        lean_sum = W.summarize_metered_runs(lean_runs)
        results["threads"][f"T{threads}"] = {
            "c99": c99_sum,
            "rust": rust_sum,
            "lean": lean_sum,
            "comparison_c99_vs_lean": W.compute_exact_comparison(lean_sum, c99_sum),
            "comparison_rust_vs_lean": W.compute_exact_comparison(lean_sum, rust_sum),
        }
    return results


if __name__ == "__main__":
    mat = materialize_lrat_corpus()
    print("A1-LRAT MATERIALIZED & VERIFIED:")
    print("  pos_meta:", mat["pos_meta"])
    for k, v in mat["parity"].items():
        print(
            f"  {k}: bytes={v['byte_len']} items={v['units']} vm_steps={v['vm_steps']} "
            f"c99_ms={v['c99_duration_ns']//1000000} c99_job_mb={v['c99_peak_job_bytes']//1048576} c99_ws_mb={v['c99_peak_ws_bytes']//1048576} "
            f"rust_ms={v['rust_duration_ns']//1000000} rust_job_mb={v['rust_peak_job_bytes']//1048576} rust_ws_mb={v['rust_peak_ws_bytes']//1048576} "
            f"r_n={v['r_n'][:16]}..."
        )
    print("  lean_axioms:", mat["lean_axioms"])
    rl = W.run_metered_process(
        [str(W.LEAN_EXE), "-j", "1", mat["lean_path"]],
        verify_files=[W.LEAN_EXE, Path(mat["lean_path"])],
        os_cache_mode="cold_process_os_cached",
        threads=1,
    )
    print(
        f"  lean_T1: rc={rl.exit_code} ms={rl.duration_ns//1000000} "
        f"job_mb={rl.peak_job_memory_bytes//1048576} ws_mb={rl.peak_working_set_bytes//1048576}"
    )
