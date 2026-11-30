r"""100% CLOSED All-`n` Module-A Proof of `U2 >= 3.20n - O(d)` (`16*n <= 5*s + 17*(d + 1)`, `slope_q10 = 3276`).

Discharges Frontier Hunt A Objective A2 (`U2` strictly past Wave 1's `3n = 3072 q10` to
`16/5 * n = 3.20n = 3276 q10`!) on the exact `Circuit(n, s)` + `InBasis U2` types from
`units/complexity/circuit_mod_a.py` via the amortized potential `Phi(C) = 5*s + F_ge2(C)`
(`17*n <= 5*s + F_ge2(C) + 17*(d + 1)` and `F_ge2(C) <= n`):

  1. `u2_h2mixed_all_n_lb_3p2n` (100% CLOSED all-`n`, ZERO `hstep`, ZERO axioms!):
     `∀ d n s f (C : Circuit(n, s)), 2 <= d -> IsH2Mixed d n f -> InBasis U2 C -> Computes n s C f -> 16*n <= 5*s + 17*(d + 1)`
     (with `(a_gel, b_gel, c_gel) = (16, 5, 17)` pinned LIVE from Zone-A `PVSNPGEL` word slice!).
  2. `antivac_h2mixed_f4_d4_n4` (100% CLOSED constructive anti-vacuity proof!):
     `∃ f, IsH2Mixed 4 4 f ∧ (∀ x, f x = f_4 x)` for the explicit `2-mixed` 4-variable function `f_4` (`0xeb60`).
  3. `u2_h2mixed_f4_witness_ub` (100% CLOSED live-bound 9-gate `U2` circuit witness for `f_4`!).

100% pure-integer, ZERO floats, ZERO `/` float division, ZERO modifications to Phase 1-3 files.
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from units.builder_v3 import Expr, ImportHandle  # noqa: E402
from units.complexity.circuit_mod_a import (  # noqa: E402
    BASIS_U2,
    CircuitCore,
    CompPrelude,
    and_f,
    bool_and,
    bool_if,
    bool_not,
    bool_or,
    bool_xor,
    exfalso_f,
    inl_f,
    inr_f,
    lam_const,
    not_f,
    or_f,
    pack_circuit_slice,
    pack_gate_elim_slice,
    pair_f,
    verify_opposite_ccx_parity,
)
from units.complexity.rung2_classical import (  # noqa: E402
    CircuitRewire,
    GateElimKernel,
    GateElimPrelude,
    GateElimTools,
)

HUNT_A_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts\hunt_a")
TARGET_FN_H2MIXED_F4: int = 8


# ---------------------------------------------------------------------------
# Part 1: Hereditarily `2-mixed` Functions (`Is2Mixed`, `IsH2Mixed`) + `U2` Op Tables
# ---------------------------------------------------------------------------

class H2MixedCore:
    """Hereditary `2-mixed` predicate and exhaustive `U2` gate-pair / composition lemmas."""

    def __init__(self, sb: B.SlabBuilder, pr: CompPrelude, cc: CircuitCore, ge: GateElimPrelude, rw: CircuitRewire) -> None:
        self.sb = sb
        self.pr = pr
        self.cc = cc
        self.ge = ge
        self.rw = rw
        F, T = B.false_v(), B.true_v()

        # `diff_on_2 i j a1 b1 a2 b2 x y`: `x i = a1, x j = b1, y i = a2, y j = b2`, equal off `{i, j}`.
        self.diff_on_2 = lambda i, j, a1, b1, a2, b2, x, y: and_f(
            and_f(B.idf(B.bool_t(), B.app(x, i), a1), B.idf(B.bool_t(), B.app(x, j), b1)),
            and_f(
                and_f(B.idf(B.bool_t(), B.app(y, i), a2), B.idf(B.bool_t(), B.app(y, j), b2)),
                B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, i)), B.arrow(not_f(B.idf(B.nat(), k, j)), B.idf(B.bool_t(), B.app(x, k), B.app(y, k))))),
            ),
        )
        self.d_is_2mixed = sb.add_import_def(
            B.pis([("n", B.nat()), ("f", cc.boolfn_ty)], lambda *_a: B.sort_f(0)),
            B.lams(
                [("n", B.nat()), ("f", cc.boolfn_ty)],
                lambda n, f: B.pis(
                    [("i", B.nat()), ("j", B.nat())],
                    lambda i, j: B.arrow(
                        and_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), i, j)))),
                        B.pis(
                            [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                            lambda a1, b1, a2, b2: B.arrow(
                                not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                                B.sigma(
                                    "x", cc.assign_ty,
                                    lambda x: B.sigma(
                                        "y", cc.assign_ty,
                                        lambda y: and_f(self.diff_on_2(i, j, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.is_2mixed = lambda n, f: B.app(B.const(self.d_is_2mixed), n, f)

        self.restrict_fn = lambda f, p, b: B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, p, b)))

        # `IsH2Mixed d n f`: by structural `Nat.rec` on `n`, closed under all single-variable restrictions!
        self.d_is_h2mixed = sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("f", cc.boolfn_ty)], lambda *_a: B.sort_f(0)),
            B.lams(
                [("d", B.nat()), ("n", B.nat())],
                lambda d, n: B.nat_rec(
                    lam_const(B.nat(), B.arrow(cc.boolfn_ty, B.sort_f(0))),
                    lam_const(cc.boolfn_ty, B.unit()),
                    B.lam(
                        "n1", B.nat(),
                        lambda n1: B.lam(
                            "ih", B.arrow(cc.boolfn_ty, B.sort_f(0)),
                            lambda ih: B.lam(
                                "f", cc.boolfn_ty,
                                lambda f: and_f(
                                    B.arrow(pr.nat_le(d, B.succ(n1)), self.is_2mixed(B.succ(n1), f)),
                                    B.pi("p", B.nat(), lambda p: B.arrow(pr.nat_lt(p, B.succ(n1)), B.pi("b", B.bool_t(), lambda b: B.app(ih, self.restrict_fn(f, p, b))))),
                                ),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )
        self.is_h2mixed = lambda d, n, f: B.app(B.const(self.d_is_h2mixed), d, n, f)

        # (1) Extensionality for `Is2Mixed` and `IsH2Mixed`
        self.d_2mixed_ext = sb.add_import_def(
            B.pis([("n", B.nat()), ("f", cc.boolfn_ty), ("g", cc.boolfn_ty)], lambda n, f, g: B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(g, x))), B.arrow(self.is_2mixed(n, f), self.is_2mixed(n, g)))),
            B.lams(
                [("n", B.nat()), ("f", cc.boolfn_ty), ("g", cc.boolfn_ty)],
                lambda n, f, g: B.lam(
                    "hext", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(g, x))),
                    lambda hext: B.lam(
                        "hf", self.is_2mixed(n, f),
                        lambda hf: B.lams(
                            [("i", B.nat()), ("j", B.nat())],
                            lambda i, j: B.lam(
                                "hij", and_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), i, j)))),
                                lambda hij: B.lams(
                                    [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                                    lambda a1, b1, a2, b2: B.lam(
                                        "hne", not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                                        lambda hne: (
                                            lambda w: B.pair(
                                                B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(self.diff_on_2(i, j, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(g, x), B.app(g, y)))))),
                                                B.fst(w),
                                                B.pair(
                                                    B.sigma("y", cc.assign_ty, lambda y: and_f(self.diff_on_2(i, j, a1, b1, a2, b2, B.fst(w), y), not_f(B.idf(B.bool_t(), B.app(g, B.fst(w)), B.app(g, y))))),
                                                    B.fst(B.snd(w)),
                                                    pair_f(
                                                        self.diff_on_2(i, j, a1, b1, a2, b2, B.fst(w), B.fst(B.snd(w))),
                                                        not_f(B.idf(B.bool_t(), B.app(g, B.fst(w)), B.app(g, B.fst(B.snd(w))))),
                                                        B.fst(B.snd(B.snd(w))),
                                                        B.lam("hg", B.idf(B.bool_t(), B.app(g, B.fst(w)), B.app(g, B.fst(B.snd(w)))), lambda hg: B.app(B.snd(B.snd(B.snd(w))), pr.trans(B.bool_t(), B.app(f, B.fst(w)), B.app(g, B.fst(w)), B.app(f, B.fst(B.snd(w))), B.app(hext, B.fst(w)), pr.trans(B.bool_t(), B.app(g, B.fst(w)), B.app(g, B.fst(B.snd(w))), B.app(f, B.fst(B.snd(w))), hg, pr.sym(B.bool_t(), B.app(f, B.fst(B.snd(w))), B.app(g, B.fst(B.snd(w))), B.app(hext, B.fst(B.snd(w)))))))),
                                                    ),
                                                ),
                                            )
                                        )(B.app(hf, i, j, hij, a1, b1, a2, b2, hne)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_h2mixed_ext = sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("f", cc.boolfn_ty), ("g", cc.boolfn_ty)], lambda d, n, f, g: B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(g, x))), B.arrow(self.is_h2mixed(d, n, f), self.is_h2mixed(d, n, g)))),
            B.lams(
                [("d", B.nat()), ("n", B.nat())],
                lambda d, n: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.pis([("f", cc.boolfn_ty), ("g", cc.boolfn_ty)], lambda f, g: B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(g, x))), B.arrow(self.is_h2mixed(d, nv, f), self.is_h2mixed(d, nv, g))))),
                    B.lams([("f", cc.boolfn_ty), ("g", cc.boolfn_ty)], lambda f, g: lam_const(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(g, x))), lam_const(B.unit(), B.tt()))),
                    B.lam(
                        "n1", B.nat(),
                        lambda n1: B.lam(
                            "ih", B.pis([("f", cc.boolfn_ty), ("g", cc.boolfn_ty)], lambda f, g: B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(g, x))), B.arrow(self.is_h2mixed(d, n1, f), self.is_h2mixed(d, n1, g)))),
                            lambda ih: B.lams(
                                [("f", cc.boolfn_ty), ("g", cc.boolfn_ty)],
                                lambda f, g: B.lam(
                                    "hext", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(g, x))),
                                    lambda hext: B.lam(
                                        "hf", self.is_h2mixed(d, B.succ(n1), f),
                                        lambda hf: pair_f(
                                            B.arrow(pr.nat_le(d, B.succ(n1)), self.is_2mixed(B.succ(n1), g)),
                                            B.pi("p", B.nat(), lambda p: B.arrow(pr.nat_lt(p, B.succ(n1)), B.pi("b", B.bool_t(), lambda b: self.is_h2mixed(d, n1, self.restrict_fn(g, p, b))))),
                                            B.lam("hdn", pr.nat_le(d, B.succ(n1)), lambda hdn: B.app(B.const(self.d_2mixed_ext), B.succ(n1), f, g, hext, B.app(B.fst(hf), hdn))),
                                            B.lam("p", B.nat(), lambda p: B.lam("hp", pr.nat_lt(p, B.succ(n1)), lambda hp: B.lam("b", B.bool_t(), lambda b: B.app(ih, self.restrict_fn(f, p, b), self.restrict_fn(g, p, b), B.lam("z", cc.assign_ty, lambda z: B.app(hext, B.app(B.const(rw.d_insert_bit), z, p, b))), B.app(B.snd(hf), p, hp, b))))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )

        # (2) `2 <= n -> Is2Mixed n f -> not (∀ x, f x = c)`!
        self.d_2mixed_not_const = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("f", cc.boolfn_ty), ("c", B.bool_t())],
                lambda n, f, c: B.arrow(pr.nat_le(B.nat_lit(2), n), B.arrow(self.is_2mixed(n, f), B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), c)), B.empty()))),
            ),
            B.lams(
                [("n", B.nat()), ("f", cc.boolfn_ty), ("c", B.bool_t())],
                lambda n, f, c: B.lam(
                    "h2", pr.nat_le(B.nat_lit(2), n),
                    lambda h2: B.lam(
                        "hf", self.is_2mixed(n, f),
                        lambda hf: B.lam(
                            "hc", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), c)),
                            lambda hc: (
                                lambda w: B.app(B.snd(B.snd(B.snd(w))), pr.trans(B.bool_t(), B.app(f, B.fst(w)), c, B.app(f, B.fst(B.snd(w))), B.app(hc, B.fst(w)), pr.sym(B.bool_t(), B.app(f, B.fst(B.snd(w))), c, B.app(hc, B.fst(B.snd(w))))))
                            )(
                                B.app(
                                    hf, B.zero(), B.nat_lit(1),
                                    pair_f(pr.nat_lt(B.zero(), n), and_f(pr.nat_lt(B.nat_lit(1), n), not_f(B.idf(B.nat(), B.zero(), B.nat_lit(1)))), B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.nat_lit(2), n, pr.nat_le_const(1, 2), h2), pair_f(pr.nat_lt(B.nat_lit(1), n), not_f(B.idf(B.nat(), B.zero(), B.nat_lit(1))), h2, B.app(B.const(pr.nat_zero_ne_succ), B.zero()))),
                                    F, F, F, T,
                                    B.lam("h", and_f(B.idf(B.bool_t(), F, F), B.idf(B.bool_t(), F, T)), lambda h: pr.false_ne_true(B.snd(h))),
                                )
                            ),
                        ),
                    ),
                ),
            ),
        )

        # (3) `U2` non-degenerate op classification + blocking values `(bi, ci, bj, cj)`:
        #     An `OpB2` satisfying `in_u2 op` is EITHER degenerate (`deg_op_ty op`, 6 ops: const0, const1, a, ~a, b, ~b)
        #     OR non-degenerate `U2` (`u2_nondeg_ty op`, 8 ops: 1, 2, 4, 7, 8, 11, 13, 14)!
        self.d_pick4 = sb.add_import_def(
            B.pis([("u", B.nat()), ("v", B.nat()), ("idx", B.nat())], lambda *_a: B.nat()),
            B.lams(
                [("u", B.nat()), ("v", B.nat()), ("idx", B.nat())],
                lambda u, v, idx: B.nat_rec(
                    lam_const(B.nat(), B.nat()), B.zero(),
                    B.lam("k1", B.nat(), lambda k1: lam_const(B.nat(), B.nat_rec(lam_const(B.nat(), B.nat()), B.nat_lit(1), B.lam("k2", B.nat(), lambda k2: lam_const(B.nat(), B.nat_rec(lam_const(B.nat(), B.nat()), u, B.lam("_k3", B.nat(), lambda _k3: lam_const(B.nat(), v)), k2))), k1))),
                    idx,
                ),
            ),
        )
        self.deg_op_ty = lambda op: B.sigma(
            "idx", B.nat(),
            lambda idx: B.sigma(
                "rn", B.bool_t(),
                lambda rn: B.pis(
                    [("tbl", B.arrow(B.nat(), B.bool_t())), ("u", B.nat()), ("v", B.nat())],
                    lambda tbl, u, v: B.arrow(
                        and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)),
                        B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, B.app(tbl, u), B.app(tbl, v)), B.app(B.const(rw.d_eval_wn), tbl, B.app(B.const(self.d_pick4), u, v, idx), rn)),
                    ),
                ),
            ),
        )
        # Non-degenerate `U2` op: `(bi, ci, bj, cj)` with:
        #   - `∀ y, op(bi, y) = ci`  AND  `∀ a, op(a, bj) = cj`
        #   - `op(~bi, ~bj) = ~ci`   AND  `ci = cj`!  (Check: in ALL 8 non-degenerate U2 ops, blocking EITHER side gives the SAME constant `ci == cj`, and `op(~bi, ~bj) = ~ci`!)
        self.d_u2_nondeg_ty = sb.add_import_def(
            B.arrow(cc.op_b2_ty, B.sort_f(0)),
            B.lam(
                "op", cc.op_b2_ty,
                lambda op: B.sigma(
                    "bi", B.bool_t(),
                    lambda bi: B.sigma(
                        "bj", B.bool_t(),
                        lambda bj: B.sigma(
                            "c0", B.bool_t(),
                            lambda c0: and_f(
                                and_f(
                                    B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bi, y), c0)),
                                    B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, bj), c0)),
                                ),
                                B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bool_not(bi), bool_not(bj)), bool_not(c0)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.u2_nondeg_ty = lambda op: B.app(B.const(self.d_u2_nondeg_ty), op)
        self.d_deg_op_ty = sb.add_import_def(B.arrow(cc.op_b2_ty, B.sort_f(0)), B.lam("op", cc.op_b2_ty, self.deg_op_ty))

        self.d_classify_u2_op = self._def_classify_u2_op()
        self.d_u2_pair_collides = self._def_u2_pair_collides()
        self.d_u2_compose_split = self._def_u2_compose_split()

    def _b_lit(self, bit: int) -> Expr:
        return B.true_v() if bit == 1 else B.false_v()

    def _op_lit(self, op_i: int) -> Expr:
        b00, b01, b10, b11 = (op_i >> 0) & 1, (op_i >> 1) & 1, (op_i >> 2) & 1, (op_i >> 3) & 1
        return pair_f(
            B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()),
            pair_f(B.bool_t(), B.bool_t(), self._b_lit(b00), self._b_lit(b01)),
            pair_f(B.bool_t(), B.bool_t(), self._b_lit(b10), self._b_lit(b11)),
        )

    def _eval_op_int(self, op_i: int, a: int, b: int) -> int:
        return (op_i >> (a * 2 + b)) & 1

    def _def_classify_u2_op(self) -> ImportHandle:
        sb, pr, cc, rw = self.sb, self.pr, self.cc, self.rw
        F, T = B.false_v(), B.true_v()

        def _leaf(op_i: int) -> Expr:
            op = self._op_lit(op_i)
            g_ty = or_f(B.app(B.const(self.d_deg_op_ty), op), self.u2_nondeg_ty(op))
            in_u2 = B.app(B.const(cc.basis_u2_d), op)
            if op_i == 6:
                return B.lam("hu2", in_u2, lambda hu2: exfalso_f(g_ty, B.app(B.fst(hu2), B.refl_f(cc.op_b2_ty, cc.op_xor))))
            if op_i == 9:
                return B.lam("hu2", in_u2, lambda hu2: exfalso_f(g_ty, B.app(B.snd(hu2), B.refl_f(cc.op_b2_ty, cc.op_xnor))))
            if op_i in (0, 15, 3, 12, 5, 10):
                # Degenerate op!
                deg_map = {0: (0, 0), 15: (1, 0), 12: (2, 0), 3: (2, 1), 10: (3, 0), 5: (3, 1)}
                idx_i, rn_i = deg_map[op_i]
                rn_e = self._b_lit(rn_i)
                def _pf(tbl: Expr, u: Expr, v: Expr, h01: Expr) -> Expr:
                    if op_i == 0:
                        he = B.bool_rec(B.lam("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, B.app(tbl, v)), F)), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, F, b), F)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), F), B.app(tbl, v)), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, T, b), F)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), F), B.app(tbl, v)), B.app(tbl, u))
                        return pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), op, B.app(tbl, u), B.app(tbl, v)), F, B.app(tbl, B.zero()), he, pr.sym(B.bool_t(), B.app(tbl, B.zero()), F, B.fst(h01)))
                    if op_i == 15:
                        he = B.bool_rec(B.lam("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, B.app(tbl, v)), T)), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, F, b), T)), B.refl_f(B.bool_t(), T), B.refl_f(B.bool_t(), T), B.app(tbl, v)), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, T, b), T)), B.refl_f(B.bool_t(), T), B.refl_f(B.bool_t(), T), B.app(tbl, v)), B.app(tbl, u))
                        return pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), op, B.app(tbl, u), B.app(tbl, v)), T, B.app(tbl, B.nat_lit(1)), he, pr.sym(B.bool_t(), B.app(tbl, B.nat_lit(1)), T, B.snd(h01)))
                    if op_i == 12:
                        return B.bool_rec(B.lam("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, B.app(tbl, v)), a)), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, F, b), F)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), F), B.app(tbl, v)), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, T, b), T)), B.refl_f(B.bool_t(), T), B.refl_f(B.bool_t(), T), B.app(tbl, v)), B.app(tbl, u))
                    if op_i == 3:
                        return B.bool_rec(B.lam("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, B.app(tbl, v)), bool_not(a))), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, F, b), T)), B.refl_f(B.bool_t(), T), B.refl_f(B.bool_t(), T), B.app(tbl, v)), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, T, b), F)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), F), B.app(tbl, v)), B.app(tbl, u))
                    if op_i == 10:
                        return B.bool_rec(B.lam("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, B.app(tbl, v)), B.app(tbl, v))), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, F, b), b)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T), B.app(tbl, v)), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, T, b), b)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T), B.app(tbl, v)), B.app(tbl, u))
                    return B.bool_rec(B.lam("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, B.app(tbl, v)), bool_not(B.app(tbl, v)))), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, F, b), bool_not(b))), B.refl_f(B.bool_t(), T), B.refl_f(B.bool_t(), F), B.app(tbl, v)), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, T, b), bool_not(b))), B.refl_f(B.bool_t(), T), B.refl_f(B.bool_t(), F), B.app(tbl, v)), B.app(tbl, u))

                d_pf = B.pair(
                    self.deg_op_ty(op), B.nat_lit(idx_i),
                    B.pair(
                        B.sigma("rn", B.bool_t(), lambda rn: B.pis([("tbl", B.arrow(B.nat(), B.bool_t())), ("u", B.nat()), ("v", B.nat())], lambda tbl, u, v: B.arrow(and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, B.app(tbl, u), B.app(tbl, v)), B.app(B.const(rw.d_eval_wn), tbl, B.app(B.const(self.d_pick4), u, v, B.nat_lit(idx_i)), rn))))),
                        rn_e,
                        B.lams([("tbl", B.arrow(B.nat(), B.bool_t())), ("u", B.nat()), ("v", B.nat())], lambda tbl, u, v: B.lam("h01", and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), lambda h01: _pf(tbl, u, v, h01))),
                    ),
                )
                return lam_const(in_u2, inl_f(B.app(B.const(self.d_deg_op_ty), op), self.u2_nondeg_ty(op), d_pf))
            # Non-degenerate U2 op!
            bi_i = 0 if self._eval_op_int(op_i, 0, 0) == self._eval_op_int(op_i, 0, 1) else 1
            bj_i = 0 if self._eval_op_int(op_i, 0, 0) == self._eval_op_int(op_i, 1, 0) else 1
            c0_i = self._eval_op_int(op_i, bi_i, 0)
            assert c0_i == self._eval_op_int(op_i, 0, bj_i) and self._eval_op_int(op_i, 1 - bi_i, 1 - bj_i) == 1 - c0_i
            bi_e, bj_e, c0_e = self._b_lit(bi_i), self._b_lit(bj_i), self._b_lit(c0_i)
            p_row = B.lam("y", B.bool_t(), lambda y: B.bool_rec(B.lam("yv", B.bool_t(), lambda yv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bi_e, yv), c0_e)), B.refl_f(B.bool_t(), c0_e), B.refl_f(B.bool_t(), c0_e), y))
            p_col = B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, av, bj_e), c0_e)), B.refl_f(B.bool_t(), c0_e), B.refl_f(B.bool_t(), c0_e), a))
            p_opp = B.refl_f(B.bool_t(), self._b_lit(1 - c0_i))
            nd_pf = B.pair(
                self.u2_nondeg_ty(op), bi_e,
                B.pair(
                    B.sigma("bj", B.bool_t(), lambda bj: B.sigma("c0", B.bool_t(), lambda c0: and_f(and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bi_e, y), c0)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, bj), c0))), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bool_not(bi_e), bool_not(bj)), bool_not(c0))))),
                    bj_e,
                    B.pair(
                        B.sigma("c0", B.bool_t(), lambda c0: and_f(and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bi_e, y), c0)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, bj_e), c0))), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bool_not(bi_e), bool_not(bj_e)), bool_not(c0)))),
                        c0_e,
                        pair_f(and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bi_e, y), c0_e)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, bj_e), c0_e))), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bool_not(bi_e), bool_not(bj_e)), bool_not(c0_e)), pair_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bi_e, y), c0_e)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, bj_e), c0_e)), p_row, p_col), p_opp),
                    ),
                ),
            )
            return lam_const(in_u2, inr_f(B.app(B.const(self.d_deg_op_ty), op), self.u2_nondeg_ty(op), nd_pf))

        def _rec4(op_vars: List[Expr], bits: List[int]) -> Expr:
            idx = len(bits)
            if idx == 4:
                return _leaf(bits[0] | (bits[1] << 1) | (bits[2] << 2) | (bits[3] << 3))
            def _mot(v: Expr) -> Expr:
                arr = [self._b_lit(b) for b in bits] + [v] + op_vars[idx + 1 :]
                op_e = pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), arr[0], arr[1]), pair_f(B.bool_t(), B.bool_t(), arr[2], arr[3]))
                return B.arrow(B.app(B.const(cc.basis_u2_d), op_e), or_f(B.app(B.const(self.d_deg_op_ty), op_e), self.u2_nondeg_ty(op_e)))
            return B.bool_rec(B.lam("bv", B.bool_t(), _mot), _rec4(op_vars, bits + [0]), _rec4(op_vars, bits + [1]), op_vars[idx])

        return sb.add_import_def(
            B.pi("op", cc.op_b2_ty, lambda op: B.arrow(B.app(B.const(cc.basis_u2_d), op), or_f(B.app(B.const(self.d_deg_op_ty), op), self.u2_nondeg_ty(op)))),
            B.lam("op", cc.op_b2_ty, lambda op: _rec4([B.fst(B.fst(op)), B.snd(B.fst(op)), B.fst(B.snd(op)), B.snd(B.snd(op))], [])),
        )

    def _def_u2_pair_collides(self) -> ImportHandle:
        """If `op1` is non-degenerate `U2` (`u2_nondeg_ty op1`), then for ANY `op2 : OpB2`,
        `(op1, op2)` collides on two distinct inputs among `{(bi, F), (bi, T), (~bi, bj)}` by pigeonhole!"""
        sb, pr, cc = self.sb, self.pr, self.cc
        F, T = B.false_v(), B.true_v()

        d_coll_ty = sb.add_import_def(
            B.pis([("op1", cc.op_b2_ty), ("op2", cc.op_b2_ty)], lambda *_a: B.sort_f(0)),
            B.lams(
                [("op1", cc.op_b2_ty), ("op2", cc.op_b2_ty)],
                lambda op1, op2: B.sigma(
                    "a1", B.bool_t(),
                    lambda a1: B.sigma(
                        "b1", B.bool_t(),
                        lambda b1: B.sigma(
                            "a2", B.bool_t(),
                            lambda a2: B.sigma(
                                "b2", B.bool_t(),
                                lambda b2: and_f(
                                    not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                                    and_f(
                                        B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1, a1, b1), B.app(B.const(cc.eval_b2), op1, a2, b2)),
                                        B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op2, a1, b1), B.app(B.const(cc.eval_b2), op2, a2, b2)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.u2_pair_coll_ty = lambda op1, op2: B.app(B.const(d_coll_ty), op1, op2)

        self.d_bool_ne_not = sb.add_import_def(
            B.pi("b", B.bool_t(), lambda b: not_f(B.idf(B.bool_t(), b, bool_not(b)))),
            B.lam("b", B.bool_t(), lambda b: B.bool_rec(B.lam("u", B.bool_t(), lambda u: not_f(B.idf(B.bool_t(), u, bool_not(u)))), B.lam("h", B.idf(B.bool_t(), F, T), lambda h: pr.false_ne_true(h)), B.lam("h", B.idf(B.bool_t(), T, F), lambda h: pr.true_ne_false(h)), b)),
        )
        d_bool3_eq = sb.add_import_def(
            B.pis([("x", B.bool_t()), ("y", B.bool_t()), ("z", B.bool_t())], lambda x, y, z: or_f(B.idf(B.bool_t(), x, y), or_f(B.idf(B.bool_t(), x, z), B.idf(B.bool_t(), y, z)))),
            B.lams(
                [("x", B.bool_t()), ("y", B.bool_t()), ("z", B.bool_t())],
                lambda x, y, z: B.bool_rec(
                    B.lam("xv", B.bool_t(), lambda xv: or_f(B.idf(B.bool_t(), xv, y), or_f(B.idf(B.bool_t(), xv, z), B.idf(B.bool_t(), y, z)))),
                    B.bool_rec(
                        B.lam("yv", B.bool_t(), lambda yv: or_f(B.idf(B.bool_t(), F, yv), or_f(B.idf(B.bool_t(), F, z), B.idf(B.bool_t(), yv, z)))),
                        inl_f(B.idf(B.bool_t(), F, F), or_f(B.idf(B.bool_t(), F, z), B.idf(B.bool_t(), F, z)), B.refl_f(B.bool_t(), F)),
                        B.bool_rec(
                            B.lam("zv", B.bool_t(), lambda zv: or_f(B.idf(B.bool_t(), F, T), or_f(B.idf(B.bool_t(), F, zv), B.idf(B.bool_t(), T, zv)))),
                            inr_f(B.idf(B.bool_t(), F, T), or_f(B.idf(B.bool_t(), F, F), B.idf(B.bool_t(), T, F)), inl_f(B.idf(B.bool_t(), F, F), B.idf(B.bool_t(), T, F), B.refl_f(B.bool_t(), F))),
                            inr_f(B.idf(B.bool_t(), F, T), or_f(B.idf(B.bool_t(), F, T), B.idf(B.bool_t(), T, T)), inr_f(B.idf(B.bool_t(), F, T), B.idf(B.bool_t(), T, T), B.refl_f(B.bool_t(), T))),
                            z,
                        ),
                        y,
                    ),
                    B.bool_rec(
                        B.lam("yv", B.bool_t(), lambda yv: or_f(B.idf(B.bool_t(), T, yv), or_f(B.idf(B.bool_t(), T, z), B.idf(B.bool_t(), yv, z)))),
                        B.bool_rec(
                            B.lam("zv", B.bool_t(), lambda zv: or_f(B.idf(B.bool_t(), T, F), or_f(B.idf(B.bool_t(), T, zv), B.idf(B.bool_t(), F, zv)))),
                            inr_f(B.idf(B.bool_t(), T, F), or_f(B.idf(B.bool_t(), T, F), B.idf(B.bool_t(), F, F)), inr_f(B.idf(B.bool_t(), T, F), B.idf(B.bool_t(), F, F), B.refl_f(B.bool_t(), F))),
                            inr_f(B.idf(B.bool_t(), T, F), or_f(B.idf(B.bool_t(), T, T), B.idf(B.bool_t(), F, T)), inl_f(B.idf(B.bool_t(), T, T), B.idf(B.bool_t(), F, T), B.refl_f(B.bool_t(), T))),
                            z,
                        ),
                        inl_f(B.idf(B.bool_t(), T, T), or_f(B.idf(B.bool_t(), T, z), B.idf(B.bool_t(), T, z)), B.refl_f(B.bool_t(), T)),
                        y,
                    ),
                    x,
                ),
            ),
        )

        def _pack_coll(op1: Expr, op2: Expr, a1: Expr, b1: Expr, a2: Expr, b2: Expr, hne: Expr, he1: Expr, he2: Expr) -> Expr:
            g_ty = self.u2_pair_coll_ty(op1, op2)
            s_b2 = B.sigma("b2", B.bool_t(), lambda b2v: and_f(not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2v))), and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1, a1, b1), B.app(B.const(cc.eval_b2), op1, a2, b2v)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op2, a1, b1), B.app(B.const(cc.eval_b2), op2, a2, b2v)))))
            s_a2 = B.sigma("a2", B.bool_t(), lambda a2v: B.sigma("b2", B.bool_t(), lambda b2v: and_f(not_f(and_f(B.idf(B.bool_t(), a1, a2v), B.idf(B.bool_t(), b1, b2v))), and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1, a1, b1), B.app(B.const(cc.eval_b2), op1, a2v, b2v)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op2, a1, b1), B.app(B.const(cc.eval_b2), op2, a2v, b2v))))))
            s_b1 = B.sigma("b1", B.bool_t(), lambda b1v: B.sigma("a2", B.bool_t(), lambda a2v: B.sigma("b2", B.bool_t(), lambda b2v: and_f(not_f(and_f(B.idf(B.bool_t(), a1, a2v), B.idf(B.bool_t(), b1v, b2v))), and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1, a1, b1v), B.app(B.const(cc.eval_b2), op1, a2v, b2v)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op2, a1, b1v), B.app(B.const(cc.eval_b2), op2, a2v, b2v)))))))
            inner = pair_f(
                not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1, a1, b1), B.app(B.const(cc.eval_b2), op1, a2, b2)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op2, a1, b1), B.app(B.const(cc.eval_b2), op2, a2, b2))),
                hne,
                pair_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1, a1, b1), B.app(B.const(cc.eval_b2), op1, a2, b2)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op2, a1, b1), B.app(B.const(cc.eval_b2), op2, a2, b2)), he1, he2),
            )
            return B.pair(g_ty, a1, B.pair(s_b1, b1, B.pair(s_a2, a2, B.pair(s_b2, b2, inner))))

        return sb.add_import_def(
            B.pis([("op1", cc.op_b2_ty), ("op2", cc.op_b2_ty)], lambda op1, op2: B.arrow(self.u2_nondeg_ty(op1), self.u2_pair_coll_ty(op1, op2))),
            B.lams(
                [("op1", cc.op_b2_ty), ("op2", cc.op_b2_ty)],
                lambda op1, op2: B.lam(
                    "hnd", self.u2_nondeg_ty(op1),
                    lambda hnd: (
                        lambda bi, bj, c0, hrow, hcol: (
                            lambda v1, v2, v3: pr.or_elim(
                                B.idf(B.bool_t(), v1, v2),
                                or_f(B.idf(B.bool_t(), v1, v3), B.idf(B.bool_t(), v2, v3)),
                                self.u2_pair_coll_ty(op1, op2),
                                B.lam("h12", B.idf(B.bool_t(), v1, v2), lambda h12: _pack_coll(op1, op2, bi, F, bi, T, B.lam("h", and_f(B.idf(B.bool_t(), bi, bi), B.idf(B.bool_t(), F, T)), lambda h: pr.false_ne_true(B.snd(h))), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), op1, bi, F), c0, B.app(B.const(cc.eval_b2), op1, bi, T), B.app(hrow, F), pr.sym(B.bool_t(), B.app(B.const(cc.eval_b2), op1, bi, T), c0, B.app(hrow, T))), h12)),
                                B.lam(
                                    "hor", or_f(B.idf(B.bool_t(), v1, v3), B.idf(B.bool_t(), v2, v3)),
                                    lambda hor: pr.or_elim(
                                        B.idf(B.bool_t(), v1, v3), B.idf(B.bool_t(), v2, v3), self.u2_pair_coll_ty(op1, op2),
                                        B.lam("h13", B.idf(B.bool_t(), v1, v3), lambda h13: _pack_coll(op1, op2, bi, F, bool_not(bi), bj, B.lam("h", and_f(B.idf(B.bool_t(), bi, bool_not(bi)), B.idf(B.bool_t(), F, bj)), lambda h: B.app(B.const(self.d_bool_ne_not), bi, B.fst(h))), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), op1, bi, F), c0, B.app(B.const(cc.eval_b2), op1, bool_not(bi), bj), B.app(hrow, F), pr.sym(B.bool_t(), B.app(B.const(cc.eval_b2), op1, bool_not(bi), bj), c0, B.app(hcol, bool_not(bi)))), h13)),
                                        B.lam("h23", B.idf(B.bool_t(), v2, v3), lambda h23: _pack_coll(op1, op2, bi, T, bool_not(bi), bj, B.lam("h", and_f(B.idf(B.bool_t(), bi, bool_not(bi)), B.idf(B.bool_t(), T, bj)), lambda h: B.app(B.const(self.d_bool_ne_not), bi, B.fst(h))), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), op1, bi, T), c0, B.app(B.const(cc.eval_b2), op1, bool_not(bi), bj), B.app(hrow, T), pr.sym(B.bool_t(), B.app(B.const(cc.eval_b2), op1, bool_not(bi), bj), c0, B.app(hcol, bool_not(bi)))), h23)),
                                        hor,
                                    ),
                                ),
                                B.app(B.const(d_bool3_eq), v1, v2, v3),
                            )
                        )(B.app(B.const(cc.eval_b2), op2, bi, F), B.app(B.const(cc.eval_b2), op2, bi, T), B.app(B.const(cc.eval_b2), op2, bool_not(bi), bj))
                    )(B.fst(hnd), B.fst(B.snd(hnd)), B.fst(B.snd(B.snd(hnd))), B.fst(B.fst(B.snd(B.snd(B.snd(hnd))))), B.snd(B.fst(B.snd(B.snd(B.snd(hnd)))))),
                ),
            ),
        )

    def _def_u2_compose_split(self) -> ImportHandle:
        """For any two `U2` ops `op0, op1` and `ord : Bool`, `h(a, b) = op1(a, op0(a, b))` (if F) or `op1(op0(a, b), a)` (if T)
        either collapses `h(F, b) = h(T, b)` for some `b` OR equals `rn ^ a` for all `(a, b)`!"""
        sb, pr, cc = self.sb, self.pr, self.cc
        F, T = B.false_v(), B.true_v()

        self.d_comp_u2 = sb.add_import_def(
            B.pis([("op0", cc.op_b2_ty), ("op1", cc.op_b2_ty), ("ord", B.bool_t()), ("a", B.bool_t()), ("b", B.bool_t())], lambda *_a: B.bool_t()),
            B.lams(
                [("op0", cc.op_b2_ty), ("op1", cc.op_b2_ty), ("ord", B.bool_t()), ("a", B.bool_t()), ("b", B.bool_t())],
                lambda op0, op1, ord_b, a, b: bool_if(B.bool_t(), B.app(B.const(cc.eval_b2), op1, a, B.app(B.const(cc.eval_b2), op0, a, b)), B.app(B.const(cc.eval_b2), op1, B.app(B.const(cc.eval_b2), op0, a, b), a), ord_b),
            ),
        )
        d_res_ty = sb.add_import_def(
            B.pis([("op0", cc.op_b2_ty), ("op1", cc.op_b2_ty), ("ord", B.bool_t())], lambda *_a: B.sort_f(0)),
            B.lams(
                [("op0", cc.op_b2_ty), ("op1", cc.op_b2_ty), ("ord", B.bool_t())],
                lambda op0, op1, ord_b: or_f(
                    B.sigma("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(self.d_comp_u2), op0, op1, ord_b, F, b), B.app(B.const(self.d_comp_u2), op0, op1, ord_b, T, b))),
                    B.sigma("rn", B.bool_t(), lambda rn: B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(self.d_comp_u2), op0, op1, ord_b, a, b), bool_xor(rn, a)))),
                ),
            ),
        )
        self.u2_comp_res_ty = lambda op0, op1, ord_b: B.app(B.const(d_res_ty), op0, op1, ord_b)

        per_op0: List[ImportHandle] = []
        for op0_i in range(16):
            op0_e = self._op_lit(op0_i)
            def _leaf(op1_i: int, ord_i: int) -> Expr:
                op1_e = self._op_lit(op1_i)
                ord_e = self._b_lit(ord_i)
                g_ty = self.u2_comp_res_ty(op0_e, op1_e, ord_e)
                hyp = and_f(B.app(B.const(cc.basis_u2_d), op0_e), B.app(B.const(cc.basis_u2_d), op1_e))
                if op0_i == 6:
                    return B.lam("hh", hyp, lambda hh: exfalso_f(g_ty, B.app(B.fst(B.fst(hh)), B.refl_f(cc.op_b2_ty, cc.op_xor))))
                if op0_i == 9:
                    return B.lam("hh", hyp, lambda hh: exfalso_f(g_ty, B.app(B.snd(B.fst(hh)), B.refl_f(cc.op_b2_ty, cc.op_xnor))))
                if op1_i == 6:
                    return B.lam("hh", hyp, lambda hh: exfalso_f(g_ty, B.app(B.fst(B.snd(hh)), B.refl_f(cc.op_b2_ty, cc.op_xor))))
                if op1_i == 9:
                    return B.lam("hh", hyp, lambda hh: exfalso_f(g_ty, B.app(B.snd(B.snd(hh)), B.refl_f(cc.op_b2_ty, cc.op_xnor))))
                def _evc(a: int, b: int) -> int:
                    g = self._eval_op_int(op0_i, a, b)
                    return self._eval_op_int(op1_i, a, g) if ord_i == 0 else self._eval_op_int(op1_i, g, a)
                t_l = B.sigma("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(self.d_comp_u2), op0_e, op1_e, ord_e, F, b), B.app(B.const(self.d_comp_u2), op0_e, op1_e, ord_e, T, b)))
                t_r = B.sigma("rn", B.bool_t(), lambda rn: B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(self.d_comp_u2), op0_e, op1_e, ord_e, a, b), bool_xor(rn, a))))
                for bi in (0, 1):
                    if _evc(0, bi) == _evc(1, bi):
                        v = self._b_lit(_evc(0, bi))
                        return lam_const(hyp, inl_f(t_l, t_r, B.pair(t_l, self._b_lit(bi), B.refl_f(B.bool_t(), v))))
                rn_i = _evc(0, 0)
                assert all(_evc(a, b) == (rn_i ^ a) for a in (0, 1) for b in (0, 1))
                rn_e = self._b_lit(rn_i)
                pf_ab = B.lams(
                    [("a", B.bool_t()), ("b", B.bool_t())],
                    lambda a, b: B.bool_rec(
                        B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), B.app(B.const(self.d_comp_u2), op0_e, op1_e, ord_e, av, b), bool_xor(rn_e, av))),
                        B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(self.d_comp_u2), op0_e, op1_e, ord_e, F, bv), self._b_lit(rn_i))), B.refl_f(B.bool_t(), self._b_lit(rn_i)), B.refl_f(B.bool_t(), self._b_lit(rn_i)), b),
                        B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(self.d_comp_u2), op0_e, op1_e, ord_e, T, bv), self._b_lit(1 - rn_i))), B.refl_f(B.bool_t(), self._b_lit(1 - rn_i)), B.refl_f(B.bool_t(), self._b_lit(1 - rn_i)), b),
                        a,
                    ),
                )
                return lam_const(hyp, inr_f(t_l, t_r, B.pair(t_r, rn_e, pf_ab)))

            def _rec1(op1_vars: List[Expr], ord_b: Expr, bits: List[int]) -> Expr:
                idx = len(bits)
                if idx == 4:
                    o1_i = bits[0] | (bits[1] << 1) | (bits[2] << 2) | (bits[3] << 3)
                    o1_e = self._op_lit(o1_i)
                    return B.bool_rec(B.lam("ov", B.bool_t(), lambda ov: B.arrow(and_f(B.app(B.const(cc.basis_u2_d), op0_e), B.app(B.const(cc.basis_u2_d), o1_e)), self.u2_comp_res_ty(op0_e, o1_e, ov))), _leaf(o1_i, 0), _leaf(o1_i, 1), ord_b)
                def _mot(v: Expr) -> Expr:
                    arr = [self._b_lit(b) for b in bits] + [v] + op1_vars[idx + 1 :]
                    o1 = pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), arr[0], arr[1]), pair_f(B.bool_t(), B.bool_t(), arr[2], arr[3]))
                    return B.arrow(and_f(B.app(B.const(cc.basis_u2_d), op0_e), B.app(B.const(cc.basis_u2_d), o1)), self.u2_comp_res_ty(op0_e, o1, ord_b))
                return B.bool_rec(B.lam("bv", B.bool_t(), _mot), _rec1(op1_vars, ord_b, bits + [0]), _rec1(op1_vars, ord_b, bits + [1]), op1_vars[idx])

            per_op0.append(
                sb.add_import_def(
                    B.pis([("op1", cc.op_b2_ty), ("ord", B.bool_t())], lambda op1, ord_b: B.arrow(and_f(B.app(B.const(cc.basis_u2_d), op0_e), B.app(B.const(cc.basis_u2_d), op1)), self.u2_comp_res_ty(op0_e, op1, ord_b))),
                    B.lams([("op1", cc.op_b2_ty), ("ord", B.bool_t())], lambda op1, ord_b: _rec1([B.fst(B.fst(op1)), B.snd(B.fst(op1)), B.fst(B.snd(op1)), B.snd(B.snd(op1))], ord_b, [])),
                )
            )

        def _rec0(op0_vars: List[Expr], op1: Expr, ord_b: Expr, bits: List[int]) -> Expr:
            idx = len(bits)
            if idx == 4:
                return B.app(B.const(per_op0[bits[0] | (bits[1] << 1) | (bits[2] << 2) | (bits[3] << 3)]), op1, ord_b)
            def _mot(v: Expr) -> Expr:
                arr = [self._b_lit(b) for b in bits] + [v] + op0_vars[idx + 1 :]
                o0 = pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), arr[0], arr[1]), pair_f(B.bool_t(), B.bool_t(), arr[2], arr[3]))
                return B.arrow(and_f(B.app(B.const(cc.basis_u2_d), o0), B.app(B.const(cc.basis_u2_d), op1)), self.u2_comp_res_ty(o0, op1, ord_b))
            return B.bool_rec(B.lam("bv", B.bool_t(), _mot), _rec0(op0_vars, op1, ord_b, bits + [0]), _rec0(op0_vars, op1, ord_b, bits + [1]), op0_vars[idx])

        return sb.add_import_def(
            B.pis([("op0", cc.op_b2_ty), ("op1", cc.op_b2_ty), ("ord", B.bool_t())], lambda op0, op1, ord_b: B.arrow(and_f(B.app(B.const(cc.basis_u2_d), op0), B.app(B.const(cc.basis_u2_d), op1)), self.u2_comp_res_ty(op0, op1, ord_b))),
            B.lams([("op0", cc.op_b2_ty), ("op1", cc.op_b2_ty), ("ord", B.bool_t())], lambda op0, op1, ord_b: _rec0([B.fst(B.fst(op0)), B.snd(B.fst(op0)), B.fst(B.snd(op0)), B.snd(B.snd(op0))], op1, ord_b, [])),
        )


# ---------------------------------------------------------------------------
# Part 2: Exact Fanout-2 Potential `F_ge2(n, s, gates)` & Wire-Count Lemmas
# ---------------------------------------------------------------------------

class Fge2Core:
    """Exact pure-`Nat` wire-reader counts `wcnt` and fanout >= 2 potential `F_ge2(n, s, gates)`."""

    def __init__(self, hm: H2MixedCore) -> None:
        self.hm = hm
        self.sb = hm.sb
        self.pr = hm.pr
        self.cc = hm.cc
        self.ge = hm.ge
        self.rw = hm.rw
        sb, pr, cc, ge, rw = self.sb, self.pr, self.cc, self.ge, self.rw
        F, T = B.false_v(), B.true_v()

        # Reusable `del_wire_spec` (exact same arena-safe abstraction as `b2_affdisp_3n.py`!)
        self.d_del_wires_at = sb.add_import_def(
            B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty)], lambda *_a: B.sort_f(0)),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty)],
                lambda tw, rw_w, rn, g_old, g_new: and_f(
                    B.idf(B.nat(), B.fst(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old))))),
                    B.idf(B.nat(), B.snd(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old))))),
                ),
            ),
        )
        self.del_wires_at = lambda tw, rw_w, rn, g_old, g_new: B.app(B.const(self.d_del_wires_at), tw, rw_w, rn, g_old, g_new)

        self.d_del_wire_spec = sb.add_import_def(
            B.pis([("n", B.nat()), ("gates", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("gates2", rw.gates_ty)], lambda *_a: B.sort_f(0)),
            B.lams(
                [("n", B.nat()), ("gates", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("gates2", rw.gates_ty)],
                lambda n, gates, k, rw_w, rn, gates2: and_f(
                    B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, k), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(gates, j), B.app(gates2, j)))),
                    B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_le(k, j), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j)))),
                ),
            ),
        )
        self.del_wire_spec = lambda n, gates, k, rw_w, rn, gates2: B.app(B.const(self.d_del_wire_spec), n, gates, k, rw_w, rn, gates2)

        # Decidable `reads_b`, `wcnt`, `has_fo2`, `fge2`
        self.d_reads_b = sb.add_import_def(
            B.pis([("g", cc.gate_ty), ("w", B.nat())], lambda *_a: B.bool_t()),
            B.lams([("g", cc.gate_ty), ("w", B.nat())], lambda g, w: bool_or(pr.eq_b(B.fst(B.snd(g)), w), pr.eq_b(B.snd(B.snd(g)), w))),
        )
        self.reads_b = lambda g, w: B.app(B.const(self.d_reads_b), g, w)
        self.reads_w = lambda g, w: or_f(B.idf(B.nat(), B.fst(B.snd(g)), w), B.idf(B.nat(), B.snd(B.snd(g)), w))

        self.d_wcnt = sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat())], lambda *_a: B.nat()),
            B.lams(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat())],
                lambda gates, s, w: B.nat_rec(
                    lam_const(B.nat(), B.nat()), B.zero(),
                    B.lam("j", B.nat(), lambda j: B.lam("acc", B.nat(), lambda acc: pr.add(acc, bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, j), w))))),
                    s,
                ),
            ),
        )
        self.wcnt = lambda gates, s, w: B.app(B.const(self.d_wcnt), gates, s, w)

        self.d_has_fo2 = sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat())], lambda *_a: B.bool_t()),
            B.lams([("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat())], lambda gates, s, w: ge.lt_b(B.nat_lit(1), self.wcnt(gates, s, w))),
        )
        self.has_fo2 = lambda gates, s, w: B.app(B.const(self.d_has_fo2), gates, s, w)

        self.d_fge2 = sb.add_import_def(
            B.pis([("n", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty)], lambda *_a: B.nat()),
            B.lams(
                [("n", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty)],
                lambda n, s, gates: B.nat_rec(
                    lam_const(B.nat(), B.nat()), B.zero(),
                    B.lam("r", B.nat(), lambda r: B.lam("acc", B.nat(), lambda acc: pr.add(acc, bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(gates, s, pr.add(B.nat_lit(2), r)))))),
                    n,
                ),
            ),
        )
        self.fge2 = lambda n, s, gates: B.app(B.const(self.d_fge2), n, s, gates)

        # Tiny Bool/Nat helper lemmas
        self.d_bool_ind_le1 = sb.add_import_def(
            B.pi("b", B.bool_t(), lambda b: pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), b), B.nat_lit(1))),
            B.lam("b", B.bool_t(), lambda b: B.bool_rec(B.lam("u", B.bool_t(), lambda u: pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), u), B.nat_lit(1))), pr.nat_le_const(0, 1), pr.nat_le_const(1, 1), b)),
        )
        self.d_bool_ind_mono = sb.add_import_def(
            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.arrow(B.arrow(B.idf(B.bool_t(), a, T), B.idf(B.bool_t(), b, T)), pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), a), bool_if(B.nat(), B.zero(), B.nat_lit(1), b)))),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.bool_rec(
                    B.lam("av", B.bool_t(), lambda av: B.arrow(B.arrow(B.idf(B.bool_t(), av, T), B.idf(B.bool_t(), b, T)), pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), av), bool_if(B.nat(), B.zero(), B.nat_lit(1), b)))),
                    lam_const(B.arrow(B.idf(B.bool_t(), F, T), B.idf(B.bool_t(), b, T)), B.pair(pr.nat_le(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), b)), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), B.refl_f(B.nat(), bool_if(B.nat(), B.zero(), B.nat_lit(1), b)))),
                    B.lam("h", B.arrow(B.idf(B.bool_t(), T, T), B.idf(B.bool_t(), b, T)), lambda h: pr.transport(B.bool_t(), B.lam("u", B.bool_t(), lambda u: pr.nat_le(B.nat_lit(1), bool_if(B.nat(), B.zero(), B.nat_lit(1), u))), T, b, pr.sym(B.bool_t(), b, T, B.app(h, B.refl_f(B.bool_t(), T))), pr.nat_le_const(1, 1))),
                    a,
                ),
            ),
        )
        self.d_lt_b_true = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(pr.nat_lt(a, b), B.idf(B.bool_t(), ge.lt_b(a, b), T))),
            B.lams(
                [("a", B.nat()), ("b", B.nat())],
                lambda a, b: B.lam(
                    "hlt", pr.nat_lt(a, b),
                    lambda hlt: pr.bool_cases_eq(
                        ge.lt_b(a, b), B.idf(B.bool_t(), ge.lt_b(a, b), T),
                        lambda hf: exfalso_f(B.idf(B.bool_t(), ge.lt_b(a, b), T), B.app(B.const(ge.d_lt_ne), a, a, B.app(B.const(pr.nat_le_trans_d), B.succ(a), b, a, hlt, B.app(B.const(ge.d_lt_b_false_le), a, b, hf)), B.refl_f(B.nat(), a))),
                        lambda ht: ht,
                    ),
                ),
            ),
        )
        self.d_has_fo2_mono = sb.add_import_def(
            B.pis([("x", B.nat()), ("y", B.nat())], lambda x, y: B.arrow(pr.nat_le(x, y), B.arrow(B.idf(B.bool_t(), ge.lt_b(B.nat_lit(1), x), T), B.idf(B.bool_t(), ge.lt_b(B.nat_lit(1), y), T)))),
            B.lams([("x", B.nat()), ("y", B.nat())], lambda x, y: B.lam("hle", pr.nat_le(x, y), lambda hle: B.lam("ht", B.idf(B.bool_t(), ge.lt_b(B.nat_lit(1), x), T), lambda ht: B.app(B.const(self.d_lt_b_true), B.nat_lit(1), y, B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), x, y, B.app(B.const(ge.d_lt_b_sound), B.nat_lit(1), x, ht), hle))))),
        )
        # (1) `F_ge2 n s gates <= n`
        self.d_fge2_le_n = sb.add_import_def(
            B.pis([("n", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty)], lambda n, s, gates: pr.nat_le(self.fge2(n, s, gates), n)),
            B.lams(
                [("n", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty)],
                lambda n, s, gates: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: pr.nat_le(self.fge2(nv, s, gates), nv)),
                    pr.nat_le_const(0, 0),
                    B.lam("r", B.nat(), lambda r: B.lam("ih", pr.nat_le(self.fge2(r, s, gates), r), lambda ih: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(self.fge2(r, s, gates), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(gates, s, pr.add(B.nat_lit(2), r)))), u)), pr.add(r, B.nat_lit(1)), B.succ(r), pr.trans(B.nat(), pr.add(r, B.nat_lit(1)), B.succ(pr.add(r, B.zero())), B.succ(r), B.app(B.const(rw.d_add_succ_r), r, B.zero()), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(r, B.zero()), r, B.app(B.const(rw.d_add_zero_r), r))), B.app(B.const(pr.nat_le_mono_add_d), self.fge2(r, s, gates), r, bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(gates, s, pr.add(B.nat_lit(2), r))), B.nat_lit(1), ih, B.app(B.const(self.d_bool_ind_le1), self.has_fo2(gates, s, pr.add(B.nat_lit(2), r))))))),
                    n,
                ),
            ),
        )

        # (2) `reads_b` <-> `reads_w` equivalence
        self.d_reads_b_true = sb.add_import_def(
            B.pis([("g", cc.gate_ty), ("w", B.nat())], lambda g, w: B.arrow(self.reads_w(g, w), B.idf(B.bool_t(), self.reads_b(g, w), T))),
            B.lams(
                [("g", cc.gate_ty), ("w", B.nat())],
                lambda g, w: B.lam(
                    "hr", self.reads_w(g, w),
                    lambda hr: pr.or_elim(
                        B.idf(B.nat(), B.fst(B.snd(g)), w), B.idf(B.nat(), B.snd(B.snd(g)), w), B.idf(B.bool_t(), self.reads_b(g, w), T),
                        B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g)), w), lambda hu: pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_or(c, pr.eq_b(B.snd(B.snd(g)), w))), pr.eq_b(B.fst(B.snd(g)), w), T, pr.trans(B.bool_t(), pr.eq_b(B.fst(B.snd(g)), w), pr.eq_b(w, w), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: pr.eq_b(u, w)), B.fst(B.snd(g)), w, hu), B.app(B.const(pr.nat_eq_b_refl_d), w)))),
                        B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g)), w), lambda hv: pr.trans(B.bool_t(), bool_or(pr.eq_b(B.fst(B.snd(g)), w), pr.eq_b(B.snd(B.snd(g)), w)), bool_or(pr.eq_b(B.fst(B.snd(g)), w), T), T, pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_or(pr.eq_b(B.fst(B.snd(g)), w), c)), pr.eq_b(B.snd(B.snd(g)), w), T, pr.trans(B.bool_t(), pr.eq_b(B.snd(B.snd(g)), w), pr.eq_b(w, w), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: pr.eq_b(u, w)), B.snd(B.snd(g)), w, hv), B.app(B.const(pr.nat_eq_b_refl_d), w))), B.bool_rec(B.lam("a", B.bool_t(), lambda a: B.idf(B.bool_t(), bool_or(a, T), T)), B.refl_f(B.bool_t(), T), B.refl_f(B.bool_t(), T), pr.eq_b(B.fst(B.snd(g)), w)))),
                        hr,
                    ),
                ),
            ),
        )
        self.d_reads_b_sound = sb.add_import_def(
            B.pis([("g", cc.gate_ty), ("w", B.nat())], lambda g, w: B.arrow(B.idf(B.bool_t(), self.reads_b(g, w), T), self.reads_w(g, w))),
            B.lams(
                [("g", cc.gate_ty), ("w", B.nat())],
                lambda g, w: B.lam(
                    "hb", B.idf(B.bool_t(), self.reads_b(g, w), T),
                    lambda hb: pr.bool_cases_eq(
                        pr.eq_b(B.fst(B.snd(g)), w), self.reads_w(g, w),
                        lambda hf: inr_f(B.idf(B.nat(), B.fst(B.snd(g)), w), B.idf(B.nat(), B.snd(B.snd(g)), w), B.app(B.const(pr.nat_eq_b_sound_d), B.snd(B.snd(g)), w, pr.trans(B.bool_t(), pr.eq_b(B.snd(B.snd(g)), w), bool_or(pr.eq_b(B.fst(B.snd(g)), w), pr.eq_b(B.snd(B.snd(g)), w)), T, pr.sym(B.bool_t(), bool_or(pr.eq_b(B.fst(B.snd(g)), w), pr.eq_b(B.snd(B.snd(g)), w)), pr.eq_b(B.snd(B.snd(g)), w), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_or(c, pr.eq_b(B.snd(B.snd(g)), w))), pr.eq_b(B.fst(B.snd(g)), w), F, hf)), hb))),
                        lambda ht: inl_f(B.idf(B.nat(), B.fst(B.snd(g)), w), B.idf(B.nat(), B.snd(B.snd(g)), w), B.app(B.const(pr.nat_eq_b_sound_d), B.fst(B.snd(g)), w, ht)),
                    ),
                ),
            ),
        )

        # (3) Pointwise `F_ge2` monotonicity lemmas: `+0`, `+1` (one exception `w_exc`), `-1` (strict drop at `q`)!
        self.d_fge2_mono = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda n, s1, s2, g1, g2: B.arrow(
                    B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, n), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))),
                    pr.nat_le(self.fge2(n, s2, g2), self.fge2(n, s1, g1)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda n, s1, s2, g1, g2: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.arrow(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, nv), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), pr.nat_le(self.fge2(nv, s2, g2), self.fge2(nv, s1, g1)))),
                    lam_const(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, B.zero()), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), pr.nat_le_const(0, 0)),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, k), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), pr.nat_le(self.fge2(k, s2, g2), self.fge2(k, s1, g1))),
                            lambda ih: B.lam(
                                "hpw", B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, B.succ(k)), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))),
                                lambda hpw: B.app(
                                    B.const(pr.nat_le_mono_add_d),
                                    self.fge2(k, s2, g2), self.fge2(k, s1, g1),
                                    bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), k))),
                                    bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), k))),
                                    B.app(ih, B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, k), lambda hr: B.app(hpw, r, B.app(B.const(pr.nat_le_succ_r_d), B.succ(r), k, hr))))),
                                    B.app(B.const(self.d_bool_ind_mono), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), k)), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), k)), B.app(B.const(self.d_has_fo2_mono), self.wcnt(g2, s2, pr.add(B.nat_lit(2), k)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), k)), B.app(hpw, k, B.app(B.const(pr.nat_le_refl_d), B.succ(k))))),
                                ),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )
        # `add (add a b) c = add (add a c) b` tiny helper
        self.d_add_rswap = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat()), ("c", B.nat())], lambda a, b, c: B.idf(B.nat(), pr.add(pr.add(a, b), c), pr.add(pr.add(a, c), b))),
            B.lams(
                [("a", B.nat()), ("b", B.nat()), ("c", B.nat())],
                lambda a, b, c: pr.trans(
                    B.nat(), pr.add(pr.add(a, b), c), pr.add(a, pr.add(b, c)), pr.add(pr.add(a, c), b),
                    B.app(B.const(pr.nat_add_assoc), a, b, c),
                    pr.trans(B.nat(), pr.add(a, pr.add(b, c)), pr.add(a, pr.add(c, b)), pr.add(pr.add(a, c), b), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(a, u)), pr.add(b, c), pr.add(c, b), B.app(B.const(pr.nat_add_comm), b, c)), pr.sym(B.nat(), pr.add(pr.add(a, c), b), pr.add(a, pr.add(c, b)), B.app(B.const(pr.nat_add_assoc), a, c, b))),
                ),
            ),
        )
        self.d_fge2_mono_exc1 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("w_exc", B.nat())],
                lambda n, s1, s2, g1, g2, w_exc: B.arrow(
                    B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, n), B.arrow(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), w_exc)), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r)))))),
                    pr.nat_le(self.fge2(n, s2, g2), pr.add(self.fge2(n, s1, g1), B.nat_lit(1))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("w_exc", B.nat())],
                lambda n, s1, s2, g1, g2, w_exc: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.arrow(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, nv), B.arrow(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), w_exc)), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r)))))), pr.nat_le(self.fge2(nv, s2, g2), pr.add(self.fge2(nv, s1, g1), B.nat_lit(1))))),
                    lam_const(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, B.zero()), B.arrow(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), w_exc)), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r)))))), pr.nat_le_const(0, 1)),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, k), B.arrow(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), w_exc)), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r)))))), pr.nat_le(self.fge2(k, s2, g2), pr.add(self.fge2(k, s1, g1), B.nat_lit(1)))),
                            lambda ih: B.lam(
                                "hpw", B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, B.succ(k)), B.arrow(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), w_exc)), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r)))))),
                                lambda hpw: (
                                    lambda wk, b2k, b1k: pr.or_elim(
                                        B.idf(B.nat(), wk, w_exc), not_f(B.idf(B.nat(), wk, w_exc)),
                                        pr.nat_le(pr.add(self.fge2(k, s2, g2), b2k), pr.add(pr.add(self.fge2(k, s1, g1), b1k), B.nat_lit(1))),
                                        # `2 + k == w_exc`: then ALL `r < k` have `2 + r != w_exc`, so `fge2 k g2 <= fge2 k g1`, and `b2k <= 1 <= b1k + 1`!
                                        B.lam(
                                            "heq", B.idf(B.nat(), wk, w_exc),
                                            lambda heq: pr.transport(
                                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(self.fge2(k, s2, g2), b2k), u)),
                                                pr.add(self.fge2(k, s1, g1), pr.add(b1k, B.nat_lit(1))), pr.add(pr.add(self.fge2(k, s1, g1), b1k), B.nat_lit(1)),
                                                pr.sym(B.nat(), pr.add(pr.add(self.fge2(k, s1, g1), b1k), B.nat_lit(1)), pr.add(self.fge2(k, s1, g1), pr.add(b1k, B.nat_lit(1))), B.app(B.const(pr.nat_add_assoc), self.fge2(k, s1, g1), b1k, B.nat_lit(1))),
                                                B.app(
                                                    B.const(pr.nat_le_mono_add_d), self.fge2(k, s2, g2), self.fge2(k, s1, g1), b2k, pr.add(b1k, B.nat_lit(1)),
                                                    B.app(B.const(self.d_fge2_mono), k, s1, s2, g1, g2, B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, k), lambda hr: B.app(hpw, r, B.app(B.const(pr.nat_le_succ_r_d), B.succ(r), k, hr), B.lam("hre", B.idf(B.nat(), pr.add(B.nat_lit(2), r), w_exc), lambda hre: B.app(B.const(ge.d_lt_ne), r, k, hr, B.app(B.const(pr.nat_succ_inj), r, k, B.app(B.const(pr.nat_succ_inj), B.succ(r), B.succ(k), pr.trans(B.nat(), pr.add(B.nat_lit(2), r), w_exc, wk, hre, pr.sym(B.nat(), wk, w_exc, heq)))))))))),
                                                    B.app(B.const(pr.nat_le_trans_d), b2k, B.nat_lit(1), pr.add(b1k, B.nat_lit(1)), B.app(B.const(self.d_bool_ind_le1), self.has_fo2(g2, s2, wk)), B.pair(pr.nat_le(B.nat_lit(1), pr.add(b1k, B.nat_lit(1))), b1k, B.app(B.const(pr.nat_add_comm), B.nat_lit(1), b1k))),
                                                ),
                                            ),
                                        ),
                                        # `2 + k != w_exc`: use `ih` (`fge2 k g2 <= fge2 k g1 + 1`) + `b2k <= b1k`!
                                        B.lam(
                                            "hne", not_f(B.idf(B.nat(), wk, w_exc)),
                                            lambda hne: pr.transport(
                                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(self.fge2(k, s2, g2), b2k), u)),
                                                pr.add(pr.add(self.fge2(k, s1, g1), B.nat_lit(1)), b1k), pr.add(pr.add(self.fge2(k, s1, g1), b1k), B.nat_lit(1)),
                                                B.app(B.const(self.d_add_rswap), self.fge2(k, s1, g1), B.nat_lit(1), b1k),
                                                B.app(
                                                    B.const(pr.nat_le_mono_add_d), self.fge2(k, s2, g2), pr.add(self.fge2(k, s1, g1), B.nat_lit(1)), b2k, b1k,
                                                    B.app(ih, B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, k), lambda hr: B.app(hpw, r, B.app(B.const(pr.nat_le_succ_r_d), B.succ(r), k, hr))))),
                                                    B.app(B.const(self.d_bool_ind_mono), self.has_fo2(g2, s2, wk), self.has_fo2(g1, s1, wk), B.app(B.const(self.d_has_fo2_mono), self.wcnt(g2, s2, wk), self.wcnt(g1, s1, wk), B.app(hpw, k, B.app(B.const(pr.nat_le_refl_d), B.succ(k)), hne))),
                                                ),
                                            ),
                                        ),
                                        B.app(B.const(pr.nat_eq_dec_d), wk, w_exc),
                                    )
                                )(pr.add(B.nat_lit(2), k), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), k))), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), k)))),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )
        self.d_fge2_drop1 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("q", B.nat())],
                lambda n, s1, s2, g1, g2, q: B.arrow(
                    and_f(pr.nat_lt(q, n), and_f(B.idf(B.bool_t(), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F))),
                    B.arrow(
                        B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, n), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))),
                        pr.nat_le(pr.add(self.fge2(n, s2, g2), B.nat_lit(1)), self.fge2(n, s1, g1)),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("q", B.nat())],
                lambda n, s1, s2, g1, g2, q: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.arrow(and_f(pr.nat_lt(q, nv), and_f(B.idf(B.bool_t(), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F))), B.arrow(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, nv), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), pr.nat_le(pr.add(self.fge2(nv, s2, g2), B.nat_lit(1)), self.fge2(nv, s1, g1))))),
                    B.lam("hq", and_f(pr.nat_lt(q, B.zero()), and_f(B.idf(B.bool_t(), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F))), lambda hq: lam_const(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, B.zero()), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), exfalso_f(pr.nat_le(B.nat_lit(1), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), q, B.fst(hq))))),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(and_f(pr.nat_lt(q, k), and_f(B.idf(B.bool_t(), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F))), B.arrow(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, k), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), pr.nat_le(pr.add(self.fge2(k, s2, g2), B.nat_lit(1)), self.fge2(k, s1, g1)))),
                            lambda ih: B.lam(
                                "hq", and_f(pr.nat_lt(q, B.succ(k)), and_f(B.idf(B.bool_t(), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F))),
                                lambda hq: B.lam(
                                    "hpw", B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, B.succ(k)), pr.nat_le(self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))),
                                    lambda hpw: (
                                        lambda wk, b2k, b1k: pr.or_elim(
                                            B.idf(B.nat(), q, k), not_f(B.idf(B.nat(), q, k)),
                                            pr.nat_le(pr.add(pr.add(self.fge2(k, s2, g2), b2k), B.nat_lit(1)), pr.add(self.fge2(k, s1, g1), b1k)),
                                            # `q == k`: `b2k = 0`, `b1k = 1`, `fge2 k g2 <= fge2 k g1` -> `(f2 + 0) + 1 <= f1 + 1`!
                                            B.lam(
                                                "heq", B.idf(B.nat(), q, k),
                                                lambda heq: pr.transport(
                                                    B.bool_t(), B.lam("u", B.bool_t(), lambda u: pr.nat_le(pr.add(pr.add(self.fge2(k, s2, g2), bool_if(B.nat(), B.zero(), B.nat_lit(1), u)), B.nat_lit(1)), pr.add(self.fge2(k, s1, g1), b1k))),
                                                    F, self.has_fo2(g2, s2, wk),
                                                    pr.sym(B.bool_t(), self.has_fo2(g2, s2, wk), F, pr.trans(B.bool_t(), self.has_fo2(g2, s2, wk), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F, pr.cong(B.nat(), B.bool_t(), B.lam("v", B.nat(), lambda v: self.has_fo2(g2, s2, pr.add(B.nat_lit(2), v))), k, q, pr.sym(B.nat(), q, k, heq)), B.snd(B.snd(hq)))),
                                                    pr.transport(
                                                        B.bool_t(), B.lam("u", B.bool_t(), lambda u: pr.nat_le(pr.add(pr.add(self.fge2(k, s2, g2), B.zero()), B.nat_lit(1)), pr.add(self.fge2(k, s1, g1), bool_if(B.nat(), B.zero(), B.nat_lit(1), u)))),
                                                        T, self.has_fo2(g1, s1, wk),
                                                        pr.sym(B.bool_t(), self.has_fo2(g1, s1, wk), T, pr.trans(B.bool_t(), self.has_fo2(g1, s1, wk), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T, pr.cong(B.nat(), B.bool_t(), B.lam("v", B.nat(), lambda v: self.has_fo2(g1, s1, pr.add(B.nat_lit(2), v))), k, q, pr.sym(B.nat(), q, k, heq)), B.fst(B.snd(hq)))),
                                                        pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(u, B.nat_lit(1)), pr.add(self.fge2(k, s1, g1), B.nat_lit(1)))), self.fge2(k, s2, g2), pr.add(self.fge2(k, s2, g2), B.zero()), pr.sym(B.nat(), pr.add(self.fge2(k, s2, g2), B.zero()), self.fge2(k, s2, g2), B.app(B.const(rw.d_add_zero_r), self.fge2(k, s2, g2))), B.app(B.const(pr.nat_le_mono_add_d), self.fge2(k, s2, g2), self.fge2(k, s1, g1), B.nat_lit(1), B.nat_lit(1), B.app(B.const(self.d_fge2_mono), k, s1, s2, g1, g2, B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, k), lambda hr: B.app(hpw, r, B.app(B.const(pr.nat_le_succ_r_d), B.succ(r), k, hr))))), pr.nat_le_const(1, 1))),
                                                    ),
                                                ),
                                            ),
                                            # `q != k`: `q < k`, use `ih` + `b2k <= b1k`!
                                            B.lam(
                                                "hne", not_f(B.idf(B.nat(), q, k)),
                                                lambda hne: pr.transport(
                                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(self.fge2(k, s1, g1), b1k))),
                                                    pr.add(pr.add(self.fge2(k, s2, g2), B.nat_lit(1)), b2k), pr.add(pr.add(self.fge2(k, s2, g2), b2k), B.nat_lit(1)),
                                                    B.app(B.const(self.d_add_rswap), self.fge2(k, s2, g2), B.nat_lit(1), b2k),
                                                    B.app(
                                                        B.const(pr.nat_le_mono_add_d), pr.add(self.fge2(k, s2, g2), B.nat_lit(1)), self.fge2(k, s1, g1), b2k, b1k,
                                                        B.app(ih, pair_f(pr.nat_lt(q, k), and_f(B.idf(B.bool_t(), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F)), B.app(B.const(rw.d_lt_of_lt_succ_ne), q, k, B.fst(hq), B.app(B.const(rw.d_eq_b_false_of_ne), q, k, hne)), B.snd(hq)), B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, k), lambda hr: B.app(hpw, r, B.app(B.const(pr.nat_le_succ_r_d), B.succ(r), k, hr))))),
                                                        B.app(B.const(self.d_bool_ind_mono), self.has_fo2(g2, s2, wk), self.has_fo2(g1, s1, wk), B.app(B.const(self.d_has_fo2_mono), self.wcnt(g2, s2, wk), self.wcnt(g1, s1, wk), B.app(hpw, k, B.app(B.const(pr.nat_le_refl_d), B.succ(k))))),
                                                    ),
                                                ),
                                            ),
                                            B.app(B.const(pr.nat_eq_dec_d), q, k),
                                        )
                                    )(pr.add(B.nat_lit(2), k), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), k))), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), k)))),
                                ),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )

        # (4) `wcnt` under `sub_gates` (exact equality on shifted wires!) and `F_ge2` drop by 1 under `sub_gates`!
        self._init_sub_and_del_wcnt()

    def _init_sub_and_del_wcnt(self) -> None:
        sb, pr, cc, ge, rw = self.sb, self.pr, self.cc, self.ge, self.rw
        F, T = B.false_v(), B.true_v()
        cw_of = lambda b: bool_if(B.nat(), B.zero(), B.nat_lit(1), b)

        # Under `remap_w tw rw_w rn u`: if `w < tw` and `w != rw_w`, then `fst (remap_w tw rw_w rn u) = w -> u = w`!
        # Proof: split `u < tw` (then `fst = u`, so `u = w`!), `u == tw` (then `fst = rw_w`, contra `w != rw_w`), `u > tw` (then `fst = pred u >= tw > w`, contra!)!
        self.d_remap_eq_inv_lt = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("u", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, u, w: B.arrow(
                    and_f(pr.nat_lt(w, tw), and_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), w))),
                    B.idf(B.nat(), u, w),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("u", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, u, w: B.lam(
                    "hh", and_f(pr.nat_lt(w, tw), and_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), w))),
                    lambda hh: pr.bool_cases_eq(
                        ge.lt_b(u, tw), B.idf(B.nat(), u, w),
                        lambda hlf: pr.bool_cases_eq(
                            pr.eq_b(u, tw), B.idf(B.nat(), u, w),
                            # `u > tw`: `fst = pred u` and `tw <= pred u` -> `w < tw <= pred u = w`, contra!
                            lambda hef: (
                                lambda hle_tw, hgt: exfalso_f(
                                    B.idf(B.nat(), u, w),
                                    B.app(
                                        B.const(ge.d_lt_ne), w, w,
                                        B.app(B.const(pr.nat_le_trans_d), B.succ(w), tw, w, B.fst(hh), pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: pr.nat_le(tw, x)), pr.pred(u), w, pr.trans(B.nat(), pr.pred(u), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), w, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), pr.pred(u), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u, tw))), pr.pred(u), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u, tw)), pair_f(B.nat(), B.bool_t(), u, F), c))), ge.lt_b(u, tw), F, hlf), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), c))), pr.eq_b(u, tw), F, hef))), B.snd(B.snd(hh))), B.snd(hgt))),
                                        B.refl_f(B.nat(), w),
                                    ),
                                )
                            )(B.app(B.const(ge.d_lt_b_false_le), u, tw, hlf), B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, u, B.app(B.const(ge.d_lt_b_false_le), u, tw, hlf), hef)),
                            # `u == tw`: `fst = rw_w`, so `w = rw_w`, contra!
                            lambda het: exfalso_f(B.idf(B.nat(), u, w), B.app(B.fst(B.snd(hh)), pr.sym(B.nat(), rw_w, w, pr.trans(B.nat(), rw_w, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), w, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), rw_w, pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u, tw))), rw_w, pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u, tw)), pair_f(B.nat(), B.bool_t(), u, F), c))), ge.lt_b(u, tw), F, hlf), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), c))), pr.eq_b(u, tw), T, het))), B.snd(B.snd(hh)))))),
                        ),
                        # `u < tw`: `fst = u`, so `u = w`!
                        lambda hlt: pr.trans(B.nat(), u, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), w, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), u, pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u, tw)), pair_f(B.nat(), B.bool_t(), u, F), c))), ge.lt_b(u, tw), T, hlt)), B.snd(B.snd(hh))),
                    ),
                ),
            ),
        )
        # Dual lemma for `w >= tw` (`tw <= w`, `w != rw_w`, e.g. `w = 2 + r` with `p <= r` under `sub_gates` where `tw = 2 + p`, `rw_w < 2`):
        # `fst (remap_w tw rw_w rn u) = w -> u = succ w`!
        self.d_remap_eq_inv_ge = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("u", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, u, w: B.arrow(
                    and_f(pr.nat_le(tw, w), and_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), w))),
                    B.idf(B.nat(), u, B.succ(w)),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("u", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, u, w: B.lam(
                    "hh", and_f(pr.nat_le(tw, w), and_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), w))),
                    lambda hh: pr.bool_cases_eq(
                        ge.lt_b(u, tw), B.idf(B.nat(), u, B.succ(w)),
                        lambda hlf: pr.bool_cases_eq(
                            pr.eq_b(u, tw), B.idf(B.nat(), u, B.succ(w)),
                            # `u > tw`: `u > 0` and `pred u = w` -> `u = succ (pred u) = succ w`!
                            lambda hef: (
                                lambda hgt, hpu: pr.trans(B.nat(), u, B.succ(pr.pred(u)), B.succ(w), pr.sym(B.nat(), B.succ(pr.pred(u)), u, B.app(B.const(rw.d_succ_pred_of_pos), u, B.fst(hgt))), pr.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), pr.pred(u), w, hpu))
                            )(
                                B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, u, B.app(B.const(ge.d_lt_b_false_le), u, tw, hlf), hef),
                                pr.trans(B.nat(), pr.pred(u), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), w, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), pr.pred(u), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u, tw))), pr.pred(u), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u, tw)), pair_f(B.nat(), B.bool_t(), u, F), c))), ge.lt_b(u, tw), F, hlf), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), c))), pr.eq_b(u, tw), F, hef))), B.snd(B.snd(hh))),
                            ),
                            # `u == tw`: `fst = rw_w = w`, contra!
                            lambda het: exfalso_f(B.idf(B.nat(), u, B.succ(w)), B.app(B.fst(B.snd(hh)), pr.sym(B.nat(), rw_w, w, pr.trans(B.nat(), rw_w, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), w, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), rw_w, pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u, tw))), rw_w, pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u, tw)), pair_f(B.nat(), B.bool_t(), u, F), c))), ge.lt_b(u, tw), F, hlf), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), c))), pr.eq_b(u, tw), T, het))), B.snd(B.snd(hh)))))),
                        ),
                        # `u < tw`: `fst = u = w`, so `w < tw <= w`, contra!
                        lambda hlt: exfalso_f(
                            B.idf(B.nat(), u, B.succ(w)),
                            B.app(
                                B.const(ge.d_lt_ne), w, w,
                                B.app(B.const(pr.nat_le_trans_d), B.succ(w), tw, w, pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: pr.nat_lt(x, tw)), u, w, pr.trans(B.nat(), u, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), w, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), u, pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u, tw)), pair_f(B.nat(), B.bool_t(), u, F), c))), ge.lt_b(u, tw), T, hlt)), B.snd(B.snd(hh))), B.app(B.const(ge.d_lt_b_sound), u, tw, hlt)), B.fst(hh)),
                                B.refl_f(B.nat(), w),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Forward `remap_w` on `u < tw` and `u = succ w >= succ tw`:
        self.d_remap_fst_lt = sb.add_import_def(
            B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("u", B.nat())], lambda tw, rw_w, rn, u: B.arrow(pr.nat_lt(u, tw), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), u))),
            B.lams([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("u", B.nat())], lambda tw, rw_w, rn, u: B.lam("hlt", pr.nat_lt(u, tw), lambda hlt: pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u, tw)), pair_f(B.nat(), B.bool_t(), u, F), c))), ge.lt_b(u, tw), T, B.app(B.const(self.d_lt_b_true), u, tw, hlt)))),
        )
        self.d_remap_fst_succ_ge = sb.add_import_def(
            B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())], lambda tw, rw_w, rn, w: B.arrow(pr.nat_le(tw, w), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.succ(w))), w))),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda tw, rw_w, rn, w: B.lam(
                    "hle", pr.nat_le(tw, w),
                    lambda hle: pr.trans(
                        B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.succ(w))), B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), w, F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(B.succ(w), tw))), w,
                        pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), w, F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(B.succ(w), tw)), pair_f(B.nat(), B.bool_t(), B.succ(w), F), c))), ge.lt_b(B.succ(w), tw), F, B.app(B.const(rw.d_lt_b_false_of_ge), B.succ(w), tw, B.app(B.const(pr.nat_le_succ_r_d), tw, w, hle))),
                        pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), w, F), pair_f(B.nat(), B.bool_t(), rw_w, rn), c))), pr.eq_b(B.succ(w), tw), F, B.app(B.const(rw.d_eq_b_false_of_ne), B.succ(w), tw, B.lam("heq", B.idf(B.nat(), B.succ(w), tw), lambda heq: B.app(B.const(ge.d_lt_ne), w, w, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, w)), tw, B.succ(w), pr.sym(B.nat(), B.succ(w), tw, heq), hle), B.refl_f(B.nat(), w))))),
                    ),
                ),
            ),
        )
        # Helper: `2 + r != cw_of b` (since `cw_of b < 2 <= 2 + r`!)
        self.d_add2_ne_cw = sb.add_import_def(
            B.pis([("r", B.nat()), ("b", B.bool_t())], lambda r, b: not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), cw_of(b)))),
            B.lams(
                [("r", B.nat()), ("b", B.bool_t())],
                lambda r, b: B.bool_rec(
                    B.lam("bv", B.bool_t(), lambda bv: not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), cw_of(bv)))),
                    B.lam("h", B.idf(B.nat(), B.succ(B.succ(r)), B.zero()), lambda h: B.app(B.const(pr.nat_zero_ne_succ), B.succ(r), pr.sym(B.nat(), B.succ(B.succ(r)), B.zero(), h))),
                    B.lam("h", B.idf(B.nat(), B.succ(B.succ(r)), B.nat_lit(1)), lambda h: B.app(B.const(pr.nat_zero_ne_succ), r, pr.sym(B.nat(), B.succ(r), B.zero(), B.app(B.const(pr.nat_succ_inj), B.succ(r), B.zero(), h)))),
                    b,
                ),
            ),
        )
        # Exact `wcnt` preservation under `sub_gates`:
        #   - if `r < p`: `wcnt (sub_gates gates p b) s (2 + r) = wcnt gates s (2 + r)`
        #   - if `p <= r`: `wcnt (sub_gates gates p b) s (2 + r) = wcnt gates s (2 + succ r)`!
        def _mk_reads_b_eq_iff(b1: Expr, b2: Expr, f12: Expr, f21: Expr) -> Expr:
            return pr.bool_cases_eq(
                b1, B.idf(B.bool_t(), b1, b2),
                lambda h1f: pr.bool_cases_eq(b2, B.idf(B.bool_t(), b1, b2), lambda h2f: pr.trans(B.bool_t(), b1, F, b2, h1f, pr.sym(B.bool_t(), b2, F, h2f)), lambda h2t: exfalso_f(B.idf(B.bool_t(), b1, b2), pr.false_ne_true(pr.trans(B.bool_t(), F, b1, T, pr.sym(B.bool_t(), b1, F, h1f), B.app(f21, h2t))))),
                lambda h1t: pr.trans(B.bool_t(), b1, T, b2, h1t, pr.sym(B.bool_t(), b2, T, B.app(f12, h1t))),
            )

        self.d_sub_reads_lt = sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("p", B.nat()), ("b", B.bool_t()), ("r", B.nat()), ("j", B.nat())], lambda gates, p, b, r, j: B.arrow(pr.nat_lt(r, p), B.idf(B.bool_t(), self.reads_b(B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r)), self.reads_b(B.app(gates, j), pr.add(B.nat_lit(2), r))))),
            B.lams(
                [("gates", rw.gates_ty), ("p", B.nat()), ("b", B.bool_t()), ("r", B.nat()), ("j", B.nat())],
                lambda gates, p, b, r, j: B.lam(
                    "hrp", pr.nat_lt(r, p),
                    lambda hrp: (
                        lambda gj, sg, wr, wp, hlt2: _mk_reads_b_eq_iff(
                            self.reads_b(sg, wr), self.reads_b(gj, wr),
                            B.lam("ht", B.idf(B.bool_t(), self.reads_b(sg, wr), T), lambda ht: B.app(B.const(self.d_reads_b_true), gj, wr, pr.or_elim(B.idf(B.nat(), B.fst(B.snd(sg)), wr), B.idf(B.nat(), B.snd(B.snd(sg)), wr), self.reads_w(gj, wr), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(sg)), wr), lambda hu: inl_f(B.idf(B.nat(), B.fst(B.snd(gj)), wr), B.idf(B.nat(), B.snd(B.snd(gj)), wr), B.app(B.const(self.d_remap_eq_inv_lt), wp, cw_of(b), F, B.fst(B.snd(gj)), wr, pair_f(pr.nat_lt(wr, wp), and_f(not_f(B.idf(B.nat(), wr, cw_of(b))), B.idf(B.nat(), B.fst(B.snd(sg)), wr)), hlt2, pair_f(not_f(B.idf(B.nat(), wr, cw_of(b))), B.idf(B.nat(), B.fst(B.snd(sg)), wr), B.app(B.const(self.d_add2_ne_cw), r, b), hu))))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(sg)), wr), lambda hv: inr_f(B.idf(B.nat(), B.fst(B.snd(gj)), wr), B.idf(B.nat(), B.snd(B.snd(gj)), wr), B.app(B.const(self.d_remap_eq_inv_lt), wp, cw_of(b), F, B.snd(B.snd(gj)), wr, pair_f(pr.nat_lt(wr, wp), and_f(not_f(B.idf(B.nat(), wr, cw_of(b))), B.idf(B.nat(), B.snd(B.snd(sg)), wr)), hlt2, pair_f(not_f(B.idf(B.nat(), wr, cw_of(b))), B.idf(B.nat(), B.snd(B.snd(sg)), wr), B.app(B.const(self.d_add2_ne_cw), r, b), hv))))), B.app(B.const(self.d_reads_b_sound), sg, wr, ht)))),
                            B.lam("ht", B.idf(B.bool_t(), self.reads_b(gj, wr), T), lambda ht: B.app(B.const(self.d_reads_b_true), sg, wr, pr.or_elim(B.idf(B.nat(), B.fst(B.snd(gj)), wr), B.idf(B.nat(), B.snd(B.snd(gj)), wr), self.reads_w(sg, wr), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(gj)), wr), lambda hu: inl_f(B.idf(B.nat(), B.fst(B.snd(sg)), wr), B.idf(B.nat(), B.snd(B.snd(sg)), wr), pr.trans(B.nat(), B.fst(B.snd(sg)), B.fst(B.snd(gj)), wr, B.app(B.const(self.d_remap_fst_lt), wp, cw_of(b), F, B.fst(B.snd(gj)), pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: pr.nat_lt(x, wp)), wr, B.fst(B.snd(gj)), pr.sym(B.nat(), B.fst(B.snd(gj)), wr, hu), hlt2)), hu))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(gj)), wr), lambda hv: inr_f(B.idf(B.nat(), B.fst(B.snd(sg)), wr), B.idf(B.nat(), B.snd(B.snd(sg)), wr), pr.trans(B.nat(), B.snd(B.snd(sg)), B.snd(B.snd(gj)), wr, B.app(B.const(self.d_remap_fst_lt), wp, cw_of(b), F, B.snd(B.snd(gj)), pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: pr.nat_lt(x, wp)), wr, B.snd(B.snd(gj)), pr.sym(B.nat(), B.snd(B.snd(gj)), wr, hv), hlt2)), hv))), B.app(B.const(self.d_reads_b_sound), gj, wr, ht)))),
                        )
                    )(B.app(gates, j), B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), p), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(r), p, pr.nat_le_const(2, 2), hrp)),
                ),
            ),
        )
        self.d_sub_reads_ge = sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("p", B.nat()), ("b", B.bool_t()), ("r", B.nat()), ("j", B.nat())], lambda gates, p, b, r, j: B.arrow(pr.nat_le(p, r), B.idf(B.bool_t(), self.reads_b(B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r)), self.reads_b(B.app(gates, j), pr.add(B.nat_lit(2), B.succ(r)))))),
            B.lams(
                [("gates", rw.gates_ty), ("p", B.nat()), ("b", B.bool_t()), ("r", B.nat()), ("j", B.nat())],
                lambda gates, p, b, r, j: B.lam(
                    "hpr", pr.nat_le(p, r),
                    lambda hpr: (
                        lambda gj, sg, wr, wsr, wp, hle2: _mk_reads_b_eq_iff(
                            self.reads_b(sg, wr), self.reads_b(gj, wsr),
                            B.lam("ht", B.idf(B.bool_t(), self.reads_b(sg, wr), T), lambda ht: B.app(B.const(self.d_reads_b_true), gj, wsr, pr.or_elim(B.idf(B.nat(), B.fst(B.snd(sg)), wr), B.idf(B.nat(), B.snd(B.snd(sg)), wr), self.reads_w(gj, wsr), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(sg)), wr), lambda hu: inl_f(B.idf(B.nat(), B.fst(B.snd(gj)), wsr), B.idf(B.nat(), B.snd(B.snd(gj)), wsr), B.app(B.const(self.d_remap_eq_inv_ge), wp, cw_of(b), F, B.fst(B.snd(gj)), wr, pair_f(pr.nat_le(wp, wr), and_f(not_f(B.idf(B.nat(), wr, cw_of(b))), B.idf(B.nat(), B.fst(B.snd(sg)), wr)), hle2, pair_f(not_f(B.idf(B.nat(), wr, cw_of(b))), B.idf(B.nat(), B.fst(B.snd(sg)), wr), B.app(B.const(self.d_add2_ne_cw), r, b), hu))))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(sg)), wr), lambda hv: inr_f(B.idf(B.nat(), B.fst(B.snd(gj)), wsr), B.idf(B.nat(), B.snd(B.snd(gj)), wsr), B.app(B.const(self.d_remap_eq_inv_ge), wp, cw_of(b), F, B.snd(B.snd(gj)), wr, pair_f(pr.nat_le(wp, wr), and_f(not_f(B.idf(B.nat(), wr, cw_of(b))), B.idf(B.nat(), B.snd(B.snd(sg)), wr)), hle2, pair_f(not_f(B.idf(B.nat(), wr, cw_of(b))), B.idf(B.nat(), B.snd(B.snd(sg)), wr), B.app(B.const(self.d_add2_ne_cw), r, b), hv))))), B.app(B.const(self.d_reads_b_sound), sg, wr, ht)))),
                            B.lam("ht", B.idf(B.bool_t(), self.reads_b(gj, wsr), T), lambda ht: B.app(B.const(self.d_reads_b_true), sg, wr, pr.or_elim(B.idf(B.nat(), B.fst(B.snd(gj)), wsr), B.idf(B.nat(), B.snd(B.snd(gj)), wsr), self.reads_w(sg, wr), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(gj)), wsr), lambda hu: inl_f(B.idf(B.nat(), B.fst(B.snd(sg)), wr), B.idf(B.nat(), B.snd(B.snd(sg)), wr), pr.trans(B.nat(), B.fst(B.snd(sg)), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_of(b), F, B.succ(wr))), wr, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), wp, cw_of(b), F, u))), B.fst(B.snd(gj)), B.succ(wr), hu), B.app(B.const(self.d_remap_fst_succ_ge), wp, cw_of(b), F, wr, hle2)))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(gj)), wsr), lambda hv: inr_f(B.idf(B.nat(), B.fst(B.snd(sg)), wr), B.idf(B.nat(), B.snd(B.snd(sg)), wr), pr.trans(B.nat(), B.snd(B.snd(sg)), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_of(b), F, B.succ(wr))), wr, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), wp, cw_of(b), F, u))), B.snd(B.snd(gj)), B.succ(wr), hv), B.app(B.const(self.d_remap_fst_succ_ge), wp, cw_of(b), F, wr, hle2)))), B.app(B.const(self.d_reads_b_sound), gj, wsr, ht)))),
                        )
                    )(B.app(gates, j), B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), B.succ(r)), pr.add(B.nat_lit(2), p), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), p, r, pr.nat_le_const(2, 2), hpr)),
                ),
            ),
        )
        # Lift `d_sub_reads_lt/ge` to `wcnt` equality!
        self.d_wcnt_sub_lt = sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t()), ("r", B.nat())], lambda gates, s, p, b, r: B.arrow(pr.nat_lt(r, p), B.idf(B.nat(), self.wcnt(B.app(B.const(rw.d_sub_gates), gates, p, b), s, pr.add(B.nat_lit(2), r)), self.wcnt(gates, s, pr.add(B.nat_lit(2), r))))),
            B.lams(
                [("gates", rw.gates_ty), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t()), ("r", B.nat())],
                lambda gates, s, p, b, r: B.lam(
                    "hrp", pr.nat_lt(r, p),
                    lambda hrp: B.nat_rec(
                        B.lam("sv", B.nat(), lambda sv: B.idf(B.nat(), self.wcnt(B.app(B.const(rw.d_sub_gates), gates, p, b), sv, pr.add(B.nat_lit(2), r)), self.wcnt(gates, sv, pr.add(B.nat_lit(2), r)))),
                        B.refl_f(B.nat(), B.zero()),
                        B.lam("j", B.nat(), lambda j: B.lam("ih", B.idf(B.nat(), self.wcnt(B.app(B.const(rw.d_sub_gates), gates, p, b), j, pr.add(B.nat_lit(2), r)), self.wcnt(gates, j, pr.add(B.nat_lit(2), r))), lambda ih: pr.trans(B.nat(), pr.add(self.wcnt(B.app(B.const(rw.d_sub_gates), gates, p, b), j, pr.add(B.nat_lit(2), r)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r)))), pr.add(self.wcnt(gates, j, pr.add(B.nat_lit(2), r)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r)))), pr.add(self.wcnt(gates, j, pr.add(B.nat_lit(2), r)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, j), pr.add(B.nat_lit(2), r)))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r))))), self.wcnt(B.app(B.const(rw.d_sub_gates), gates, p, b), j, pr.add(B.nat_lit(2), r)), self.wcnt(gates, j, pr.add(B.nat_lit(2), r)), ih), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(self.wcnt(gates, j, pr.add(B.nat_lit(2), r)), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), self.reads_b(B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r)), self.reads_b(B.app(gates, j), pr.add(B.nat_lit(2), r)), B.app(B.const(self.d_sub_reads_lt), gates, p, b, r, j, hrp))))),
                        s,
                    ),
                ),
            ),
        )
        self.d_wcnt_sub_ge = sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t()), ("r", B.nat())], lambda gates, s, p, b, r: B.arrow(pr.nat_le(p, r), B.idf(B.nat(), self.wcnt(B.app(B.const(rw.d_sub_gates), gates, p, b), s, pr.add(B.nat_lit(2), r)), self.wcnt(gates, s, pr.add(B.nat_lit(2), B.succ(r)))))),
            B.lams(
                [("gates", rw.gates_ty), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t()), ("r", B.nat())],
                lambda gates, s, p, b, r: B.lam(
                    "hpr", pr.nat_le(p, r),
                    lambda hpr: B.nat_rec(
                        B.lam("sv", B.nat(), lambda sv: B.idf(B.nat(), self.wcnt(B.app(B.const(rw.d_sub_gates), gates, p, b), sv, pr.add(B.nat_lit(2), r)), self.wcnt(gates, sv, pr.add(B.nat_lit(2), B.succ(r))))),
                        B.refl_f(B.nat(), B.zero()),
                        B.lam("j", B.nat(), lambda j: B.lam("ih", B.idf(B.nat(), self.wcnt(B.app(B.const(rw.d_sub_gates), gates, p, b), j, pr.add(B.nat_lit(2), r)), self.wcnt(gates, j, pr.add(B.nat_lit(2), B.succ(r)))), lambda ih: pr.trans(B.nat(), pr.add(self.wcnt(B.app(B.const(rw.d_sub_gates), gates, p, b), j, pr.add(B.nat_lit(2), r)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r)))), pr.add(self.wcnt(gates, j, pr.add(B.nat_lit(2), B.succ(r))), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r)))), pr.add(self.wcnt(gates, j, pr.add(B.nat_lit(2), B.succ(r))), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, j), pr.add(B.nat_lit(2), B.succ(r))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r))))), self.wcnt(B.app(B.const(rw.d_sub_gates), gates, p, b), j, pr.add(B.nat_lit(2), r)), self.wcnt(gates, j, pr.add(B.nat_lit(2), B.succ(r))), ih), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(self.wcnt(gates, j, pr.add(B.nat_lit(2), B.succ(r))), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), self.reads_b(B.app(B.const(rw.d_sub_gates), gates, p, b, j), pr.add(B.nat_lit(2), r)), self.reads_b(B.app(gates, j), pr.add(B.nat_lit(2), B.succ(r))), B.app(B.const(self.d_sub_reads_ge), gates, p, b, r, j, hpr))))),
                        s,
                    ),
                ),
            ),
        )
        # Tiny helpers: `k <= 0 -> k = 0` and pointwise `wcnt` equality -> `fge2` equality
        self.d_le_zero_eq = sb.add_import_def(
            B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_le(k, B.zero()), B.idf(B.nat(), k, B.zero()))),
            B.lam("k", B.nat(), lambda k: B.nat_rec(B.lam("u", B.nat(), lambda u: B.arrow(pr.nat_le(u, B.zero()), B.idf(B.nat(), u, B.zero()))), lam_const(pr.nat_le(B.zero(), B.zero()), B.refl_f(B.nat(), B.zero())), B.lam("m", B.nat(), lambda m: lam_const(B.arrow(pr.nat_le(m, B.zero()), B.idf(B.nat(), m, B.zero())), B.lam("h", pr.nat_le(B.succ(m), B.zero()), lambda h: exfalso_f(B.idf(B.nat(), B.succ(m), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), m, h))))), k)),
        )
        self.d_fge2_eq = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda n, s1, s2, g1, g2: B.arrow(
                    B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, n), B.idf(B.nat(), self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))),
                    B.idf(B.nat(), self.fge2(n, s2, g2), self.fge2(n, s1, g1)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda n, s1, s2, g1, g2: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.arrow(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, nv), B.idf(B.nat(), self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), B.idf(B.nat(), self.fge2(nv, s2, g2), self.fge2(nv, s1, g1)))),
                    lam_const(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, B.zero()), B.idf(B.nat(), self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), B.refl_f(B.nat(), B.zero())),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, k), B.idf(B.nat(), self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), B.idf(B.nat(), self.fge2(k, s2, g2), self.fge2(k, s1, g1))),
                            lambda ih: B.lam(
                                "hpw", B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, B.succ(k)), B.idf(B.nat(), self.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))),
                                lambda hpw: pr.trans(
                                    B.nat(),
                                    pr.add(self.fge2(k, s2, g2), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), k)))),
                                    pr.add(self.fge2(k, s1, g1), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), k)))),
                                    pr.add(self.fge2(k, s1, g1), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(g1, s1, pr.add(B.nat_lit(2), k)))),
                                    pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(g2, s2, pr.add(B.nat_lit(2), k))))), self.fge2(k, s2, g2), self.fge2(k, s1, g1), B.app(ih, B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, k), lambda hr: B.app(hpw, r, B.app(B.const(pr.nat_le_succ_r_d), B.succ(r), k, hr)))))),
                                    pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(self.fge2(k, s1, g1), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.nat_lit(1), u)))), self.wcnt(g2, s2, pr.add(B.nat_lit(2), k)), self.wcnt(g1, s1, pr.add(B.nat_lit(2), k)), B.app(hpw, k, B.app(B.const(pr.nat_le_refl_d), B.succ(k)))),
                                ),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )
        # Exact `F_ge2` under `sub_gates`: `fge2 n1 s (sub_gates gates p b) + ind(has_fo2 gates s (2+p)) = fge2 (succ n1) s gates` (whenever `p < succ n1`)!
        self.d_fge2_sub_eq = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty), ("p", B.nat()), ("b", B.bool_t())],
                lambda n1, s, gates, p, b: B.arrow(
                    pr.nat_lt(p, B.succ(n1)),
                    B.idf(B.nat(), pr.add(self.fge2(n1, s, B.app(B.const(rw.d_sub_gates), gates, p, b)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(gates, s, pr.add(B.nat_lit(2), p)))), self.fge2(B.succ(n1), s, gates)),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty), ("p", B.nat()), ("b", B.bool_t())],
                lambda n1, s, gates, p, b: (
                    lambda sg: B.nat_rec(
                        B.lam("nv", B.nat(), lambda nv: B.arrow(pr.nat_lt(p, B.succ(nv)), B.idf(B.nat(), pr.add(self.fge2(nv, s, sg), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(gates, s, pr.add(B.nat_lit(2), p)))), self.fge2(B.succ(nv), s, gates)))),
                        # `nv = 0`: `p < 1` -> `p = 0` -> `0 + ind(0) = 0 + ind(0)`!
                        B.lam("hp0", pr.nat_lt(p, B.nat_lit(1)), lambda hp0: pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(gates, s, pr.add(B.nat_lit(2), u)))), p, B.zero(), B.app(B.const(self.d_le_zero_eq), p, B.app(B.const(pr.nat_le_pred_both_d), p, B.zero(), hp0)))),
                        B.lam(
                            "k", B.nat(),
                            lambda k: B.lam(
                                "ih", B.arrow(pr.nat_lt(p, B.succ(k)), B.idf(B.nat(), pr.add(self.fge2(k, s, sg), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(gates, s, pr.add(B.nat_lit(2), p)))), self.fge2(B.succ(k), s, gates))),
                                lambda ih: B.lam(
                                    "hpk", pr.nat_lt(p, B.succ(B.succ(k))),
                                    lambda hpk: (
                                        lambda bp, bsk, bsk1: pr.or_elim(
                                            B.idf(B.nat(), p, B.succ(k)), not_f(B.idf(B.nat(), p, B.succ(k))),
                                            B.idf(B.nat(), pr.add(pr.add(self.fge2(k, s, sg), bsk), bp), pr.add(self.fge2(B.succ(k), s, gates), bsk1)),
                                            # `p == succ k`: for all `r < succ k = p`, `wcnt sg r = wcnt gates r` -> `fge2 (succ k) sg = fge2 (succ k) gates`!
                                            B.lam(
                                                "heq", B.idf(B.nat(), p, B.succ(k)),
                                                lambda heq: pr.trans(
                                                    B.nat(),
                                                    pr.add(self.fge2(B.succ(k), s, sg), bp),
                                                    pr.add(self.fge2(B.succ(k), s, gates), bp),
                                                    pr.add(self.fge2(B.succ(k), s, gates), bsk1),
                                                    pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bp)), self.fge2(B.succ(k), s, sg), self.fge2(B.succ(k), s, gates), B.app(B.const(self.d_fge2_eq), B.succ(k), s, s, gates, sg, B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, B.succ(k)), lambda hr: B.app(B.const(self.d_wcnt_sub_lt), gates, s, p, b, r, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(r, u)), B.succ(k), p, pr.sym(B.nat(), p, B.succ(k), heq), hr)))))),
                                                    pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(self.fge2(B.succ(k), s, gates), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(gates, s, pr.add(B.nat_lit(2), u))))), p, B.succ(k), heq),
                                                ),
                                            ),
                                            # `p != succ k` -> `p <= k` (`p < succ k`): `bsk = bsk1` (by `d_wcnt_sub_ge`!) and use `ih` + `d_add_rswap`!
                                            B.lam(
                                                "hne", not_f(B.idf(B.nat(), p, B.succ(k))),
                                                lambda hne: (
                                                    lambda hpk1: pr.trans(
                                                        B.nat(),
                                                        pr.add(pr.add(self.fge2(k, s, sg), bsk), bp),
                                                        pr.add(pr.add(self.fge2(k, s, sg), bp), bsk),
                                                        pr.add(self.fge2(B.succ(k), s, gates), bsk1),
                                                        B.app(B.const(self.d_add_rswap), self.fge2(k, s, sg), bsk, bp),
                                                        pr.trans(
                                                            B.nat(),
                                                            pr.add(pr.add(self.fge2(k, s, sg), bp), bsk),
                                                            pr.add(self.fge2(B.succ(k), s, gates), bsk),
                                                            pr.add(self.fge2(B.succ(k), s, gates), bsk1),
                                                            pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bsk)), pr.add(self.fge2(k, s, sg), bp), self.fge2(B.succ(k), s, gates), B.app(ih, hpk1)),
                                                            pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(self.fge2(B.succ(k), s, gates), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.nat_lit(1), u)))), self.wcnt(sg, s, pr.add(B.nat_lit(2), k)), self.wcnt(gates, s, pr.add(B.nat_lit(2), B.succ(k))), B.app(B.const(self.d_wcnt_sub_ge), gates, s, p, b, k, B.app(B.const(pr.nat_le_pred_both_d), p, k, hpk1))),
                                                        ),
                                                    )
                                                )(B.app(B.const(rw.d_lt_of_lt_succ_ne), p, B.succ(k), hpk, B.app(B.const(rw.d_eq_b_false_of_ne), p, B.succ(k), hne))),
                                            ),
                                            B.app(B.const(pr.nat_eq_dec_d), p, B.succ(k)),
                                        )
                                    )(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(gates, s, pr.add(B.nat_lit(2), p))), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(sg, s, pr.add(B.nat_lit(2), k))), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.has_fo2(gates, s, pr.add(B.nat_lit(2), B.succ(k))))),
                                ),
                            ),
                        ),
                        n1,
                    )
                )(B.app(B.const(rw.d_sub_gates), gates, p, b)),
            ),
        )

        # (5) `wcnt` under `del_wire_spec(n, gates, k, rw_w, rn, gates2)`!
        # Let's prove THREE razor-clean `wcnt` lemmas under `del_wire_spec`:
        #   (a) `d_wcnt_del_ne`: if `w < 2 + n` and `w != rw_w` and `k <= s1`:
        #         `wcnt gates2 s1 w + ind(reads_b (gates k) w) = wcnt gates (succ s1) w`!!
        #       WAIT: THAT SINGLE EXACT EQUALITY GIVES BOTH `wcnt2 <= wcnt1` AND `reads(gates k, w) -> wcnt2 + 1 = wcnt1`!!
        self.d_del_reads_ne_eq = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty), ("w", B.nat())],
                lambda tw, rw_w, rn, g_old, g_new, w: B.arrow(
                    and_f(pr.nat_lt(w, tw), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wires_at(tw, rw_w, rn, g_old, g_new))),
                    B.idf(B.bool_t(), self.reads_b(g_new, w), self.reads_b(g_old, w)),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty), ("w", B.nat())],
                lambda tw, rw_w, rn, g_old, g_new, w: B.lam(
                    "hh", and_f(pr.nat_lt(w, tw), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wires_at(tw, rw_w, rn, g_old, g_new))),
                    lambda hh: _mk_reads_b_eq_iff(
                        self.reads_b(g_new, w), self.reads_b(g_old, w),
                        B.lam("ht", B.idf(B.bool_t(), self.reads_b(g_new, w), T), lambda ht: B.app(B.const(self.d_reads_b_true), g_old, w, pr.or_elim(B.idf(B.nat(), B.fst(B.snd(g_new)), w), B.idf(B.nat(), B.snd(B.snd(g_new)), w), self.reads_w(g_old, w), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g_new)), w), lambda hu: inl_f(B.idf(B.nat(), B.fst(B.snd(g_old)), w), B.idf(B.nat(), B.snd(B.snd(g_old)), w), B.app(B.const(self.d_remap_eq_inv_lt), tw, rw_w, rn, B.fst(B.snd(g_old)), w, pair_f(pr.nat_lt(w, tw), and_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), w)), B.fst(hh), pair_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), w), B.fst(B.snd(hh)), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), B.fst(B.snd(g_new)), w, pr.sym(B.nat(), B.fst(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), B.fst(B.snd(B.snd(hh)))), hu)))))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g_new)), w), lambda hv: inr_f(B.idf(B.nat(), B.fst(B.snd(g_old)), w), B.idf(B.nat(), B.snd(B.snd(g_old)), w), B.app(B.const(self.d_remap_eq_inv_lt), tw, rw_w, rn, B.snd(B.snd(g_old)), w, pair_f(pr.nat_lt(w, tw), and_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), w)), B.fst(hh), pair_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), w), B.fst(B.snd(hh)), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), B.snd(B.snd(g_new)), w, pr.sym(B.nat(), B.snd(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), B.snd(B.snd(B.snd(hh)))), hv)))))), B.app(B.const(self.d_reads_b_sound), g_new, w, ht)))),
                        B.lam("ht", B.idf(B.bool_t(), self.reads_b(g_old, w), T), lambda ht: B.app(B.const(self.d_reads_b_true), g_new, w, pr.or_elim(B.idf(B.nat(), B.fst(B.snd(g_old)), w), B.idf(B.nat(), B.snd(B.snd(g_old)), w), self.reads_w(g_new, w), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g_old)), w), lambda hu: inl_f(B.idf(B.nat(), B.fst(B.snd(g_new)), w), B.idf(B.nat(), B.snd(B.snd(g_new)), w), pr.trans(B.nat(), B.fst(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), w, B.fst(B.snd(B.snd(hh))), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), B.fst(B.snd(g_old)), w, B.app(B.const(self.d_remap_fst_lt), tw, rw_w, rn, B.fst(B.snd(g_old)), pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: pr.nat_lt(x, tw)), w, B.fst(B.snd(g_old)), pr.sym(B.nat(), B.fst(B.snd(g_old)), w, hu), B.fst(hh))), hu)))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g_old)), w), lambda hv: inr_f(B.idf(B.nat(), B.fst(B.snd(g_new)), w), B.idf(B.nat(), B.snd(B.snd(g_new)), w), pr.trans(B.nat(), B.snd(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), w, B.snd(B.snd(B.snd(hh))), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), B.snd(B.snd(g_old)), w, B.app(B.const(self.d_remap_fst_lt), tw, rw_w, rn, B.snd(B.snd(g_old)), pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: pr.nat_lt(x, tw)), w, B.snd(B.snd(g_old)), pr.sym(B.nat(), B.snd(B.snd(g_old)), w, hv), B.fst(hh))), hv)))), B.app(B.const(self.d_reads_b_sound), g_old, w, ht)))),
                    ),
                ),
            ),
        )
        # Prefix equality for `j <= k`: `wcnt gates2 j w = wcnt gates j w`!
        self.d_wcnt_del_prefix = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat()), ("m", B.nat())],
                lambda n, gates, gates2, k, rw_w, rn, w, m: B.arrow(
                    and_f(pr.nat_le(m, k), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)))),
                    B.idf(B.nat(), self.wcnt(gates2, m, w), self.wcnt(gates, m, w)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat()), ("m", B.nat())],
                lambda n, gates, gates2, k, rw_w, rn, w, m: B.nat_rec(
                    B.lam("mv", B.nat(), lambda mv: B.arrow(and_f(pr.nat_le(mv, k), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)))), B.idf(B.nat(), self.wcnt(gates2, mv, w), self.wcnt(gates, mv, w)))),
                    lam_const(and_f(pr.nat_le(B.zero(), k), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)))), B.refl_f(B.nat(), B.zero())),
                    B.lam(
                        "j", B.nat(),
                        lambda j: B.lam(
                            "ih", B.arrow(and_f(pr.nat_le(j, k), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)))), B.idf(B.nat(), self.wcnt(gates2, j, w), self.wcnt(gates, j, w))),
                            lambda ih: B.lam(
                                "hh", and_f(pr.nat_le(B.succ(j), k), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)))),
                                lambda hh: pr.trans(
                                    B.nat(),
                                    pr.add(self.wcnt(gates2, j, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates2, j), w))),
                                    pr.add(self.wcnt(gates, j, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates2, j), w))),
                                    pr.add(self.wcnt(gates, j, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, j), w))),
                                    pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates2, j), w)))), self.wcnt(gates2, j, w), self.wcnt(gates, j, w), B.app(ih, pair_f(pr.nat_le(j, k), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), B.app(B.const(pr.nat_le_trans_d), j, B.succ(j), k, B.app(B.const(rw.d_le_succ_self), j), B.fst(hh)), B.snd(hh)))),
                                    pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(self.wcnt(gates, j, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), self.reads_b(B.app(gates2, j), w), self.reads_b(B.app(gates, j), w), B.app(B.const(self.d_del_reads_ne_eq), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(gates, j), B.app(gates2, j), w, pair_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(gates, j), B.app(gates2, j))), B.fst(B.snd(hh)), pair_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(gates, j), B.app(gates2, j)), B.fst(B.snd(B.snd(hh))), B.app(B.fst(B.snd(B.snd(B.snd(hh)))), j, B.fst(hh)))))),
                                ),
                            ),
                        ),
                    ),
                    m,
                ),
            ),
        )
        # Full `wcnt` identity for `k <= s1`, `w < 2 + n + k`, `w != rw_w`:
        # `wcnt gates2 s1 w + ind(reads_b (gates k) w) = wcnt gates (succ s1) w`!
        self.d_wcnt_del_ne_eq = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda n, s1, gates, gates2, k, rw_w, rn, w: B.arrow(
                    and_f(pr.nat_le(k, s1), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)))),
                    B.idf(B.nat(), pr.add(self.wcnt(gates2, s1, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), w))), self.wcnt(gates, B.succ(s1), w)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda n, s1, gates, gates2, k, rw_w, rn, w: B.nat_rec(
                    B.lam("sv", B.nat(), lambda sv: B.arrow(and_f(pr.nat_le(k, sv), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)))), B.idf(B.nat(), pr.add(self.wcnt(gates2, sv, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), w))), self.wcnt(gates, B.succ(sv), w)))),
                    B.lam("hh", and_f(pr.nat_le(k, B.zero()), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)))), lambda hh: pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, u), w))), k, B.zero(), B.app(B.const(self.d_le_zero_eq), k, B.fst(hh)))),
                    B.lam(
                        "j", B.nat(),
                        lambda j: B.lam(
                            "ih", B.arrow(and_f(pr.nat_le(k, j), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)))), B.idf(B.nat(), pr.add(self.wcnt(gates2, j, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), w))), self.wcnt(gates, B.succ(j), w))),
                            lambda ih: B.lam(
                                "hh", and_f(pr.nat_le(k, B.succ(j)), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)))),
                                lambda hh: (
                                    lambda bk, b2j, b1sj: pr.or_elim(
                                        B.idf(B.nat(), k, B.succ(j)), not_f(B.idf(B.nat(), k, B.succ(j))),
                                        B.idf(B.nat(), pr.add(self.wcnt(gates2, B.succ(j), w), bk), pr.add(self.wcnt(gates, B.succ(j), w), b1sj)),
                                        B.lam(
                                            "heq", B.idf(B.nat(), k, B.succ(j)),
                                            lambda heq: pr.trans(
                                                B.nat(), pr.add(self.wcnt(gates2, B.succ(j), w), bk), pr.add(self.wcnt(gates, B.succ(j), w), bk), pr.add(self.wcnt(gates, B.succ(j), w), b1sj),
                                                pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bk)), self.wcnt(gates2, B.succ(j), w), self.wcnt(gates, B.succ(j), w), B.app(B.const(self.d_wcnt_del_prefix), n, gates, gates2, k, rw_w, rn, w, B.succ(j), pair_f(pr.nat_le(B.succ(j), k), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(j), u)), B.succ(j), k, pr.sym(B.nat(), k, B.succ(j), heq), B.app(B.const(pr.nat_le_refl_d), B.succ(j))), B.snd(hh)))),
                                                pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(self.wcnt(gates, B.succ(j), w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, u), w)))), k, B.succ(j), heq),
                                            ),
                                        ),
                                        B.lam(
                                            "hne", not_f(B.idf(B.nat(), k, B.succ(j))),
                                            lambda hne: (
                                                lambda hkj: pr.trans(
                                                    B.nat(),
                                                    pr.add(pr.add(self.wcnt(gates2, j, w), b2j), bk),
                                                    pr.add(pr.add(self.wcnt(gates2, j, w), bk), b2j),
                                                    pr.add(self.wcnt(gates, B.succ(j), w), b1sj),
                                                    B.app(B.const(self.d_add_rswap), self.wcnt(gates2, j, w), b2j, bk),
                                                    pr.trans(
                                                        B.nat(),
                                                        pr.add(pr.add(self.wcnt(gates2, j, w), bk), b2j),
                                                        pr.add(self.wcnt(gates, B.succ(j), w), b2j),
                                                        pr.add(self.wcnt(gates, B.succ(j), w), b1sj),
                                                        pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, b2j)), pr.add(self.wcnt(gates2, j, w), bk), self.wcnt(gates, B.succ(j), w), B.app(ih, pair_f(pr.nat_le(k, j), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), hkj, B.snd(hh)))),
                                                        pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(self.wcnt(gates, B.succ(j), w), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), self.reads_b(B.app(gates2, j), w), self.reads_b(B.app(gates, B.succ(j)), w), B.app(B.const(self.d_del_reads_ne_eq), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j), w, pair_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j))), B.fst(B.snd(hh)), pair_f(not_f(B.idf(B.nat(), w, rw_w)), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j)), B.fst(B.snd(B.snd(hh))), B.app(B.snd(B.snd(B.snd(B.snd(hh)))), j, hkj))))),
                                                    ),
                                                )
                                            )(B.app(B.const(pr.nat_le_pred_both_d), k, j, B.app(B.const(rw.d_lt_of_lt_succ_ne), k, B.succ(j), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k, B.succ(j), pr.nat_le_const(1, 1), B.fst(hh)), B.app(B.const(rw.d_eq_b_false_of_ne), k, B.succ(j), hne)))),
                                        ),
                                        B.app(B.const(pr.nat_eq_dec_d), k, B.succ(j)),
                                    )
                                )(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates2, j), w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, B.succ(j)), w))),
                            ),
                        ),
                    ),
                    s1,
                ),
            ),
        )

        # (6) Bound `wcnt gates2 s1 rw_w` when `rw_w < 2 + n + k`:
        #     `wcnt gates2 s1 rw_w + ind(reads_b (gates k) rw_w) <= wcnt gates (succ s1) rw_w + wcnt gates (succ s1) (2 + n + k)`!!
        #     LOOK HOW GENERAL THAT ONE INEQUALITY IS:
        #       - If `wcnt(tw) == 0` (dead gate `k`): `wcnt2(rw_w) <= wcnt1(rw_w)`!
        #       - If `wcnt(tw) <= 1` AND `reads_b (gates k) rw_w = T` (`fo(k) == 1` gate collapsing to one of its own inputs!):
        #         `wcnt2(rw_w) + 1 <= wcnt1(rw_w) + 1` => **`wcnt2(rw_w) <= wcnt1(rw_w)`**!!
        self.d_del_reads_eq_bound = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty)],
                lambda tw, rw_w, rn, g_old, g_new: B.arrow(
                    and_f(pr.nat_lt(rw_w, tw), self.del_wires_at(tw, rw_w, rn, g_old, g_new)),
                    pr.nat_le(
                        bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(g_new, rw_w)),
                        pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(g_old, rw_w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(g_old, tw))),
                    ),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty)],
                lambda tw, rw_w, rn, g_old, g_new: B.lam(
                    "hh", and_f(pr.nat_lt(rw_w, tw), self.del_wires_at(tw, rw_w, rn, g_old, g_new)),
                    lambda hh: (
                        lambda br_new, br_old, br_tw: pr.bool_cases_eq(
                            self.reads_b(g_new, rw_w), pr.nat_le(br_new, pr.add(br_old, br_tw)),
                            lambda hf: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), c), pr.add(br_old, br_tw))), F, self.reads_b(g_new, rw_w), pr.sym(B.bool_t(), self.reads_b(g_new, rw_w), F, hf), B.pair(pr.nat_le(B.zero(), pr.add(br_old, br_tw)), pr.add(br_old, br_tw), B.refl_f(B.nat(), pr.add(br_old, br_tw)))),
                            # `reads_b g_new rw_w = T`: either `u_new = rw_w` or `v_new = rw_w`!
                            # If `fst(remap u) = rw_w` with `rw_w < tw`: either `u < tw` (`u = rw_w` -> `reads_b g_old rw_w = T`!) or `u == tw` (`reads_b g_old tw = T`!) or `u > tw` (`pred u >= tw > rw_w`, impossible!)!
                            lambda ht: (
                                lambda hor_old: pr.or_elim(
                                    self.reads_w(g_old, rw_w), self.reads_w(g_old, tw), pr.nat_le(br_new, pr.add(br_old, br_tw)),
                                    B.lam("h1", self.reads_w(g_old, rw_w), lambda h1: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(br_new, pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), c), br_tw))), T, self.reads_b(g_old, rw_w), pr.sym(B.bool_t(), self.reads_b(g_old, rw_w), T, B.app(B.const(self.d_reads_b_true), g_old, rw_w, h1)), B.app(B.const(pr.nat_le_trans_d), br_new, B.nat_lit(1), pr.add(B.nat_lit(1), br_tw), B.app(B.const(self.d_bool_ind_le1), self.reads_b(g_new, rw_w)), B.pair(pr.nat_le(B.nat_lit(1), pr.add(B.nat_lit(1), br_tw)), br_tw, B.refl_f(B.nat(), pr.add(B.nat_lit(1), br_tw)))))),
                                    B.lam("h2", self.reads_w(g_old, tw), lambda h2: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(br_new, pr.add(br_old, bool_if(B.nat(), B.zero(), B.nat_lit(1), c)))), T, self.reads_b(g_old, tw), pr.sym(B.bool_t(), self.reads_b(g_old, tw), T, B.app(B.const(self.d_reads_b_true), g_old, tw, h2)), B.app(B.const(pr.nat_le_trans_d), br_new, B.nat_lit(1), pr.add(br_old, B.nat_lit(1)), B.app(B.const(self.d_bool_ind_le1), self.reads_b(g_new, rw_w)), B.pair(pr.nat_le(B.nat_lit(1), pr.add(br_old, B.nat_lit(1))), br_old, B.app(B.const(pr.nat_add_comm), B.nat_lit(1), br_old))))),
                                    hor_old,
                                )
                            )(
                                (lambda _check_pin: pr.or_elim(B.idf(B.nat(), B.fst(B.snd(g_new)), rw_w), B.idf(B.nat(), B.snd(B.snd(g_new)), rw_w), or_f(self.reads_w(g_old, rw_w), self.reads_w(g_old, tw)), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g_new)), rw_w), lambda hu: _check_pin(B.fst(B.snd(g_old)), True, pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), B.fst(B.snd(g_new)), rw_w, pr.sym(B.nat(), B.fst(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), B.fst(B.snd(hh))), hu))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g_new)), rw_w), lambda hv: _check_pin(B.snd(B.snd(g_old)), False, pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), B.snd(B.snd(g_new)), rw_w, pr.sym(B.nat(), B.snd(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), B.snd(B.snd(hh))), hv))), B.app(B.const(self.d_reads_b_sound), g_new, rw_w, ht)))(
                                    lambda u_pin, is_l, hrem: pr.bool_cases_eq(
                                        ge.lt_b(u_pin, tw), or_f(self.reads_w(g_old, rw_w), self.reads_w(g_old, tw)),
                                        lambda hlf: pr.bool_cases_eq(
                                            pr.eq_b(u_pin, tw), or_f(self.reads_w(g_old, rw_w), self.reads_w(g_old, tw)),
                                            lambda hef: (
                                                lambda hgt: exfalso_f(
                                                    or_f(self.reads_w(g_old, rw_w), self.reads_w(g_old, tw)),
                                                    B.app(B.const(ge.d_lt_ne), rw_w, rw_w, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), tw, rw_w, B.fst(hh), pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: pr.nat_le(tw, x)), pr.pred(u_pin), rw_w, pr.trans(B.nat(), pr.pred(u_pin), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u_pin)), rw_w, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u_pin)), pr.pred(u_pin), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u_pin)), B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u_pin), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u_pin, tw))), pr.pred(u_pin), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u_pin), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u_pin, tw)), pair_f(B.nat(), B.bool_t(), u_pin, F), c))), ge.lt_b(u_pin, tw), F, hlf), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u_pin), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), c))), pr.eq_b(u_pin, tw), F, hef))), hrem), B.snd(hgt))), B.refl_f(B.nat(), rw_w)),
                                                )
                                            )(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, u_pin, B.app(B.const(ge.d_lt_b_false_le), u_pin, tw, hlf), hef)),
                                            lambda het: inr_f(self.reads_w(g_old, rw_w), self.reads_w(g_old, tw), (inl_f if is_l else inr_f)(B.idf(B.nat(), B.fst(B.snd(g_old)), tw), B.idf(B.nat(), B.snd(B.snd(g_old)), tw), B.app(B.const(pr.nat_eq_b_sound_d), u_pin, tw, het))),
                                        ),
                                        lambda hlt: inl_f(self.reads_w(g_old, rw_w), self.reads_w(g_old, tw), (inl_f if is_l else inr_f)(B.idf(B.nat(), B.fst(B.snd(g_old)), rw_w), B.idf(B.nat(), B.snd(B.snd(g_old)), rw_w), pr.trans(B.nat(), u_pin, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u_pin)), rw_w, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u_pin)), u_pin, pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(u_pin), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(u_pin, tw)), pair_f(B.nat(), B.bool_t(), u_pin, F), c))), ge.lt_b(u_pin, tw), T, hlt)), hrem))),
                                    )
                                )
                            ),
                        )
                    )(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(g_new, rw_w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(g_old, rw_w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(g_old, tw))),
                ),
            ),
        )
        # Lift `d_del_reads_eq_bound` to `wcnt` (`prefix` + `full`):
        # `add (add a b) (add c d) = add (add a c) (add b d)`
        self.d_add4_swap = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat()), ("c", B.nat()), ("d", B.nat())], lambda a, b, c, d: B.idf(B.nat(), pr.add(pr.add(a, b), pr.add(c, d)), pr.add(pr.add(a, c), pr.add(b, d)))),
            B.lams(
                [("a", B.nat()), ("b", B.nat()), ("c", B.nat()), ("d", B.nat())],
                lambda a, b, c, d: pr.trans(
                    B.nat(), pr.add(pr.add(a, b), pr.add(c, d)), pr.add(pr.add(pr.add(a, b), c), d), pr.add(pr.add(a, c), pr.add(b, d)),
                    pr.sym(B.nat(), pr.add(pr.add(pr.add(a, b), c), d), pr.add(pr.add(a, b), pr.add(c, d)), B.app(B.const(pr.nat_add_assoc), pr.add(a, b), c, d)),
                    pr.trans(B.nat(), pr.add(pr.add(pr.add(a, b), c), d), pr.add(pr.add(pr.add(a, c), b), d), pr.add(pr.add(a, c), pr.add(b, d)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, d)), pr.add(pr.add(a, b), c), pr.add(pr.add(a, c), b), B.app(B.const(self.d_add_rswap), a, b, c)), B.app(B.const(pr.nat_add_assoc), pr.add(a, c), b, d)),
                ),
            ),
        )
        self.d_wcnt_del_eq_prefix = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("m", B.nat())],
                lambda n, gates, gates2, k, rw_w, rn, m: B.arrow(
                    and_f(pr.nat_le(m, k), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    pr.nat_le(self.wcnt(gates2, m, rw_w), pr.add(self.wcnt(gates, m, rw_w), self.wcnt(gates, m, pr.add(B.nat_lit(2), pr.add(n, k))))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("m", B.nat())],
                lambda n, gates, gates2, k, rw_w, rn, m: (
                    lambda tw: B.nat_rec(
                        B.lam("mv", B.nat(), lambda mv: B.arrow(and_f(pr.nat_le(mv, k), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), pr.nat_le(self.wcnt(gates2, mv, rw_w), pr.add(self.wcnt(gates, mv, rw_w), self.wcnt(gates, mv, tw))))),
                        lam_const(and_f(pr.nat_le(B.zero(), k), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), pr.nat_le_const(0, 0)),
                        B.lam(
                            "j", B.nat(),
                            lambda j: B.lam(
                                "ih", B.arrow(and_f(pr.nat_le(j, k), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), pr.nat_le(self.wcnt(gates2, j, rw_w), pr.add(self.wcnt(gates, j, rw_w), self.wcnt(gates, j, tw)))),
                                lambda ih: B.lam(
                                    "hh", and_f(pr.nat_le(B.succ(j), k), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                                    lambda hh: (
                                        lambda b2j, b1j, btwj: pr.transport(
                                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(self.wcnt(gates2, j, rw_w), b2j), u)),
                                            pr.add(pr.add(self.wcnt(gates, j, rw_w), self.wcnt(gates, j, tw)), pr.add(b1j, btwj)),
                                            pr.add(pr.add(self.wcnt(gates, j, rw_w), b1j), pr.add(self.wcnt(gates, j, tw), btwj)),
                                            B.app(B.const(self.d_add4_swap), self.wcnt(gates, j, rw_w), self.wcnt(gates, j, tw), b1j, btwj),
                                            B.app(B.const(pr.nat_le_mono_add_d), self.wcnt(gates2, j, rw_w), pr.add(self.wcnt(gates, j, rw_w), self.wcnt(gates, j, tw)), b2j, pr.add(b1j, btwj), B.app(ih, pair_f(pr.nat_le(j, k), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)), B.app(B.const(pr.nat_le_trans_d), j, B.succ(j), k, B.app(B.const(rw.d_le_succ_self), j), B.fst(hh)), B.snd(hh))), B.app(B.const(self.d_del_reads_eq_bound), tw, rw_w, rn, B.app(gates, j), B.app(gates2, j), pair_f(pr.nat_lt(rw_w, tw), self.del_wires_at(tw, rw_w, rn, B.app(gates, j), B.app(gates2, j)), B.fst(B.snd(hh)), B.app(B.fst(B.snd(B.snd(hh))), j, B.fst(hh))))),
                                        )
                                    )(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates2, j), rw_w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, j), rw_w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, j), tw))),
                                ),
                            ),
                        ),
                        m,
                    )
                )(pr.add(B.nat_lit(2), pr.add(n, k))),
            ),
        )
        self.d_wcnt_del_eq_le = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: B.arrow(
                    and_f(pr.nat_le(k, s1), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    pr.nat_le(pr.add(self.wcnt(gates2, s1, rw_w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), rw_w))), pr.add(self.wcnt(gates, B.succ(s1), rw_w), self.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: (
                    lambda tw, bk: B.nat_rec(
                        B.lam("sv", B.nat(), lambda sv: B.arrow(and_f(pr.nat_le(k, sv), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), pr.nat_le(pr.add(self.wcnt(gates2, sv, rw_w), bk), pr.add(self.wcnt(gates, B.succ(sv), rw_w), self.wcnt(gates, B.succ(sv), tw))))),
                        B.lam("hh", and_f(pr.nat_le(k, B.zero()), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), lambda hh: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, u), rw_w)), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, B.zero()), rw_w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, B.zero()), tw))))), B.zero(), k, pr.sym(B.nat(), k, B.zero(), B.app(B.const(self.d_le_zero_eq), k, B.fst(hh))), B.pair(pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, B.zero()), rw_w)), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, B.zero()), rw_w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, B.zero()), tw)))), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, B.zero()), tw)), B.refl_f(B.nat(), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, B.zero()), rw_w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, B.zero()), tw))))))),
                        B.lam(
                            "j", B.nat(),
                            lambda j: B.lam(
                                "ih", B.arrow(and_f(pr.nat_le(k, j), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), pr.nat_le(pr.add(self.wcnt(gates2, j, rw_w), bk), pr.add(self.wcnt(gates, B.succ(j), rw_w), self.wcnt(gates, B.succ(j), tw)))),
                                lambda ih: B.lam(
                                    "hh", and_f(pr.nat_le(k, B.succ(j)), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                                    lambda hh: (
                                        lambda b2j, b1sj, btwsj: pr.or_elim(
                                            B.idf(B.nat(), k, B.succ(j)), not_f(B.idf(B.nat(), k, B.succ(j))),
                                            pr.nat_le(pr.add(self.wcnt(gates2, B.succ(j), rw_w), bk), pr.add(pr.add(self.wcnt(gates, B.succ(j), rw_w), b1sj), pr.add(self.wcnt(gates, B.succ(j), tw), btwsj))),
                                            # `k == succ j`: use prefix bound `wcnt2 (succ j) <= wcnt1 (succ j) + wcnt_tw (succ j)` and `bk = b1sj <= b1sj + btwsj`!
                                            B.lam(
                                                "heq", B.idf(B.nat(), k, B.succ(j)),
                                                lambda heq: pr.transport(
                                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(self.wcnt(gates2, B.succ(j), rw_w), bk), u)),
                                                    pr.add(pr.add(self.wcnt(gates, B.succ(j), rw_w), self.wcnt(gates, B.succ(j), tw)), pr.add(b1sj, btwsj)),
                                                    pr.add(pr.add(self.wcnt(gates, B.succ(j), rw_w), b1sj), pr.add(self.wcnt(gates, B.succ(j), tw), btwsj)),
                                                    B.app(B.const(self.d_add4_swap), self.wcnt(gates, B.succ(j), rw_w), self.wcnt(gates, B.succ(j), tw), b1sj, btwsj),
                                                    B.app(B.const(pr.nat_le_mono_add_d), self.wcnt(gates2, B.succ(j), rw_w), pr.add(self.wcnt(gates, B.succ(j), rw_w), self.wcnt(gates, B.succ(j), tw)), bk, pr.add(b1sj, btwsj), B.app(B.const(self.d_wcnt_del_eq_prefix), n, gates, gates2, k, rw_w, rn, B.succ(j), pair_f(pr.nat_le(B.succ(j), k), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(j), u)), B.succ(j), k, pr.sym(B.nat(), k, B.succ(j), heq), B.app(B.const(pr.nat_le_refl_d), B.succ(j))), B.snd(hh))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, u), rw_w)), pr.add(b1sj, btwsj))), B.succ(j), k, pr.sym(B.nat(), k, B.succ(j), heq), B.pair(pr.nat_le(b1sj, pr.add(b1sj, btwsj)), btwsj, B.refl_f(B.nat(), pr.add(b1sj, btwsj))))),
                                                ),
                                            ),
                                            # `k != succ j` -> `k <= j`: `ih` + `d_del_reads_eq_bound` + `d_add_rswap` + `d_add4_swap`!
                                            B.lam(
                                                "hne", not_f(B.idf(B.nat(), k, B.succ(j))),
                                                lambda hne: (
                                                    lambda hkj: pr.transport(
                                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(self.wcnt(gates, B.succ(j), rw_w), b1sj), pr.add(self.wcnt(gates, B.succ(j), tw), btwsj)))),
                                                        pr.add(pr.add(self.wcnt(gates2, j, rw_w), bk), b2j), pr.add(pr.add(self.wcnt(gates2, j, rw_w), b2j), bk),
                                                        B.app(B.const(self.d_add_rswap), self.wcnt(gates2, j, rw_w), bk, b2j),
                                                        pr.transport(
                                                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.add(self.wcnt(gates2, j, rw_w), bk), b2j), u)),
                                                            pr.add(pr.add(self.wcnt(gates, B.succ(j), rw_w), self.wcnt(gates, B.succ(j), tw)), pr.add(b1sj, btwsj)),
                                                            pr.add(pr.add(self.wcnt(gates, B.succ(j), rw_w), b1sj), pr.add(self.wcnt(gates, B.succ(j), tw), btwsj)),
                                                            B.app(B.const(self.d_add4_swap), self.wcnt(gates, B.succ(j), rw_w), self.wcnt(gates, B.succ(j), tw), b1sj, btwsj),
                                                            B.app(B.const(pr.nat_le_mono_add_d), pr.add(self.wcnt(gates2, j, rw_w), bk), pr.add(self.wcnt(gates, B.succ(j), rw_w), self.wcnt(gates, B.succ(j), tw)), b2j, pr.add(b1sj, btwsj), B.app(ih, pair_f(pr.nat_le(k, j), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)), hkj, B.snd(hh))), B.app(B.const(self.d_del_reads_eq_bound), tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j), pair_f(pr.nat_lt(rw_w, tw), self.del_wires_at(tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j)), B.fst(B.snd(hh)), B.app(B.snd(B.snd(B.snd(hh))), j, hkj)))),
                                                        ),
                                                    )
                                                )(B.app(B.const(pr.nat_le_pred_both_d), k, j, B.app(B.const(rw.d_lt_of_lt_succ_ne), k, B.succ(j), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k, B.succ(j), pr.nat_le_const(1, 1), B.fst(hh)), B.app(B.const(rw.d_eq_b_false_of_ne), k, B.succ(j), hne)))),
                                            ),
                                            B.app(B.const(pr.nat_eq_dec_d), k, B.succ(j)),
                                        )
                                    )(bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates2, j), rw_w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, B.succ(j)), rw_w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, B.succ(j)), tw))),
                                ),
                            ),
                        ),
                        s1,
                    )
                )(pr.add(B.nat_lit(2), pr.add(n, k)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), rw_w))),
            ),
        )
        # (7) Four ready-to-use `F_ge2` deletion bounds from `del_wire_spec`:
        #   - `d_fge2_del_any`: `F_ge2 n s1 gates2 <= F_ge2 n (succ s1) gates + 1`
        #   - `d_fge2_del_const`: `rw_w < 2 -> F_ge2 n s1 gates2 <= F_ge2 n (succ s1) gates`
        #   - `d_fge2_del_fo1`: `reads_w (gates k) rw_w -> wcnt gates (succ s1) (2+n+k) <= 1 -> F_ge2 n s1 gates2 <= F_ge2 n (succ s1) gates`
        #   - `d_fge2_del_const_drop_q`: `rw_w < 2 -> q < n -> wcnt gates (succ s1) (2+q) = 2 -> reads_w (gates k) (2+q) -> F_ge2 n s1 gates2 + 1 <= F_ge2 n (succ s1) gates`!
        def _lt_2r_tw(n: Expr, k: Expr, r: Expr, hr: Expr) -> Expr:
            return B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(r), pr.add(n, k), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_trans_d), B.succ(r), n, pr.add(n, k), hr, B.pair(pr.nat_le(n, pr.add(n, k)), k, B.refl_f(B.nat(), pr.add(n, k)))))

        self.d_fge2_del_any = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: B.arrow(
                    and_f(pr.nat_le(k, s1), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)),
                    pr.nat_le(self.fge2(n, s1, gates2), pr.add(self.fge2(n, B.succ(s1), gates), B.nat_lit(1))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: B.lam(
                    "hh", and_f(pr.nat_le(k, s1), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)),
                    lambda hh: B.app(
                        B.const(self.d_fge2_mono_exc1), n, B.succ(s1), s1, gates, gates2, rw_w,
                        B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, n), lambda hr: B.lam("hne", not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), lambda hne: B.pair(pr.nat_le(self.wcnt(gates2, s1, pr.add(B.nat_lit(2), r)), self.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), r))), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), pr.add(B.nat_lit(2), r))), B.app(B.const(self.d_wcnt_del_ne_eq), n, s1, gates, gates2, k, rw_w, rn, pr.add(B.nat_lit(2), r), pair_f(pr.nat_le(k, s1), and_f(pr.nat_lt(pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), B.fst(hh), pair_f(pr.nat_lt(pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)), _lt_2r_tw(n, k, r, hr), pair_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2), hne, B.snd(hh))))))))),
                    ),
                ),
            ),
        )
        self.d_fge2_del_const = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: B.arrow(
                    and_f(pr.nat_le(k, s1), and_f(pr.nat_lt(rw_w, B.nat_lit(2)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    pr.nat_le(self.fge2(n, s1, gates2), self.fge2(n, B.succ(s1), gates)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: B.lam(
                    "hh", and_f(pr.nat_le(k, s1), and_f(pr.nat_lt(rw_w, B.nat_lit(2)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    lambda hh: B.app(
                        B.const(self.d_fge2_mono), n, B.succ(s1), s1, gates, gates2,
                        B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, n), lambda hr: B.pair(pr.nat_le(self.wcnt(gates2, s1, pr.add(B.nat_lit(2), r)), self.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), r))), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), pr.add(B.nat_lit(2), r))), B.app(B.const(self.d_wcnt_del_ne_eq), n, s1, gates, gates2, k, rw_w, rn, pr.add(B.nat_lit(2), r), pair_f(pr.nat_le(k, s1), and_f(pr.nat_lt(pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), B.fst(hh), pair_f(pr.nat_lt(pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)), _lt_2r_tw(n, k, r, hr), pair_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2), B.lam("heq", B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w), lambda heq: B.app(B.const(ge.d_lt_ne), rw_w, rw_w, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), B.nat_lit(2), rw_w, B.fst(B.snd(hh)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), pr.add(B.nat_lit(2), r), rw_w, heq, B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), r)), r, B.refl_f(B.nat(), pr.add(B.nat_lit(2), r))))), B.refl_f(B.nat(), rw_w))), B.snd(B.snd(hh))))))))),
                    ),
                ),
            ),
        )
        # Cancel `+1` from `a + 1 <= b + 1` -> `a <= b`
        self.d_le_cancel_add1_r = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(pr.nat_le(pr.add(a, B.nat_lit(1)), pr.add(b, B.nat_lit(1))), pr.nat_le(a, b))),
            B.lams(
                [("a", B.nat()), ("b", B.nat())],
                lambda a, b: B.lam(
                    "h", pr.nat_le(pr.add(a, B.nat_lit(1)), pr.add(b, B.nat_lit(1))),
                    lambda h: B.app(
                        B.const(pr.nat_le_pred_both_d), a, b,
                        pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(a), u)), pr.add(b, B.nat_lit(1)), B.succ(b), pr.trans(B.nat(), pr.add(b, B.nat_lit(1)), B.succ(pr.add(b, B.zero())), B.succ(b), B.app(B.const(rw.d_add_succ_r), b, B.zero()), pr.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), pr.add(b, B.zero()), b, B.app(B.const(rw.d_add_zero_r), b))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(b, B.nat_lit(1)))), pr.add(a, B.nat_lit(1)), B.succ(a), pr.trans(B.nat(), pr.add(a, B.nat_lit(1)), B.succ(pr.add(a, B.zero())), B.succ(a), B.app(B.const(rw.d_add_succ_r), a, B.zero()), pr.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), pr.add(a, B.zero()), a, B.app(B.const(rw.d_add_zero_r), a))), h)),
                    ),
                ),
            ),
        )
        self.d_fge2_del_fo1 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: B.arrow(
                    and_f(
                        and_f(pr.nat_le(k, s1), pr.nat_le(self.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.nat_lit(1))),
                        and_f(or_f(B.idf(B.nat(), self.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero()), self.reads_w(B.app(gates, k), rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)),
                    ),
                    pr.nat_le(self.fge2(n, s1, gates2), self.fge2(n, B.succ(s1), gates)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: B.lam(
                    "hh",
                    and_f(and_f(pr.nat_le(k, s1), pr.nat_le(self.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.nat_lit(1))), and_f(or_f(B.idf(B.nat(), self.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero()), self.reads_w(B.app(gates, k), rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    lambda hh: (
                        lambda tw: B.app(
                            B.const(self.d_fge2_mono), n, B.succ(s1), s1, gates, gates2,
                            B.lam(
                                "r", B.nat(),
                                lambda r: B.lam(
                                    "hr", pr.nat_lt(r, n),
                                    lambda hr: (
                                        lambda wr: pr.or_elim(
                                            B.idf(B.nat(), wr, rw_w), not_f(B.idf(B.nat(), wr, rw_w)),
                                            pr.nat_le(self.wcnt(gates2, s1, wr), self.wcnt(gates, B.succ(s1), wr)),
                                            # `2 + r == rw_w`: use `d_wcnt_del_eq_le`!
                                            B.lam(
                                                "heq", B.idf(B.nat(), wr, rw_w),
                                                lambda heq: (
                                                    lambda hrw_lt, hbase: pr.transport(
                                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(self.wcnt(gates2, s1, u), self.wcnt(gates, B.succ(s1), u))),
                                                        rw_w, wr, pr.sym(B.nat(), wr, rw_w, heq),
                                                        pr.or_elim(
                                                            B.idf(B.nat(), self.wcnt(gates, B.succ(s1), tw), B.zero()), self.reads_w(B.app(gates, k), rw_w),
                                                            pr.nat_le(self.wcnt(gates2, s1, rw_w), self.wcnt(gates, B.succ(s1), rw_w)),
                                                            # Dead gate `wcnt(tw) == 0`: `wcnt2 <= wcnt2 + bk <= wcnt1 + 0 = wcnt1`!
                                                            B.lam("hz", B.idf(B.nat(), self.wcnt(gates, B.succ(s1), tw), B.zero()), lambda hz: B.app(B.const(pr.nat_le_trans_d), self.wcnt(gates2, s1, rw_w), pr.add(self.wcnt(gates2, s1, rw_w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), rw_w))), self.wcnt(gates, B.succ(s1), rw_w), B.pair(pr.nat_le(self.wcnt(gates2, s1, rw_w), pr.add(self.wcnt(gates2, s1, rw_w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), rw_w)))), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), rw_w)), B.refl_f(B.nat(), pr.add(self.wcnt(gates2, s1, rw_w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), rw_w))))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(self.wcnt(gates2, s1, rw_w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), rw_w))), u)), pr.add(self.wcnt(gates, B.succ(s1), rw_w), B.zero()), self.wcnt(gates, B.succ(s1), rw_w), B.app(B.const(rw.d_add_zero_r), self.wcnt(gates, B.succ(s1), rw_w)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(self.wcnt(gates2, s1, rw_w), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), rw_w))), pr.add(self.wcnt(gates, B.succ(s1), rw_w), u))), self.wcnt(gates, B.succ(s1), tw), B.zero(), hz, hbase)))),
                                                            # `fo(k) <= 1` and `k` reads `rw_w`: `wcnt2 + 1 <= wcnt1 + wcnt(tw) <= wcnt1 + 1` -> cancel `+1`!
                                                            B.lam("hrk", self.reads_w(B.app(gates, k), rw_w), lambda hrk: B.app(B.const(self.d_le_cancel_add1_r), self.wcnt(gates2, s1, rw_w), self.wcnt(gates, B.succ(s1), rw_w), B.app(B.const(pr.nat_le_trans_d), pr.add(self.wcnt(gates2, s1, rw_w), B.nat_lit(1)), pr.add(self.wcnt(gates, B.succ(s1), rw_w), self.wcnt(gates, B.succ(s1), tw)), pr.add(self.wcnt(gates, B.succ(s1), rw_w), B.nat_lit(1)), pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(self.wcnt(gates2, s1, rw_w), bool_if(B.nat(), B.zero(), B.nat_lit(1), c)), pr.add(self.wcnt(gates, B.succ(s1), rw_w), self.wcnt(gates, B.succ(s1), tw)))), self.reads_b(B.app(gates, k), rw_w), T, B.app(B.const(self.d_reads_b_true), B.app(gates, k), rw_w, hrk), hbase), B.app(B.const(pr.nat_le_mono_add_d), self.wcnt(gates, B.succ(s1), rw_w), self.wcnt(gates, B.succ(s1), rw_w), self.wcnt(gates, B.succ(s1), tw), B.nat_lit(1), B.app(B.const(pr.nat_le_refl_d), self.wcnt(gates, B.succ(s1), rw_w)), B.snd(B.fst(hh)))))),
                                                            B.fst(B.snd(hh)),
                                                        ),
                                                    )
                                                )(
                                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, tw)), wr, rw_w, heq, _lt_2r_tw(n, k, r, hr)),
                                                    B.app(B.const(self.d_wcnt_del_eq_le), n, s1, gates, gates2, k, rw_w, rn, pair_f(pr.nat_le(k, s1), and_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)), B.fst(B.fst(hh)), pair_f(pr.nat_lt(rw_w, tw), self.del_wire_spec(n, gates, k, rw_w, rn, gates2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, tw)), wr, rw_w, heq, _lt_2r_tw(n, k, r, hr)), B.snd(B.snd(hh))))),
                                                ),
                                            ),
                                            B.lam("hne", not_f(B.idf(B.nat(), wr, rw_w)), lambda hne: B.pair(pr.nat_le(self.wcnt(gates2, s1, wr), self.wcnt(gates, B.succ(s1), wr)), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), wr)), B.app(B.const(self.d_wcnt_del_ne_eq), n, s1, gates, gates2, k, rw_w, rn, wr, pair_f(pr.nat_le(k, s1), and_f(pr.nat_lt(wr, tw), and_f(not_f(B.idf(B.nat(), wr, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), B.fst(B.fst(hh)), pair_f(pr.nat_lt(wr, tw), and_f(not_f(B.idf(B.nat(), wr, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)), _lt_2r_tw(n, k, r, hr), pair_f(not_f(B.idf(B.nat(), wr, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2), hne, B.snd(B.snd(hh)))))))),
                                            B.app(B.const(pr.nat_eq_dec_d), wr, rw_w),
                                        )
                                    )(pr.add(B.nat_lit(2), r)),
                                ),
                            ),
                        )
                    )(pr.add(B.nat_lit(2), pr.add(n, k))),
                ),
            ),
        )
        # Drop `F_ge2` by 1 when deleting a constant gate `k` reading `2 + q` whose `wcnt` was `2`!
        self.d_fge2_del_const_drop_q = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("q", B.nat())],
                lambda n, s1, gates, gates2, k, rw_w, rn, q: B.arrow(
                    and_f(
                        and_f(pr.nat_le(k, s1), and_f(pr.nat_lt(rw_w, B.nat_lit(2)), pr.nat_lt(q, n))),
                        and_f(and_f(B.idf(B.nat(), self.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), self.reads_w(B.app(gates, k), pr.add(B.nat_lit(2), q))), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)),
                    ),
                    pr.nat_le(pr.add(self.fge2(n, s1, gates2), B.nat_lit(1)), self.fge2(n, B.succ(s1), gates)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("q", B.nat())],
                lambda n, s1, gates, gates2, k, rw_w, rn, q: B.lam(
                    "hh",
                    and_f(and_f(pr.nat_le(k, s1), and_f(pr.nat_lt(rw_w, B.nat_lit(2)), pr.nat_lt(q, n))), and_f(and_f(B.idf(B.nat(), self.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), self.reads_w(B.app(gates, k), pr.add(B.nat_lit(2), q))), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    lambda hh: (
                        lambda wq, tw: (
                            lambda hne_wq: (
                                lambda hwq2_eq1: B.app(
                                    B.const(self.d_fge2_drop1), n, B.succ(s1), s1, gates, gates2, q,
                                    pair_f(
                                        pr.nat_lt(q, n),
                                        and_f(B.idf(B.bool_t(), self.has_fo2(gates, B.succ(s1), wq), T), B.idf(B.bool_t(), self.has_fo2(gates2, s1, wq), F)),
                                        B.snd(B.snd(B.fst(hh))),
                                        pair_f(
                                            B.idf(B.bool_t(), self.has_fo2(gates, B.succ(s1), wq), T),
                                            B.idf(B.bool_t(), self.has_fo2(gates2, s1, wq), F),
                                            pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.nat_lit(1), u)), self.wcnt(gates, B.succ(s1), wq), B.nat_lit(2), B.fst(B.fst(B.snd(hh)))),
                                            pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.nat_lit(1), u)), self.wcnt(gates2, s1, wq), B.nat_lit(1), hwq2_eq1),
                                        ),
                                    ),
                                    B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, n), lambda hr: B.pair(pr.nat_le(self.wcnt(gates2, s1, pr.add(B.nat_lit(2), r)), self.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), r))), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), pr.add(B.nat_lit(2), r))), B.app(B.const(self.d_wcnt_del_ne_eq), n, s1, gates, gates2, k, rw_w, rn, pr.add(B.nat_lit(2), r), pair_f(pr.nat_le(k, s1), and_f(pr.nat_lt(pr.add(B.nat_lit(2), r), tw), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), B.fst(B.fst(hh)), pair_f(pr.nat_lt(pr.add(B.nat_lit(2), r), tw), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)), _lt_2r_tw(n, k, r, hr), pair_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2), B.lam("heq", B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w), lambda heq: B.app(B.const(ge.d_lt_ne), rw_w, rw_w, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), B.nat_lit(2), rw_w, B.fst(B.snd(B.fst(hh))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), pr.add(B.nat_lit(2), r), rw_w, heq, B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), r)), r, B.refl_f(B.nat(), pr.add(B.nat_lit(2), r))))), B.refl_f(B.nat(), rw_w))), B.snd(B.snd(hh))))))))),
                                )
                            )(
                                B.app(
                                    B.const(pr.nat_succ_inj), self.wcnt(gates2, s1, wq), B.nat_lit(1),
                                    pr.trans(
                                        B.nat(), B.succ(self.wcnt(gates2, s1, wq)), pr.add(self.wcnt(gates2, s1, wq), B.nat_lit(1)), B.nat_lit(2),
                                        pr.sym(B.nat(), pr.add(self.wcnt(gates2, s1, wq), B.nat_lit(1)), B.succ(self.wcnt(gates2, s1, wq)), pr.trans(B.nat(), pr.add(self.wcnt(gates2, s1, wq), B.nat_lit(1)), B.succ(pr.add(self.wcnt(gates2, s1, wq), B.zero())), B.succ(self.wcnt(gates2, s1, wq)), B.app(B.const(rw.d_add_succ_r), self.wcnt(gates2, s1, wq), B.zero()), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(self.wcnt(gates2, s1, wq), B.zero()), self.wcnt(gates2, s1, wq), B.app(B.const(rw.d_add_zero_r), self.wcnt(gates2, s1, wq))))),
                                        pr.trans(
                                            B.nat(), pr.add(self.wcnt(gates2, s1, wq), B.nat_lit(1)), self.wcnt(gates, B.succ(s1), wq), B.nat_lit(2),
                                            pr.trans(B.nat(), pr.add(self.wcnt(gates2, s1, wq), B.nat_lit(1)), pr.add(self.wcnt(gates2, s1, wq), bool_if(B.nat(), B.zero(), B.nat_lit(1), self.reads_b(B.app(gates, k), wq))), self.wcnt(gates, B.succ(s1), wq), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(self.wcnt(gates2, s1, wq), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), T, self.reads_b(B.app(gates, k), wq), pr.sym(B.bool_t(), self.reads_b(B.app(gates, k), wq), T, B.app(B.const(self.d_reads_b_true), B.app(gates, k), wq, B.snd(B.fst(B.snd(hh)))))), B.app(B.const(self.d_wcnt_del_ne_eq), n, s1, gates, gates2, k, rw_w, rn, wq, pair_f(pr.nat_le(k, s1), and_f(pr.nat_lt(wq, tw), and_f(not_f(B.idf(B.nat(), wq, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2))), B.fst(B.fst(hh)), pair_f(pr.nat_lt(wq, tw), and_f(not_f(B.idf(B.nat(), wq, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2)), _lt_2r_tw(n, k, q, B.snd(B.snd(B.fst(hh)))), pair_f(not_f(B.idf(B.nat(), wq, rw_w)), self.del_wire_spec(n, gates, k, rw_w, rn, gates2), hne_wq, B.snd(B.snd(hh))))))),
                                            B.fst(B.fst(B.snd(hh))),
                                        ),
                                    ),
                                )
                            )
                        )(B.lam("heq", B.idf(B.nat(), wq, rw_w), lambda heq: B.app(B.const(ge.d_lt_ne), rw_w, rw_w, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), B.nat_lit(2), rw_w, B.fst(B.snd(B.fst(hh))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), wq, rw_w, heq, B.pair(pr.nat_le(B.nat_lit(2), wq), q, B.refl_f(B.nat(), wq)))), B.refl_f(B.nat(), rw_w))))
                    )(pr.add(B.nat_lit(2), q), pr.add(B.nat_lit(2), pr.add(n, k))),
                ),
            ),
        )


# ---------------------------------------------------------------------------
# Part 3: U2 Packed Rewiring, `wcnt`/`F_ge2` Extras, and Topological `K`-Pin Drainer
# ---------------------------------------------------------------------------

class U2ElimTools:
    """Packed `U2` deletion/substitution combinators, `wcnt` reader extractors, and `d_drain_k_pins`."""

    def __init__(self, fg: Fge2Core, gt: GateElimTools) -> None:
        self.fg = fg
        self.hm = fg.hm
        self.gt = gt
        self.sb = fg.sb
        self.pr = fg.pr
        self.cc = fg.cc
        self.ge = fg.ge
        self.rw = fg.rw
        sb, pr, cc, ge, rw, hm = self.sb, self.pr, self.cc, self.ge, self.rw, self.hm
        F, T = B.false_v(), B.true_v()

        self._init_h2mixed_xor()
        self._init_wcnt_and_fge2_extra()
        self._init_wcnt_readers()
        self._init_kpins_and_drain()

    def _init_h2mixed_xor(self) -> None:
        sb, pr, cc, rw, hm = self.sb, self.pr, self.cc, self.rw, self.hm
        F, T = B.false_v(), B.true_v()

        # `bool_xor fl a = bool_xor fl b -> a = b`
        self.d_xor_inj_r = sb.add_import_def(
            B.pis([("fl", B.bool_t()), ("a", B.bool_t()), ("b", B.bool_t())], lambda fl, a, b: B.arrow(B.idf(B.bool_t(), bool_xor(fl, a), bool_xor(fl, b)), B.idf(B.bool_t(), a, b))),
            B.lams(
                [("fl", B.bool_t()), ("a", B.bool_t()), ("b", B.bool_t())],
                lambda fl, a, b: B.lam(
                    "h", B.idf(B.bool_t(), bool_xor(fl, a), bool_xor(fl, b)),
                    lambda h: pr.trans(
                        B.bool_t(), a, bool_xor(fl, bool_xor(fl, a)), b,
                        pr.sym(B.bool_t(), bool_xor(fl, bool_xor(fl, a)), a, B.app(B.const(self.gt.d_xor_cancel), fl, a)),
                        pr.trans(B.bool_t(), bool_xor(fl, bool_xor(fl, a)), bool_xor(fl, bool_xor(fl, b)), b, pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(fl, u)), bool_xor(fl, a), bool_xor(fl, b), h), B.app(B.const(self.gt.d_xor_cancel), fl, b)),
                    ),
                ),
            ),
        )
        self.xor_fn = lambda fl, f: B.lam("x", cc.assign_ty, lambda x: bool_xor(fl, B.app(f, x)))
        self.d_2mixed_xor = sb.add_import_def(
            B.pis([("n", B.nat()), ("fl", B.bool_t()), ("f", cc.boolfn_ty)], lambda n, fl, f: B.arrow(hm.is_2mixed(n, f), hm.is_2mixed(n, self.xor_fn(fl, f)))),
            B.lams(
                [("n", B.nat()), ("fl", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda n, fl, f: B.lam(
                    "hf", hm.is_2mixed(n, f),
                    lambda hf: B.lams(
                        [("i", B.nat()), ("j", B.nat())],
                        lambda i, j: B.lam(
                            "hij", and_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), i, j)))),
                            lambda hij: B.lams(
                                [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                                lambda a1, b1, a2, b2: B.lam(
                                    "hne", not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                                    lambda hne: (
                                        lambda w: B.pair(
                                            B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(i, j, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), bool_xor(fl, B.app(f, x)), bool_xor(fl, B.app(f, y))))))),
                                            B.fst(w),
                                            B.pair(
                                                B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(i, j, a1, b1, a2, b2, B.fst(w), y), not_f(B.idf(B.bool_t(), bool_xor(fl, B.app(f, B.fst(w))), bool_xor(fl, B.app(f, y)))))),
                                                B.fst(B.snd(w)),
                                                pair_f(
                                                    hm.diff_on_2(i, j, a1, b1, a2, b2, B.fst(w), B.fst(B.snd(w))),
                                                    not_f(B.idf(B.bool_t(), bool_xor(fl, B.app(f, B.fst(w))), bool_xor(fl, B.app(f, B.fst(B.snd(w)))))),
                                                    B.fst(B.snd(B.snd(w))),
                                                    B.lam("h", B.idf(B.bool_t(), bool_xor(fl, B.app(f, B.fst(w))), bool_xor(fl, B.app(f, B.fst(B.snd(w))))), lambda h: B.app(B.snd(B.snd(B.snd(w))), B.app(B.const(self.d_xor_inj_r), fl, B.app(f, B.fst(w)), B.app(f, B.fst(B.snd(w))), h))),
                                                ),
                                            ),
                                        )
                                    )(B.app(hf, i, j, hij, a1, b1, a2, b2, hne)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_h2mixed_xor = sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("fl", B.bool_t()), ("f", cc.boolfn_ty)], lambda d, n, fl, f: B.arrow(hm.is_h2mixed(d, n, f), hm.is_h2mixed(d, n, self.xor_fn(fl, f)))),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("fl", B.bool_t())],
                lambda d, n, fl: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.pi("f", cc.boolfn_ty, lambda f: B.arrow(hm.is_h2mixed(d, nv, f), hm.is_h2mixed(d, nv, self.xor_fn(fl, f))))),
                    B.lam("f", cc.boolfn_ty, lambda f: lam_const(B.unit(), B.tt())),
                    B.lam(
                        "n1", B.nat(),
                        lambda n1: B.lam(
                            "ih", B.pi("f", cc.boolfn_ty, lambda f: B.arrow(hm.is_h2mixed(d, n1, f), hm.is_h2mixed(d, n1, self.xor_fn(fl, f)))),
                            lambda ih: B.lam(
                                "f", cc.boolfn_ty,
                                lambda f: B.lam(
                                    "hf", hm.is_h2mixed(d, B.succ(n1), f),
                                    lambda hf: pair_f(
                                        B.arrow(pr.nat_le(d, B.succ(n1)), hm.is_2mixed(B.succ(n1), self.xor_fn(fl, f))),
                                        B.pi("p", B.nat(), lambda p: B.arrow(pr.nat_lt(p, B.succ(n1)), B.pi("b", B.bool_t(), lambda b: hm.is_h2mixed(d, n1, hm.restrict_fn(self.xor_fn(fl, f), p, b))))),
                                        B.lam("hd", pr.nat_le(d, B.succ(n1)), lambda hd: B.app(B.const(self.d_2mixed_xor), B.succ(n1), fl, f, B.app(B.fst(hf), hd))),
                                        B.lam("p", B.nat(), lambda p: B.lam("hp", pr.nat_lt(p, B.succ(n1)), lambda hp: B.lam("b", B.bool_t(), lambda b: B.app(ih, hm.restrict_fn(f, p, b), B.app(B.snd(hf), p, hp, b))))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )

    def _init_wcnt_and_fge2_extra(self) -> None:
        sb, pr, cc, ge, rw, fg = self.sb, self.pr, self.cc, self.ge, self.rw, self.fg
        F, T = B.false_v(), B.true_v()

        def _mk_reads_b_eq_iff(b1: Expr, b2: Expr, f12: Expr, f21: Expr) -> Expr:
            return pr.bool_cases_eq(
                b1, B.idf(B.bool_t(), b1, b2),
                lambda h1f: pr.bool_cases_eq(b2, B.idf(B.bool_t(), b1, b2), lambda h2f: pr.trans(B.bool_t(), b1, F, b2, h1f, pr.sym(B.bool_t(), b2, F, h2f)), lambda h2t: exfalso_f(B.idf(B.bool_t(), b1, b2), pr.false_ne_true(pr.trans(B.bool_t(), F, b1, T, pr.sym(B.bool_t(), b1, F, h1f), B.app(f21, h2t))))),
                lambda h1t: pr.trans(B.bool_t(), b1, T, b2, h1t, pr.sym(B.bool_t(), b2, T, B.app(f12, h1t))),
            )

        # (1) `reads_b` preservation for `w >= tw` (`w != rw_w`) under `del_wires_at`:
        self.d_del_reads_ge_eq = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty), ("w", B.nat())],
                lambda tw, rw_w, rn, g_old, g_new, w: B.arrow(
                    and_f(pr.nat_le(tw, w), and_f(not_f(B.idf(B.nat(), w, rw_w)), fg.del_wires_at(tw, rw_w, rn, g_old, g_new))),
                    B.idf(B.bool_t(), fg.reads_b(g_new, w), fg.reads_b(g_old, B.succ(w))),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty), ("w", B.nat())],
                lambda tw, rw_w, rn, g_old, g_new, w: B.lam(
                    "hh", and_f(pr.nat_le(tw, w), and_f(not_f(B.idf(B.nat(), w, rw_w)), fg.del_wires_at(tw, rw_w, rn, g_old, g_new))),
                    lambda hh: _mk_reads_b_eq_iff(
                        fg.reads_b(g_new, w), fg.reads_b(g_old, B.succ(w)),
                        B.lam("ht", B.idf(B.bool_t(), fg.reads_b(g_new, w), T), lambda ht: B.app(B.const(fg.d_reads_b_true), g_old, B.succ(w), pr.or_elim(B.idf(B.nat(), B.fst(B.snd(g_new)), w), B.idf(B.nat(), B.snd(B.snd(g_new)), w), fg.reads_w(g_old, B.succ(w)), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g_new)), w), lambda hu: inl_f(B.idf(B.nat(), B.fst(B.snd(g_old)), B.succ(w)), B.idf(B.nat(), B.snd(B.snd(g_old)), B.succ(w)), B.app(B.const(fg.d_remap_eq_inv_ge), tw, rw_w, rn, B.fst(B.snd(g_old)), w, pair_f(pr.nat_le(tw, w), and_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), w)), B.fst(hh), pair_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), w), B.fst(B.snd(hh)), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), B.fst(B.snd(g_new)), w, pr.sym(B.nat(), B.fst(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), B.fst(B.snd(B.snd(hh)))), hu)))))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g_new)), w), lambda hv: inr_f(B.idf(B.nat(), B.fst(B.snd(g_old)), B.succ(w)), B.idf(B.nat(), B.snd(B.snd(g_old)), B.succ(w)), B.app(B.const(fg.d_remap_eq_inv_ge), tw, rw_w, rn, B.snd(B.snd(g_old)), w, pair_f(pr.nat_le(tw, w), and_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), w)), B.fst(hh), pair_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), w), B.fst(B.snd(hh)), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), B.snd(B.snd(g_new)), w, pr.sym(B.nat(), B.snd(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), B.snd(B.snd(B.snd(hh)))), hv)))))), B.app(B.const(fg.d_reads_b_sound), g_new, w, ht)))),
                        B.lam("ht", B.idf(B.bool_t(), fg.reads_b(g_old, B.succ(w)), T), lambda ht: B.app(B.const(fg.d_reads_b_true), g_new, w, pr.or_elim(B.idf(B.nat(), B.fst(B.snd(g_old)), B.succ(w)), B.idf(B.nat(), B.snd(B.snd(g_old)), B.succ(w)), fg.reads_w(g_new, w), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g_old)), B.succ(w)), lambda hu: inl_f(B.idf(B.nat(), B.fst(B.snd(g_new)), w), B.idf(B.nat(), B.snd(B.snd(g_new)), w), pr.trans(B.nat(), B.fst(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), w, B.fst(B.snd(B.snd(hh))), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.succ(w))), w, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u))), B.fst(B.snd(g_old)), B.succ(w), hu), B.app(B.const(fg.d_remap_fst_succ_ge), tw, rw_w, rn, w, B.fst(hh)))))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g_old)), B.succ(w)), lambda hv: inr_f(B.idf(B.nat(), B.fst(B.snd(g_new)), w), B.idf(B.nat(), B.snd(B.snd(g_new)), w), pr.trans(B.nat(), B.snd(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), w, B.snd(B.snd(B.snd(hh))), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.succ(w))), w, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u))), B.snd(B.snd(g_old)), B.succ(w), hv), B.app(B.const(fg.d_remap_fst_succ_ge), tw, rw_w, rn, w, B.fst(hh)))))), B.app(B.const(fg.d_reads_b_sound), g_old, B.succ(w), ht)))),
                    ),
                ),
            ),
        )
        # Helper: if `u < w` and `v < w`, then `reads_b (op, (u, v)) w = F`!
        self.d_reads_b_false_of_lt = sb.add_import_def(
            B.pis([("g", cc.gate_ty), ("w", B.nat())], lambda g, w: B.arrow(and_f(pr.nat_lt(B.fst(B.snd(g)), w), pr.nat_lt(B.snd(B.snd(g)), w)), B.idf(B.bool_t(), fg.reads_b(g, w), F))),
            B.lams(
                [("g", cc.gate_ty), ("w", B.nat())],
                lambda g, w: B.lam(
                    "hlt", and_f(pr.nat_lt(B.fst(B.snd(g)), w), pr.nat_lt(B.snd(B.snd(g)), w)),
                    lambda hlt: pr.bool_cases_eq(
                        fg.reads_b(g, w), B.idf(B.bool_t(), fg.reads_b(g, w), F),
                        lambda hf: hf,
                        lambda ht: exfalso_f(B.idf(B.bool_t(), fg.reads_b(g, w), F), pr.or_elim(B.idf(B.nat(), B.fst(B.snd(g)), w), B.idf(B.nat(), B.snd(B.snd(g)), w), B.empty(), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g)), w), lambda hu: B.app(B.const(ge.d_lt_ne), B.fst(B.snd(g)), w, B.fst(hlt), hu)), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g)), w), lambda hv: B.app(B.const(ge.d_lt_ne), B.snd(B.snd(g)), w, B.snd(hlt), hv)), B.app(B.const(fg.d_reads_b_sound), g, w, ht))),
                    ),
                ),
            ),
        )
        # Prefix `wcnt` = 0 for `m <= k`, `acyclic`, `2+n+m <= w`:
        self.d_wcnt_zero_of_acyc = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty), ("m", B.nat()), ("w", B.nat())],
                lambda n, s, gates, m, w: B.arrow(
                    and_f(B.app(B.const(cc.acyclic_d), n, s, gates), and_f(pr.nat_le(m, s), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, m)), w))),
                    B.idf(B.nat(), fg.wcnt(gates, m, w), B.zero()),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty), ("m", B.nat()), ("w", B.nat())],
                lambda n, s, gates, m, w: B.nat_rec(
                    B.lam("mv", B.nat(), lambda mv: B.arrow(and_f(B.app(B.const(cc.acyclic_d), n, s, gates), and_f(pr.nat_le(mv, s), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, mv)), w))), B.idf(B.nat(), fg.wcnt(gates, mv, w), B.zero()))),
                    lam_const(and_f(B.app(B.const(cc.acyclic_d), n, s, gates), and_f(pr.nat_le(B.zero(), s), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, B.zero())), w))), B.refl_f(B.nat(), B.zero())),
                    B.lam(
                        "j", B.nat(),
                        lambda j: B.lam(
                            "ih", B.arrow(and_f(B.app(B.const(cc.acyclic_d), n, s, gates), and_f(pr.nat_le(j, s), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, j)), w))), B.idf(B.nat(), fg.wcnt(gates, j, w), B.zero())),
                            lambda ih: B.lam(
                                "hh", and_f(B.app(B.const(cc.acyclic_d), n, s, gates), and_f(pr.nat_le(B.succ(j), s), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, B.succ(j))), w))),
                                lambda hh: (
                                    lambda hle_nj, hacyc_j, hrf: pr.trans(
                                        B.nat(),
                                        pr.add(fg.wcnt(gates, j, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, j), w))),
                                        pr.add(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, j), w))),
                                        B.zero(),
                                        pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, j), w)))), fg.wcnt(gates, j, w), B.zero(), B.app(ih, pair_f(B.app(B.const(cc.acyclic_d), n, s, gates), and_f(pr.nat_le(j, s), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, j)), w)), B.fst(hh), pair_f(pr.nat_le(j, s), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, j)), w), B.app(B.const(pr.nat_le_trans_d), j, B.succ(j), s, B.app(B.const(rw.d_le_succ_self), j), B.fst(B.snd(hh))), hle_nj)))),
                                        pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), B.zero(), B.nat_lit(1), c)), fg.reads_b(B.app(gates, j), w), F, hrf),
                                    )
                                )(
                                    B.app(B.const(pr.nat_le_trans_d), pr.add(B.nat_lit(2), pr.add(n, j)), pr.add(B.nat_lit(2), pr.add(n, B.succ(j))), w, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, j), pr.add(n, B.succ(j)), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, j, B.succ(j), B.app(B.const(pr.nat_le_refl_d), n), B.app(B.const(rw.d_le_succ_self), j))), B.snd(B.snd(hh))),
                                    B.app(B.fst(hh), j, B.fst(B.snd(hh))),
                                    B.app(B.const(self.d_reads_b_false_of_lt), B.app(gates, j), w, pair_f(pr.nat_lt(B.fst(B.snd(B.app(gates, j))), w), pr.nat_lt(B.snd(B.snd(B.app(gates, j))), w), B.app(B.const(pr.nat_le_trans_d), B.succ(B.fst(B.snd(B.app(gates, j)))), pr.add(B.nat_lit(2), pr.add(n, j)), w, B.fst(B.app(B.fst(hh), j, B.fst(B.snd(hh)))), B.app(B.const(pr.nat_le_trans_d), pr.add(B.nat_lit(2), pr.add(n, j)), pr.add(B.nat_lit(2), pr.add(n, B.succ(j))), w, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, j), pr.add(n, B.succ(j)), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, j, B.succ(j), B.app(B.const(pr.nat_le_refl_d), n), B.app(B.const(rw.d_le_succ_self), j))), B.snd(B.snd(hh)))), B.app(B.const(pr.nat_le_trans_d), B.succ(B.snd(B.snd(B.app(gates, j)))), pr.add(B.nat_lit(2), pr.add(n, j)), w, B.snd(B.app(B.fst(hh), j, B.fst(B.snd(hh)))), B.app(B.const(pr.nat_le_trans_d), pr.add(B.nat_lit(2), pr.add(n, j)), pr.add(B.nat_lit(2), pr.add(n, B.succ(j))), w, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, j), pr.add(n, B.succ(j)), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, j, B.succ(j), B.app(B.const(pr.nat_le_refl_d), n), B.app(B.const(rw.d_le_succ_self), j))), B.snd(B.snd(hh)))))),
                                ),
                            ),
                        ),
                    ),
                    m,
                ),
            ),
        )
        # Full `wcnt` identity for `w >= 2+n+k` (wire ABOVE deleted gate `k`, e.g. `w = 2+n+(g-1)` for `g > k`!):
        # `acyclic gates /\ acyclic gates2 /\ k <= s1 /\ tw <= w /\ rw_w < tw /\ del_wire_spec -> wcnt gates2 s1 w = wcnt gates (succ s1) (succ w)`!
        self.d_wcnt_del_ge_eq = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda n, s1, gates, gates2, k, rw_w, rn, w: B.arrow(
                    and_f(
                        and_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), gates), B.app(B.const(cc.acyclic_d), n, s1, gates2)),
                        and_f(pr.nat_le(k, s1), and_f(pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, k)), w), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2)))),
                    ),
                    B.idf(B.nat(), fg.wcnt(gates2, s1, w), fg.wcnt(gates, B.succ(s1), B.succ(w))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda n, s1, gates, gates2, k, rw_w, rn, w: B.lam(
                    "hh",
                    and_f(and_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), gates), B.app(B.const(cc.acyclic_d), n, s1, gates2)), and_f(pr.nat_le(k, s1), and_f(pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, k)), w), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))))),
                    lambda hh: (
                        lambda tw, hne_rw: B.app(
                            B.nat_rec(
                                B.lam("mv", B.nat(), lambda mv: B.arrow(and_f(pr.nat_le(k, mv), pr.nat_le(mv, s1)), B.idf(B.nat(), fg.wcnt(gates2, mv, w), fg.wcnt(gates, B.succ(mv), B.succ(w))))),
                                B.lam(
                                    "hm", and_f(pr.nat_le(k, B.zero()), pr.nat_le(B.zero(), s1)),
                                    lambda hm0: pr.sym(
                                        B.nat(), fg.wcnt(gates, B.nat_lit(1), B.succ(w)), B.zero(),
                                        B.app(
                                            B.const(self.d_wcnt_zero_of_acyc), n, B.succ(s1), gates, B.nat_lit(1), B.succ(w),
                                            pair_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), gates), and_f(pr.nat_le(B.nat_lit(1), B.succ(s1)), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, B.nat_lit(1))), B.succ(w))), B.fst(B.fst(hh)), pair_f(pr.nat_le(B.nat_lit(1), B.succ(s1)), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, B.nat_lit(1))), B.succ(w)), B.pair(pr.nat_le(B.nat_lit(1), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.succ(w))), B.succ(pr.add(B.nat_lit(2), pr.add(n, B.zero()))), pr.add(B.nat_lit(2), pr.add(n, B.nat_lit(1))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.nat_lit(1))), B.succ(pr.add(B.nat_lit(2), pr.add(n, B.zero()))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), pr.add(n, B.nat_lit(1)), B.succ(pr.add(n, B.zero())), B.app(B.const(rw.d_add_succ_r), n, B.zero()))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())), w, pr.nat_le_const(1, 1), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, u)), w)), k, B.zero(), B.app(B.const(fg.d_le_zero_eq), k, B.fst(hm0)), B.fst(B.snd(B.snd(hh)))))))),
                                        ),
                                    ),
                                ),
                                B.lam(
                                    "j", B.nat(),
                                    lambda j: B.lam(
                                        "ih", B.arrow(and_f(pr.nat_le(k, j), pr.nat_le(j, s1)), B.idf(B.nat(), fg.wcnt(gates2, j, w), fg.wcnt(gates, B.succ(j), B.succ(w)))),
                                        lambda ih: B.lam(
                                            "hm", and_f(pr.nat_le(k, B.succ(j)), pr.nat_le(B.succ(j), s1)),
                                            lambda hm: pr.or_elim(
                                                B.idf(B.nat(), k, B.succ(j)), not_f(B.idf(B.nat(), k, B.succ(j))),
                                                B.idf(B.nat(), fg.wcnt(gates2, B.succ(j), w), fg.wcnt(gates, B.succ(B.succ(j)), B.succ(w))),
                                                # `k == succ j`: BOTH sides are 0 by `d_wcnt_zero_of_acyc`!
                                                B.lam(
                                                    "heq", B.idf(B.nat(), k, B.succ(j)),
                                                    lambda heq: pr.trans(
                                                        B.nat(), fg.wcnt(gates2, B.succ(j), w), B.zero(), fg.wcnt(gates, B.succ(B.succ(j)), B.succ(w)),
                                                        B.app(B.const(self.d_wcnt_zero_of_acyc), n, s1, gates2, B.succ(j), w, pair_f(B.app(B.const(cc.acyclic_d), n, s1, gates2), and_f(pr.nat_le(B.succ(j), s1), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, B.succ(j))), w)), B.snd(B.fst(hh)), pair_f(pr.nat_le(B.succ(j), s1), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, B.succ(j))), w), B.snd(hm), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, u)), w)), k, B.succ(j), heq, B.fst(B.snd(B.snd(hh))))))),
                                                        pr.sym(B.nat(), fg.wcnt(gates, B.succ(B.succ(j)), B.succ(w)), B.zero(), B.app(B.const(self.d_wcnt_zero_of_acyc), n, B.succ(s1), gates, B.succ(B.succ(j)), B.succ(w), pair_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), gates), and_f(pr.nat_le(B.succ(B.succ(j)), B.succ(s1)), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, B.succ(B.succ(j)))), B.succ(w))), B.fst(B.fst(hh)), pair_f(pr.nat_le(B.succ(B.succ(j)), B.succ(s1)), pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, B.succ(B.succ(j)))), B.succ(w)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), B.succ(j), s1, pr.nat_le_const(1, 1), B.snd(hm)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.succ(w))), B.succ(pr.add(B.nat_lit(2), pr.add(n, B.succ(j)))), pr.add(B.nat_lit(2), pr.add(n, B.succ(B.succ(j)))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(B.succ(j)))), B.succ(pr.add(B.nat_lit(2), pr.add(n, B.succ(j)))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), pr.add(n, B.succ(B.succ(j))), B.succ(pr.add(n, B.succ(j))), B.app(B.const(rw.d_add_succ_r), n, B.succ(j)))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.succ(j))), w, pr.nat_le_const(1, 1), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, u)), w)), k, B.succ(j), heq, B.fst(B.snd(B.snd(hh)))))))))),
                                                    ),
                                                ),
                                                # `k != succ j` -> `k <= j`: use `ih` + `d_del_reads_ge_eq`!
                                                B.lam(
                                                    "hne", not_f(B.idf(B.nat(), k, B.succ(j))),
                                                    lambda hne: (
                                                        lambda hkj: pr.trans(
                                                            B.nat(),
                                                            pr.add(fg.wcnt(gates2, j, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates2, j), w))),
                                                            pr.add(fg.wcnt(gates, B.succ(j), B.succ(w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates2, j), w))),
                                                            pr.add(fg.wcnt(gates, B.succ(j), B.succ(w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, B.succ(j)), B.succ(w)))),
                                                            pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates2, j), w)))), fg.wcnt(gates2, j, w), fg.wcnt(gates, B.succ(j), B.succ(w)), B.app(ih, pair_f(pr.nat_le(k, j), pr.nat_le(j, s1), hkj, B.app(B.const(pr.nat_le_trans_d), j, B.succ(j), s1, B.app(B.const(rw.d_le_succ_self), j), B.snd(hm))))),
                                                            pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(fg.wcnt(gates, B.succ(j), B.succ(w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), fg.reads_b(B.app(gates2, j), w), fg.reads_b(B.app(gates, B.succ(j)), B.succ(w)), B.app(B.const(self.d_del_reads_ge_eq), tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j), w, pair_f(pr.nat_le(tw, w), and_f(not_f(B.idf(B.nat(), w, rw_w)), fg.del_wires_at(tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j))), B.fst(B.snd(B.snd(hh))), pair_f(not_f(B.idf(B.nat(), w, rw_w)), fg.del_wires_at(tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j)), hne_rw, B.app(B.snd(B.snd(B.snd(B.snd(B.snd(hh))))), j, hkj))))),
                                                        )
                                                    )(B.app(B.const(pr.nat_le_pred_both_d), k, j, B.app(B.const(rw.d_lt_of_lt_succ_ne), k, B.succ(j), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k, B.succ(j), pr.nat_le_const(1, 1), B.fst(hm)), B.app(B.const(rw.d_eq_b_false_of_ne), k, B.succ(j), hne)))),
                                                ),
                                                B.app(B.const(pr.nat_eq_dec_d), k, B.succ(j)),
                                            ),
                                        ),
                                    ),
                                ),
                                s1,
                            ),
                            pair_f(pr.nat_le(k, s1), pr.nat_le(s1, s1), B.fst(B.snd(hh)), B.app(B.const(pr.nat_le_refl_d), s1)),
                        )
                    )(pr.add(B.nat_lit(2), pr.add(n, k)), B.lam("heq", B.idf(B.nat(), w, rw_w), lambda heq: B.app(B.const(ge.d_lt_ne), rw_w, rw_w, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, B.fst(B.snd(B.snd(B.snd(hh)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, k)), u)), w, rw_w, heq, B.fst(B.snd(B.snd(hh))))), B.refl_f(B.nat(), rw_w)))),
                ),
            ),
        )

        # (2) `d_fge2_del_not_in` (`2 + n <= rw_w`, gate wire!) and `d_fge2_del_already_fo2` (`has_fo2(rw_w) = T`):
        def _lt_2r_tw(n: Expr, k: Expr, r: Expr, hr: Expr) -> Expr:
            return B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(r), pr.add(n, k), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_trans_d), B.succ(r), n, pr.add(n, k), hr, B.pair(pr.nat_le(n, pr.add(n, k)), k, B.refl_f(B.nat(), pr.add(n, k)))))

        self.d_fge2_del_not_in = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: B.arrow(
                    and_f(pr.nat_le(k, s1), and_f(pr.nat_le(pr.add(B.nat_lit(2), n), rw_w), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    pr.nat_le(fg.fge2(n, s1, gates2), fg.fge2(n, B.succ(s1), gates)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: B.lam(
                    "hh", and_f(pr.nat_le(k, s1), and_f(pr.nat_le(pr.add(B.nat_lit(2), n), rw_w), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    lambda hh: B.app(
                        B.const(fg.d_fge2_mono), n, B.succ(s1), s1, gates, gates2,
                        B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, n), lambda hr: B.pair(pr.nat_le(fg.wcnt(gates2, s1, pr.add(B.nat_lit(2), r)), fg.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), r))), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, k), pr.add(B.nat_lit(2), r))), B.app(B.const(fg.d_wcnt_del_ne_eq), n, s1, gates, gates2, k, rw_w, rn, pr.add(B.nat_lit(2), r), pair_f(pr.nat_le(k, s1), and_f(pr.nat_lt(pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))), B.fst(hh), pair_f(pr.nat_lt(pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2)), _lt_2r_tw(n, k, r, hr), pair_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2), B.lam("heq", B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w), lambda heq: B.app(B.const(ge.d_lt_ne), rw_w, rw_w, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), pr.add(B.nat_lit(2), n), rw_w, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, pr.add(B.nat_lit(2), n))), pr.add(B.nat_lit(2), r), rw_w, heq, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(r), n, pr.nat_le_const(2, 2), hr)), B.fst(B.snd(hh))), B.refl_f(B.nat(), rw_w))), B.snd(B.snd(hh))))))))),
                    ),
                ),
            ),
        )
        # `d_fge2_del_already_fo2`: if `has_fo2 gates (succ s1) rw_w = T`, then `fge2 n s1 gates2 <= fge2 n (succ s1) gates`!
        self.d_fge2_del_already_fo2 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: B.arrow(
                    and_f(pr.nat_le(k, s1), and_f(B.idf(B.bool_t(), fg.has_fo2(gates, B.succ(s1), rw_w), T), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    pr.nat_le(fg.fge2(n, s1, gates2), fg.fge2(n, B.succ(s1), gates)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, gates2, k, rw_w, rn: B.lam(
                    "hh", and_f(pr.nat_le(k, s1), and_f(B.idf(B.bool_t(), fg.has_fo2(gates, B.succ(s1), rw_w), T), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    lambda hh: B.app(
                        B.nat_rec(
                            B.lam("nv", B.nat(), lambda nv: B.arrow(pr.nat_le(nv, n), pr.nat_le(fg.fge2(nv, s1, gates2), fg.fge2(nv, B.succ(s1), gates)))),
                            lam_const(pr.nat_le(B.zero(), n), pr.nat_le_const(0, 0)),
                            B.lam(
                                "r", B.nat(),
                                lambda r: B.lam(
                                    "ih", B.arrow(pr.nat_le(r, n), pr.nat_le(fg.fge2(r, s1, gates2), fg.fge2(r, B.succ(s1), gates))),
                                    lambda ih: B.lam(
                                        "hr", pr.nat_lt(r, n),
                                        lambda hr: (
                                            lambda wr: B.app(
                                                B.const(pr.nat_le_mono_add_d),
                                                fg.fge2(r, s1, gates2), fg.fge2(r, B.succ(s1), gates),
                                                bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(gates2, s1, wr)),
                                                bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(gates, B.succ(s1), wr)),
                                                B.app(ih, B.app(B.const(pr.nat_le_trans_d), r, B.succ(r), n, B.app(B.const(rw.d_le_succ_self), r), hr)),
                                                pr.or_elim(
                                                    B.idf(B.nat(), wr, rw_w), not_f(B.idf(B.nat(), wr, rw_w)),
                                                    pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(gates2, s1, wr)), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(gates, B.succ(s1), wr))),
                                                    B.lam("heq", B.idf(B.nat(), wr, rw_w), lambda heq: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(gates2, s1, wr)), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), T, fg.has_fo2(gates, B.succ(s1), wr), pr.sym(B.bool_t(), fg.has_fo2(gates, B.succ(s1), wr), T, pr.trans(B.bool_t(), fg.has_fo2(gates, B.succ(s1), wr), fg.has_fo2(gates, B.succ(s1), rw_w), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: fg.has_fo2(gates, B.succ(s1), u)), wr, rw_w, heq), B.fst(B.snd(hh)))), B.app(B.const(fg.d_bool_ind_le1), fg.has_fo2(gates2, s1, wr)))),
                                                    B.lam("hne", not_f(B.idf(B.nat(), wr, rw_w)), lambda hne: B.app(B.const(fg.d_bool_ind_mono), fg.has_fo2(gates2, s1, wr), fg.has_fo2(gates, B.succ(s1), wr), B.app(B.const(fg.d_has_fo2_mono), fg.wcnt(gates2, s1, wr), fg.wcnt(gates, B.succ(s1), wr), B.pair(pr.nat_le(fg.wcnt(gates2, s1, wr), fg.wcnt(gates, B.succ(s1), wr)), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, k), wr)), B.app(B.const(fg.d_wcnt_del_ne_eq), n, s1, gates, gates2, k, rw_w, rn, wr, pair_f(pr.nat_le(k, s1), and_f(pr.nat_lt(wr, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), wr, rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))), B.fst(hh), pair_f(pr.nat_lt(wr, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(not_f(B.idf(B.nat(), wr, rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2)), _lt_2r_tw(n, k, r, hr), pair_f(not_f(B.idf(B.nat(), wr, rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2), hne, B.snd(B.snd(hh)))))))))),
                                                    B.app(B.const(pr.nat_eq_dec_d), wr, rw_w),
                                                ),
                                            )
                                        )(pr.add(B.nat_lit(2), r)),
                                    ),
                                ),
                            ),
                            n,
                        ),
                        B.app(B.const(pr.nat_le_refl_d), n),
                    ),
                ),
            ),
        )

        # (3) `d_fge2_drop2` + `d_fge2_del_const_drop2` (drops `F_ge2` by `2` when dead `g0` drops BOTH `p` and `q` `2 -> 1`!):
        d_fge2_drop2_hit = sb.add_import_def(
            B.pis(
                [("f1", B.nat()), ("f2", B.nat()), ("b1", B.bool_t()), ("b2", B.bool_t())],
                lambda f1, f2, b1, b2: B.arrow(
                    and_f(pr.nat_le(pr.add(f2, B.nat_lit(1)), f1), and_f(B.idf(B.bool_t(), b1, T), B.idf(B.bool_t(), b2, F))),
                    pr.nat_le(pr.add(pr.add(f2, bool_if(B.nat(), B.zero(), B.nat_lit(1), b2)), B.nat_lit(2)), pr.add(f1, bool_if(B.nat(), B.zero(), B.nat_lit(1), b1))),
                ),
            ),
            B.lams(
                [("f1", B.nat()), ("f2", B.nat()), ("b1", B.bool_t()), ("b2", B.bool_t())],
                lambda f1, f2, b1, b2: B.lam(
                    "h", and_f(pr.nat_le(pr.add(f2, B.nat_lit(1)), f1), and_f(B.idf(B.bool_t(), b1, T), B.idf(B.bool_t(), b2, F))),
                    lambda h: pr.transport(
                        B.bool_t(), B.lam("u", B.bool_t(), lambda u: pr.nat_le(pr.add(pr.add(f2, bool_if(B.nat(), B.zero(), B.nat_lit(1), u)), B.nat_lit(2)), pr.add(f1, bool_if(B.nat(), B.zero(), B.nat_lit(1), b1)))),
                        F, b2, pr.sym(B.bool_t(), b2, F, B.snd(B.snd(h))),
                        pr.transport(
                            B.bool_t(), B.lam("u", B.bool_t(), lambda u: pr.nat_le(pr.add(pr.add(f2, B.zero()), B.nat_lit(2)), pr.add(f1, bool_if(B.nat(), B.zero(), B.nat_lit(1), u)))),
                            T, b1, pr.sym(B.bool_t(), b1, T, B.fst(B.snd(h))),
                            pr.transport(
                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(f1, B.nat_lit(1)))),
                                pr.add(pr.add(f2, B.nat_lit(1)), B.nat_lit(1)), pr.add(pr.add(f2, B.zero()), B.nat_lit(2)),
                                pr.trans(B.nat(), pr.add(pr.add(f2, B.nat_lit(1)), B.nat_lit(1)), pr.add(f2, B.nat_lit(2)), pr.add(pr.add(f2, B.zero()), B.nat_lit(2)), B.app(B.const(pr.nat_add_assoc), f2, B.nat_lit(1), B.nat_lit(1)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, B.nat_lit(2))), f2, pr.add(f2, B.zero()), pr.sym(B.nat(), pr.add(f2, B.zero()), f2, B.app(B.const(rw.d_add_zero_r), f2)))),
                                B.app(B.const(pr.nat_le_mono_add_d), pr.add(f2, B.nat_lit(1)), f1, B.nat_lit(1), B.nat_lit(1), B.fst(h), pr.nat_le_const(1, 1)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_fge2_drop2 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("p", B.nat()), ("q", B.nat())],
                lambda n, s1, s2, g1, g2, p, q: B.arrow(
                    and_f(
                        and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), p)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), p)), F))),
                        and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F)),
                    ),
                    B.arrow(
                        B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, n), pr.nat_le(fg.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), fg.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))),
                        pr.nat_le(pr.add(fg.fge2(n, s2, g2), B.nat_lit(2)), fg.fge2(n, s1, g1)),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("p", B.nat()), ("q", B.nat())],
                lambda n, s1, s2, g1, g2, p, q: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.arrow(and_f(and_f(and_f(pr.nat_lt(p, nv), and_f(pr.nat_lt(q, nv), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), p)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), p)), F))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F))), B.arrow(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, nv), pr.nat_le(fg.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), fg.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), pr.nat_le(pr.add(fg.fge2(nv, s2, g2), B.nat_lit(2)), fg.fge2(nv, s1, g1))))),
                    B.lam("hh", and_f(and_f(and_f(pr.nat_lt(p, B.zero()), and_f(pr.nat_lt(q, B.zero()), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), p)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), p)), F))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F))), lambda hh: lam_const(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, B.zero()), pr.nat_le(fg.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), fg.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), exfalso_f(pr.nat_le(B.nat_lit(2), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), p, B.fst(B.fst(B.fst(hh))))))),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(and_f(and_f(and_f(pr.nat_lt(p, k), and_f(pr.nat_lt(q, k), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), p)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), p)), F))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F))), B.arrow(B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, k), pr.nat_le(fg.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), fg.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))), pr.nat_le(pr.add(fg.fge2(k, s2, g2), B.nat_lit(2)), fg.fge2(k, s1, g1)))),
                            lambda ih: B.lam(
                                "hh", and_f(and_f(and_f(pr.nat_lt(p, B.succ(k)), and_f(pr.nat_lt(q, B.succ(k)), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), p)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), p)), F))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F))),
                                lambda hh: B.lam(
                                    "hpw", B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, B.succ(k)), pr.nat_le(fg.wcnt(g2, s2, pr.add(B.nat_lit(2), r)), fg.wcnt(g1, s1, pr.add(B.nat_lit(2), r))))),
                                    lambda hpw: (
                                        lambda wk, b2k, b1k, hpw_k: pr.or_elim(
                                            B.idf(B.nat(), p, k), not_f(B.idf(B.nat(), p, k)),
                                            pr.nat_le(pr.add(pr.add(fg.fge2(k, s2, g2), b2k), B.nat_lit(2)), pr.add(fg.fge2(k, s1, g1), b1k)),
                                            B.lam(
                                                "hpk", B.idf(B.nat(), p, k),
                                                lambda hpk: B.app(
                                                    B.const(d_fge2_drop2_hit), fg.fge2(k, s1, g1), fg.fge2(k, s2, g2), fg.has_fo2(g1, s1, wk), fg.has_fo2(g2, s2, wk),
                                                    pair_f(
                                                        pr.nat_le(pr.add(fg.fge2(k, s2, g2), B.nat_lit(1)), fg.fge2(k, s1, g1)),
                                                        and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, wk), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, wk), F)),
                                                        B.app(B.const(fg.d_fge2_drop1), k, s1, s2, g1, g2, q, pair_f(pr.nat_lt(q, k), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F)), B.app(B.const(rw.d_lt_of_lt_succ_ne), q, k, B.fst(B.snd(B.fst(B.fst(hh)))), B.app(B.const(rw.d_eq_b_false_of_ne), q, k, B.lam("h", B.idf(B.nat(), q, k), lambda h: B.app(B.snd(B.snd(B.fst(B.fst(hh)))), pr.trans(B.nat(), p, k, q, hpk, pr.sym(B.nat(), q, k, h)))))), B.snd(hh)), hpw_k),
                                                        pair_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, wk), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, wk), F), pr.trans(B.bool_t(), fg.has_fo2(g1, s1, wk), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), p)), T, pr.cong(B.nat(), B.bool_t(), B.lam("v", B.nat(), lambda v: fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), v))), k, p, pr.sym(B.nat(), p, k, hpk)), B.fst(B.snd(B.fst(hh)))), pr.trans(B.bool_t(), fg.has_fo2(g2, s2, wk), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), p)), F, pr.cong(B.nat(), B.bool_t(), B.lam("v", B.nat(), lambda v: fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), v))), k, p, pr.sym(B.nat(), p, k, hpk)), B.snd(B.snd(B.fst(hh))))),
                                                    ),
                                                ),
                                            ),
                                            B.lam(
                                                "hpne", not_f(B.idf(B.nat(), p, k)),
                                                lambda hpne: (
                                                    lambda hpk_lt: pr.or_elim(
                                                        B.idf(B.nat(), q, k), not_f(B.idf(B.nat(), q, k)),
                                                        pr.nat_le(pr.add(pr.add(fg.fge2(k, s2, g2), b2k), B.nat_lit(2)), pr.add(fg.fge2(k, s1, g1), b1k)),
                                                        B.lam(
                                                            "hqk", B.idf(B.nat(), q, k),
                                                            lambda hqk: B.app(
                                                                B.const(d_fge2_drop2_hit), fg.fge2(k, s1, g1), fg.fge2(k, s2, g2), fg.has_fo2(g1, s1, wk), fg.has_fo2(g2, s2, wk),
                                                                pair_f(
                                                                    pr.nat_le(pr.add(fg.fge2(k, s2, g2), B.nat_lit(1)), fg.fge2(k, s1, g1)),
                                                                    and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, wk), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, wk), F)),
                                                                    B.app(B.const(fg.d_fge2_drop1), k, s1, s2, g1, g2, p, pair_f(pr.nat_lt(p, k), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), p)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), p)), F)), hpk_lt, B.snd(B.fst(hh))), hpw_k),
                                                                    pair_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, wk), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, wk), F), pr.trans(B.bool_t(), fg.has_fo2(g1, s1, wk), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T, pr.cong(B.nat(), B.bool_t(), B.lam("v", B.nat(), lambda v: fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), v))), k, q, pr.sym(B.nat(), q, k, hqk)), B.fst(B.snd(hh))), pr.trans(B.bool_t(), fg.has_fo2(g2, s2, wk), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F, pr.cong(B.nat(), B.bool_t(), B.lam("v", B.nat(), lambda v: fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), v))), k, q, pr.sym(B.nat(), q, k, hqk)), B.snd(B.snd(hh)))),
                                                                ),
                                                            ),
                                                        ),
                                                        B.lam(
                                                            "hqne", not_f(B.idf(B.nat(), q, k)),
                                                            lambda hqne: pr.transport(
                                                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(fg.fge2(k, s1, g1), b1k))),
                                                                pr.add(pr.add(fg.fge2(k, s2, g2), B.nat_lit(2)), b2k), pr.add(pr.add(fg.fge2(k, s2, g2), b2k), B.nat_lit(2)),
                                                                B.app(B.const(fg.d_add_rswap), fg.fge2(k, s2, g2), B.nat_lit(2), b2k),
                                                                B.app(
                                                                    B.const(pr.nat_le_mono_add_d), pr.add(fg.fge2(k, s2, g2), B.nat_lit(2)), fg.fge2(k, s1, g1), b2k, b1k,
                                                                    B.app(ih, pair_f(and_f(and_f(pr.nat_lt(p, k), and_f(pr.nat_lt(q, k), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), p)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), p)), F))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), q)), F)), pair_f(and_f(pr.nat_lt(p, k), and_f(pr.nat_lt(q, k), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.bool_t(), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), p)), T), B.idf(B.bool_t(), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), p)), F)), pair_f(pr.nat_lt(p, k), and_f(pr.nat_lt(q, k), not_f(B.idf(B.nat(), p, q))), hpk_lt, pair_f(pr.nat_lt(q, k), not_f(B.idf(B.nat(), p, q)), B.app(B.const(rw.d_lt_of_lt_succ_ne), q, k, B.fst(B.snd(B.fst(B.fst(hh)))), B.app(B.const(rw.d_eq_b_false_of_ne), q, k, hqne)), B.snd(B.snd(B.fst(B.fst(hh)))))), B.snd(B.fst(hh))), B.snd(hh)), hpw_k),
                                                                    B.app(B.const(fg.d_bool_ind_mono), fg.has_fo2(g2, s2, wk), fg.has_fo2(g1, s1, wk), B.app(B.const(fg.d_has_fo2_mono), fg.wcnt(g2, s2, wk), fg.wcnt(g1, s1, wk), B.app(hpw, k, B.app(B.const(pr.nat_le_refl_d), B.succ(k))))),
                                                                ),
                                                            ),
                                                        ),
                                                        B.app(B.const(pr.nat_eq_dec_d), q, k),
                                                    )
                                                )(B.app(B.const(rw.d_lt_of_lt_succ_ne), p, k, B.fst(B.fst(B.fst(hh))), B.app(B.const(rw.d_eq_b_false_of_ne), p, k, hpne))),
                                            ),
                                            B.app(B.const(pr.nat_eq_dec_d), p, k),
                                        )
                                    )(pr.add(B.nat_lit(2), k), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(g2, s2, pr.add(B.nat_lit(2), k))), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(g1, s1, pr.add(B.nat_lit(2), k))), B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, k), lambda hr: B.app(hpw, r, B.app(B.const(pr.nat_le_succ_r_d), B.succ(r), k, hr))))),
                                ),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )
        # Drop `F_ge2` by 2 when deleting const/dead gate `k` (`rw_w < 2`) reading distinct `2+p, 2+q` with `wcnt = 2`!
        self.d_fge2_del_const_drop2 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("p", B.nat()), ("q", B.nat())],
                lambda n, s1, gates, gates2, k, rw_w, rn, p, q: B.arrow(
                    and_f(
                        and_f(pr.nat_le(k, s1), and_f(pr.nat_lt(rw_w, B.nat_lit(2)), and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))))),
                        and_f(
                            and_f(and_f(B.idf(B.nat(), fg.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), fg.reads_w(B.app(gates, k), pr.add(B.nat_lit(2), p))), and_f(B.idf(B.nat(), fg.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), fg.reads_w(B.app(gates, k), pr.add(B.nat_lit(2), q)))),
                            fg.del_wire_spec(n, gates, k, rw_w, rn, gates2),
                        ),
                    ),
                    pr.nat_le(pr.add(fg.fge2(n, s1, gates2), B.nat_lit(2)), fg.fge2(n, B.succ(s1), gates)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("p", B.nat()), ("q", B.nat())],
                lambda n, s1, gates, gates2, k, rw_w, rn, p, q: B.lam(
                    "hh",
                    and_f(and_f(pr.nat_le(k, s1), and_f(pr.nat_lt(rw_w, B.nat_lit(2)), and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))))), and_f(and_f(and_f(B.idf(B.nat(), fg.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), fg.reads_w(B.app(gates, k), pr.add(B.nat_lit(2), p))), and_f(B.idf(B.nat(), fg.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), fg.reads_w(B.app(gates, k), pr.add(B.nat_lit(2), q)))), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    lambda hh: (
                        lambda tw, hne_of: (
                            lambda drop_fo_of: B.app(
                                B.const(self.d_fge2_drop2), n, B.succ(s1), s1, gates, gates2, p, q,
                                pair_f(
                                    and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.bool_t(), fg.has_fo2(gates, B.succ(s1), pr.add(B.nat_lit(2), p)), T), B.idf(B.bool_t(), fg.has_fo2(gates2, s1, pr.add(B.nat_lit(2), p)), F))),
                                    and_f(B.idf(B.bool_t(), fg.has_fo2(gates, B.succ(s1), pr.add(B.nat_lit(2), q)), T), B.idf(B.bool_t(), fg.has_fo2(gates2, s1, pr.add(B.nat_lit(2), q)), F)),
                                    pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.bool_t(), fg.has_fo2(gates, B.succ(s1), pr.add(B.nat_lit(2), p)), T), B.idf(B.bool_t(), fg.has_fo2(gates2, s1, pr.add(B.nat_lit(2), p)), F)), B.snd(B.snd(B.fst(hh))), drop_fo_of(p, B.fst(B.snd(B.snd(B.fst(hh)))), B.fst(B.fst(B.fst(B.snd(hh)))), B.snd(B.fst(B.fst(B.snd(hh)))))),
                                    drop_fo_of(q, B.fst(B.snd(B.snd(B.snd(B.fst(hh))))), B.fst(B.snd(B.fst(B.snd(hh)))), B.snd(B.snd(B.fst(B.snd(hh))))),
                                ),
                                B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, n), lambda hr: B.pair(pr.nat_le(fg.wcnt(gates2, s1, pr.add(B.nat_lit(2), r)), fg.wcnt(gates, B.succ(s1), pr.add(B.nat_lit(2), r))), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, k), pr.add(B.nat_lit(2), r))), B.app(B.const(fg.d_wcnt_del_ne_eq), n, s1, gates, gates2, k, rw_w, rn, pr.add(B.nat_lit(2), r), pair_f(pr.nat_le(k, s1), and_f(pr.nat_lt(pr.add(B.nat_lit(2), r), tw), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))), B.fst(B.fst(hh)), pair_f(pr.nat_lt(pr.add(B.nat_lit(2), r), tw), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2)), _lt_2r_tw(n, k, r, hr), pair_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2), hne_of(r), B.snd(B.snd(hh))))))))),
                            )
                        )(
                            lambda v, hv, hw2, hrk: (
                                lambda wv: (
                                    lambda hv2_eq1: pair_f(
                                        B.idf(B.bool_t(), fg.has_fo2(gates, B.succ(s1), wv), T),
                                        B.idf(B.bool_t(), fg.has_fo2(gates2, s1, wv), F),
                                        pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.nat_lit(1), u)), fg.wcnt(gates, B.succ(s1), wv), B.nat_lit(2), hw2),
                                        pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.nat_lit(1), u)), fg.wcnt(gates2, s1, wv), B.nat_lit(1), hv2_eq1),
                                    )
                                )(
                                    B.app(
                                        B.const(pr.nat_succ_inj), fg.wcnt(gates2, s1, wv), B.nat_lit(1),
                                        pr.trans(
                                            B.nat(), B.succ(fg.wcnt(gates2, s1, wv)), pr.add(fg.wcnt(gates2, s1, wv), B.nat_lit(1)), B.nat_lit(2),
                                            pr.sym(B.nat(), pr.add(fg.wcnt(gates2, s1, wv), B.nat_lit(1)), B.succ(fg.wcnt(gates2, s1, wv)), pr.trans(B.nat(), pr.add(fg.wcnt(gates2, s1, wv), B.nat_lit(1)), B.succ(pr.add(fg.wcnt(gates2, s1, wv), B.zero())), B.succ(fg.wcnt(gates2, s1, wv)), B.app(B.const(rw.d_add_succ_r), fg.wcnt(gates2, s1, wv), B.zero()), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(fg.wcnt(gates2, s1, wv), B.zero()), fg.wcnt(gates2, s1, wv), B.app(B.const(rw.d_add_zero_r), fg.wcnt(gates2, s1, wv))))),
                                            pr.trans(
                                                B.nat(), pr.add(fg.wcnt(gates2, s1, wv), B.nat_lit(1)), fg.wcnt(gates, B.succ(s1), wv), B.nat_lit(2),
                                                pr.trans(B.nat(), pr.add(fg.wcnt(gates2, s1, wv), B.nat_lit(1)), pr.add(fg.wcnt(gates2, s1, wv), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, k), wv))), fg.wcnt(gates, B.succ(s1), wv), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(fg.wcnt(gates2, s1, wv), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), T, fg.reads_b(B.app(gates, k), wv), pr.sym(B.bool_t(), fg.reads_b(B.app(gates, k), wv), T, B.app(B.const(fg.d_reads_b_true), B.app(gates, k), wv, hrk))), B.app(B.const(fg.d_wcnt_del_ne_eq), n, s1, gates, gates2, k, rw_w, rn, wv, pair_f(pr.nat_le(k, s1), and_f(pr.nat_lt(wv, tw), and_f(not_f(B.idf(B.nat(), wv, rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))), B.fst(B.fst(hh)), pair_f(pr.nat_lt(wv, tw), and_f(not_f(B.idf(B.nat(), wv, rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2)), _lt_2r_tw(n, k, v, hv), pair_f(not_f(B.idf(B.nat(), wv, rw_w)), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2), hne_of(v), B.snd(B.snd(hh))))))),
                                                hw2,
                                            ),
                                        ),
                                    )
                                )
                            )(pr.add(B.nat_lit(2), v))
                        )
                    )(pr.add(B.nat_lit(2), pr.add(n, k)), lambda r: B.lam("heq", B.idf(B.nat(), pr.add(B.nat_lit(2), r), rw_w), lambda heq: B.app(B.const(ge.d_lt_ne), rw_w, rw_w, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), B.nat_lit(2), rw_w, B.fst(B.snd(B.fst(hh))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), pr.add(B.nat_lit(2), r), rw_w, heq, B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), r)), r, B.refl_f(B.nat(), pr.add(B.nat_lit(2), r))))), B.refl_f(B.nat(), rw_w)))),
                ),
            ),
        )

    def _init_wcnt_readers(self) -> None:
        sb, pr, cc, ge, rw, fg, gt = self.sb, self.pr, self.cc, self.ge, self.rw, self.fg, self.gt
        F, T = B.false_v(), B.true_v()

        # (1) `wcnt gates s w = 0 -> ∀ j < s, not (reads_w (gates j) w)`
        self.d_wcnt_zero_no_reader = sb.add_import_def(
            B.pis(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat())],
                lambda gates, s, w: B.arrow(
                    B.idf(B.nat(), fg.wcnt(gates, s, w), B.zero()),
                    B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, j))), w)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, j))), w))))),
                ),
            ),
            B.lams(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat())],
                lambda gates, s, w: B.nat_rec(
                    B.lam("sv", B.nat(), lambda sv: B.arrow(B.idf(B.nat(), fg.wcnt(gates, sv, w), B.zero()), B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, sv), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, j))), w)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, j))), w))))))),
                    lam_const(B.idf(B.nat(), B.zero(), B.zero()), B.lam("j", B.nat(), lambda j: B.lam("hj", pr.nat_lt(j, B.zero()), lambda hj: exfalso_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, j))), w)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, j))), w))), B.app(B.const(pr.nat_not_succ_le_zero_d), j, hj))))),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(B.idf(B.nat(), fg.wcnt(gates, k, w), B.zero()), B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, k), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, j))), w)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, j))), w)))))),
                            lambda ih: B.lam(
                                "hz", B.idf(B.nat(), fg.wcnt(gates, B.succ(k), w), B.zero()),
                                lambda hz: pr.bool_cases_eq(
                                    fg.reads_b(B.app(gates, k), w),
                                    B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, B.succ(k)), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, j))), w)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, j))), w))))),
                                    lambda hrf: (
                                        lambda hzk: B.lam(
                                            "j", B.nat(),
                                            lambda j: B.lam(
                                                "hj", pr.nat_lt(j, B.succ(k)),
                                                lambda hj: pr.or_elim(
                                                    B.idf(B.nat(), j, k), not_f(B.idf(B.nat(), j, k)),
                                                    and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, j))), w)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, j))), w))),
                                                    B.lam("heq", B.idf(B.nat(), j, k), lambda heq: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, u))), w)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, u))), w)))), k, j, pr.sym(B.nat(), j, k, heq), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, k))), w)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, k))), w)), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(B.app(gates, k))), w), lambda hu: pr.false_ne_true(pr.trans(B.bool_t(), F, fg.reads_b(B.app(gates, k), w), T, pr.sym(B.bool_t(), fg.reads_b(B.app(gates, k), w), F, hrf), B.app(B.const(fg.d_reads_b_true), B.app(gates, k), w, inl_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, k))), w), B.idf(B.nat(), B.snd(B.snd(B.app(gates, k))), w), hu))))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(B.app(gates, k))), w), lambda hv: pr.false_ne_true(pr.trans(B.bool_t(), F, fg.reads_b(B.app(gates, k), w), T, pr.sym(B.bool_t(), fg.reads_b(B.app(gates, k), w), F, hrf), B.app(B.const(fg.d_reads_b_true), B.app(gates, k), w, inr_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, k))), w), B.idf(B.nat(), B.snd(B.snd(B.app(gates, k))), w), hv)))))))),
                                                    B.lam("hne", not_f(B.idf(B.nat(), j, k)), lambda hne: B.app(ih, hzk, j, B.app(B.const(rw.d_lt_of_lt_succ_ne), j, k, hj, B.app(B.const(rw.d_eq_b_false_of_ne), j, k, hne)))),
                                                    B.app(B.const(pr.nat_eq_dec_d), j, k),
                                                ),
                                            ),
                                        )
                                    )(pr.trans(B.nat(), fg.wcnt(gates, k, w), pr.add(fg.wcnt(gates, k, w), B.zero()), B.zero(), pr.sym(B.nat(), pr.add(fg.wcnt(gates, k, w), B.zero()), fg.wcnt(gates, k, w), B.app(B.const(rw.d_add_zero_r), fg.wcnt(gates, k, w))), pr.trans(B.nat(), pr.add(fg.wcnt(gates, k, w), B.zero()), fg.wcnt(gates, B.succ(k), w), B.zero(), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(fg.wcnt(gates, k, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), F, fg.reads_b(B.app(gates, k), w), pr.sym(B.bool_t(), fg.reads_b(B.app(gates, k), w), F, hrf)), hz))),
                                    lambda hrt: exfalso_f(B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, B.succ(k)), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, j))), w)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, j))), w))))), B.app(B.const(pr.nat_zero_ne_succ), pr.add(fg.wcnt(gates, k, w), B.zero()), pr.sym(B.nat(), B.succ(pr.add(fg.wcnt(gates, k, w), B.zero())), B.zero(), pr.trans(B.nat(), B.succ(pr.add(fg.wcnt(gates, k, w), B.zero())), pr.add(fg.wcnt(gates, k, w), B.nat_lit(1)), B.zero(), pr.sym(B.nat(), pr.add(fg.wcnt(gates, k, w), B.nat_lit(1)), B.succ(pr.add(fg.wcnt(gates, k, w), B.zero())), B.app(B.const(rw.d_add_succ_r), fg.wcnt(gates, k, w), B.zero())), pr.trans(B.nat(), pr.add(fg.wcnt(gates, k, w), B.nat_lit(1)), fg.wcnt(gates, B.succ(k), w), B.zero(), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(fg.wcnt(gates, k, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), T, fg.reads_b(B.app(gates, k), w), pr.sym(B.bool_t(), fg.reads_b(B.app(gates, k), w), T, hrt)), hz))))),
                                ),
                            ),
                        ),
                    ),
                    s,
                ),
            ),
        )
        # (2) `j < s /\ reads_w (gates j) w -> 1 <= wcnt gates s w` (and `i < j < s` both reading `w` -> `2 <= wcnt gates s w`):
        self.d_reads_w_le_wcnt = sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat()), ("j", B.nat())], lambda gates, s, w, j: B.arrow(and_f(pr.nat_lt(j, s), fg.reads_w(B.app(gates, j), w)), pr.nat_le(B.nat_lit(1), fg.wcnt(gates, s, w)))),
            B.lams(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat()), ("j", B.nat())],
                lambda gates, s, w, j: B.nat_rec(
                    B.lam("sv", B.nat(), lambda sv: B.arrow(and_f(pr.nat_lt(j, sv), fg.reads_w(B.app(gates, j), w)), pr.nat_le(B.nat_lit(1), fg.wcnt(gates, sv, w)))),
                    B.lam("hh", and_f(pr.nat_lt(j, B.zero()), fg.reads_w(B.app(gates, j), w)), lambda hh: exfalso_f(pr.nat_le(B.nat_lit(1), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), j, B.fst(hh)))),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(and_f(pr.nat_lt(j, k), fg.reads_w(B.app(gates, j), w)), pr.nat_le(B.nat_lit(1), fg.wcnt(gates, k, w))),
                            lambda ih: B.lam(
                                "hh", and_f(pr.nat_lt(j, B.succ(k)), fg.reads_w(B.app(gates, j), w)),
                                lambda hh: pr.or_elim(
                                    B.idf(B.nat(), j, k), not_f(B.idf(B.nat(), j, k)),
                                    pr.nat_le(B.nat_lit(1), fg.wcnt(gates, B.succ(k), w)),
                                    B.lam("heq", B.idf(B.nat(), j, k), lambda heq: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(B.nat_lit(1), pr.add(fg.wcnt(gates, k, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), c)))), T, fg.reads_b(B.app(gates, k), w), pr.sym(B.bool_t(), fg.reads_b(B.app(gates, k), w), T, B.app(B.const(fg.d_reads_b_true), B.app(gates, k), w, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(gates, u), w)), j, k, heq, B.snd(hh)))), B.pair(pr.nat_le(B.nat_lit(1), pr.add(fg.wcnt(gates, k, w), B.nat_lit(1))), fg.wcnt(gates, k, w), B.app(B.const(pr.nat_add_comm), B.nat_lit(1), fg.wcnt(gates, k, w))))),
                                    B.lam("hne", not_f(B.idf(B.nat(), j, k)), lambda hne: B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), fg.wcnt(gates, k, w), fg.wcnt(gates, B.succ(k), w), B.app(ih, pair_f(pr.nat_lt(j, k), fg.reads_w(B.app(gates, j), w), B.app(B.const(rw.d_lt_of_lt_succ_ne), j, k, B.fst(hh), B.app(B.const(rw.d_eq_b_false_of_ne), j, k, hne)), B.snd(hh))), B.pair(pr.nat_le(fg.wcnt(gates, k, w), fg.wcnt(gates, B.succ(k), w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, k), w)), B.refl_f(B.nat(), fg.wcnt(gates, B.succ(k), w))))),
                                    B.app(B.const(pr.nat_eq_dec_d), j, k),
                                ),
                            ),
                        ),
                    ),
                    s,
                ),
            ),
        )
        # (3) `wcnt gates s w = 1 -> j < s -> reads_w (gates j) w -> ∀ i < s, i != j -> not (reads_w (gates i) w)`!
        # Also: `wcnt gates s w = 2 -> g0 < s -> g1 < s -> g0 != g1 -> both read w -> ∀ i < s, i != g0 -> i != g1 -> not (reads_w (gates i) w)`!
        # Even simpler: ONE general lemma `d_wcnt_split_at(j)`: if `j < s /\ reads_w (gates j) w`, then `wcnt` WITHOUT `j` is `wcnt - 1` ->
        # Actually proving `d_wcnt_excl1_le` (if `i < s, j < s, i != j` both read `w`, then `2 <= wcnt`) and `d_wcnt_excl2_le` (`i, j, k` distinct reading `w` -> `3 <= wcnt`) is MUCH shorter!
        # Let's prove `d_wcnt_2readers_ge2` and `d_wcnt_3readers_ge3` via `d_wcnt_add_at`:
        # `d_wcnt_2readers_ge2`: `i < j < s`, both read `w` -> `2 <= wcnt gates s w`!
        self.d_wcnt_2readers_ge2 = sb.add_import_def(
            B.pis(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat()), ("i", B.nat()), ("j", B.nat())],
                lambda gates, s, w, i, j: B.arrow(
                    and_f(and_f(pr.nat_lt(i, j), pr.nat_lt(j, s)), and_f(fg.reads_w(B.app(gates, i), w), fg.reads_w(B.app(gates, j), w))),
                    pr.nat_le(B.nat_lit(2), fg.wcnt(gates, s, w)),
                ),
            ),
            B.lams(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat()), ("i", B.nat()), ("j", B.nat())],
                lambda gates, s, w, i, j: B.nat_rec(
                    B.lam("sv", B.nat(), lambda sv: B.arrow(and_f(and_f(pr.nat_lt(i, j), pr.nat_lt(j, sv)), and_f(fg.reads_w(B.app(gates, i), w), fg.reads_w(B.app(gates, j), w))), pr.nat_le(B.nat_lit(2), fg.wcnt(gates, sv, w)))),
                    B.lam("hh", and_f(and_f(pr.nat_lt(i, j), pr.nat_lt(j, B.zero())), and_f(fg.reads_w(B.app(gates, i), w), fg.reads_w(B.app(gates, j), w))), lambda hh: exfalso_f(pr.nat_le(B.nat_lit(2), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), j, B.snd(B.fst(hh))))),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(and_f(and_f(pr.nat_lt(i, j), pr.nat_lt(j, k)), and_f(fg.reads_w(B.app(gates, i), w), fg.reads_w(B.app(gates, j), w))), pr.nat_le(B.nat_lit(2), fg.wcnt(gates, k, w))),
                            lambda ih: B.lam(
                                "hh", and_f(and_f(pr.nat_lt(i, j), pr.nat_lt(j, B.succ(k))), and_f(fg.reads_w(B.app(gates, i), w), fg.reads_w(B.app(gates, j), w))),
                                lambda hh: pr.or_elim(
                                    B.idf(B.nat(), j, k), not_f(B.idf(B.nat(), j, k)),
                                    pr.nat_le(B.nat_lit(2), fg.wcnt(gates, B.succ(k), w)),
                                    B.lam("heq", B.idf(B.nat(), j, k), lambda heq: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(B.nat_lit(2), pr.add(fg.wcnt(gates, k, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), c)))), T, fg.reads_b(B.app(gates, k), w), pr.sym(B.bool_t(), fg.reads_b(B.app(gates, k), w), T, B.app(B.const(fg.d_reads_b_true), B.app(gates, k), w, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(gates, u), w)), j, k, heq, B.snd(B.snd(hh))))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), fg.wcnt(gates, k, w), B.nat_lit(1), B.nat_lit(1), B.app(B.const(self.d_reads_w_le_wcnt), gates, k, w, i, pair_f(pr.nat_lt(i, k), fg.reads_w(B.app(gates, i), w), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(i, u)), j, k, heq, B.fst(B.fst(hh))), B.fst(B.snd(hh)))), pr.nat_le_const(1, 1)))),
                                    B.lam("hne", not_f(B.idf(B.nat(), j, k)), lambda hne: B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), fg.wcnt(gates, k, w), fg.wcnt(gates, B.succ(k), w), B.app(ih, pair_f(and_f(pr.nat_lt(i, j), pr.nat_lt(j, k)), and_f(fg.reads_w(B.app(gates, i), w), fg.reads_w(B.app(gates, j), w)), pair_f(pr.nat_lt(i, j), pr.nat_lt(j, k), B.fst(B.fst(hh)), B.app(B.const(rw.d_lt_of_lt_succ_ne), j, k, B.snd(B.fst(hh)), B.app(B.const(rw.d_eq_b_false_of_ne), j, k, hne))), B.snd(hh))), B.pair(pr.nat_le(fg.wcnt(gates, k, w), fg.wcnt(gates, B.succ(k), w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, k), w)), B.refl_f(B.nat(), fg.wcnt(gates, B.succ(k), w))))),
                                    B.app(B.const(pr.nat_eq_dec_d), j, k),
                                ),
                            ),
                        ),
                    ),
                    s,
                ),
            ),
        )
        # Symmetric wrapper for unordered `i != j` (`wcnt >= 2`) + `d_wcnt_3readers_ge3` (`i < j < k < s` -> `wcnt >= 3`):
        self.d_wcnt_ne2_ge2 = sb.add_import_def(
            B.pis(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat()), ("i", B.nat()), ("j", B.nat())],
                lambda gates, s, w, i, j: B.arrow(
                    and_f(and_f(pr.nat_lt(i, s), and_f(pr.nat_lt(j, s), not_f(B.idf(B.nat(), i, j)))), and_f(fg.reads_w(B.app(gates, i), w), fg.reads_w(B.app(gates, j), w))),
                    pr.nat_le(B.nat_lit(2), fg.wcnt(gates, s, w)),
                ),
            ),
            B.lams(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat()), ("i", B.nat()), ("j", B.nat())],
                lambda gates, s, w, i, j: B.lam(
                    "hh", and_f(and_f(pr.nat_lt(i, s), and_f(pr.nat_lt(j, s), not_f(B.idf(B.nat(), i, j)))), and_f(fg.reads_w(B.app(gates, i), w), fg.reads_w(B.app(gates, j), w))),
                    lambda hh: pr.bool_cases_eq(
                        ge.lt_b(i, j), pr.nat_le(B.nat_lit(2), fg.wcnt(gates, s, w)),
                        lambda hlf: B.app(B.const(self.d_wcnt_2readers_ge2), gates, s, w, j, i, pair_f(and_f(pr.nat_lt(j, i), pr.nat_lt(i, s)), and_f(fg.reads_w(B.app(gates, j), w), fg.reads_w(B.app(gates, i), w)), pair_f(pr.nat_lt(j, i), pr.nat_lt(i, s), B.app(B.const(pr.nat_le_trans_d), B.succ(j), B.succ(pr.pred(i)), i, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), j, pr.pred(i), pr.nat_le_const(1, 1), B.snd(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), j, i, B.app(B.const(ge.d_lt_b_false_le), i, j, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), i, j, B.snd(B.snd(B.fst(hh))))))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, i)), i, B.succ(pr.pred(i)), pr.sym(B.nat(), B.succ(pr.pred(i)), i, B.app(B.const(rw.d_succ_pred_of_pos), i, B.fst(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), j, i, B.app(B.const(ge.d_lt_b_false_le), i, j, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), i, j, B.snd(B.snd(B.fst(hh)))))))), B.app(B.const(pr.nat_le_refl_d), i))), B.fst(B.fst(hh))), pair_f(fg.reads_w(B.app(gates, j), w), fg.reads_w(B.app(gates, i), w), B.snd(B.snd(hh)), B.fst(B.snd(hh))))),
                        lambda hlt: B.app(B.const(self.d_wcnt_2readers_ge2), gates, s, w, i, j, pair_f(and_f(pr.nat_lt(i, j), pr.nat_lt(j, s)), and_f(fg.reads_w(B.app(gates, i), w), fg.reads_w(B.app(gates, j), w)), pair_f(pr.nat_lt(i, j), pr.nat_lt(j, s), B.app(B.const(ge.d_lt_b_sound), i, j, hlt), B.fst(B.snd(B.fst(hh)))), B.snd(hh))),
                    ),
                ),
            ),
        )
        self.d_wcnt_3readers_ge3 = sb.add_import_def(
            B.pis(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())],
                lambda gates, s, w, i, j, m: B.arrow(
                    and_f(and_f(pr.nat_lt(i, j), and_f(pr.nat_lt(j, m), pr.nat_lt(m, s))), and_f(fg.reads_w(B.app(gates, i), w), and_f(fg.reads_w(B.app(gates, j), w), fg.reads_w(B.app(gates, m), w)))),
                    pr.nat_le(B.nat_lit(3), fg.wcnt(gates, s, w)),
                ),
            ),
            B.lams(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())],
                lambda gates, s, w, i, j, m: B.nat_rec(
                    B.lam("sv", B.nat(), lambda sv: B.arrow(and_f(and_f(pr.nat_lt(i, j), and_f(pr.nat_lt(j, m), pr.nat_lt(m, sv))), and_f(fg.reads_w(B.app(gates, i), w), and_f(fg.reads_w(B.app(gates, j), w), fg.reads_w(B.app(gates, m), w)))), pr.nat_le(B.nat_lit(3), fg.wcnt(gates, sv, w)))),
                    B.lam("hh", and_f(and_f(pr.nat_lt(i, j), and_f(pr.nat_lt(j, m), pr.nat_lt(m, B.zero()))), and_f(fg.reads_w(B.app(gates, i), w), and_f(fg.reads_w(B.app(gates, j), w), fg.reads_w(B.app(gates, m), w)))), lambda hh: exfalso_f(pr.nat_le(B.nat_lit(3), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), m, B.snd(B.snd(B.fst(hh)))))),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(and_f(and_f(pr.nat_lt(i, j), and_f(pr.nat_lt(j, m), pr.nat_lt(m, k))), and_f(fg.reads_w(B.app(gates, i), w), and_f(fg.reads_w(B.app(gates, j), w), fg.reads_w(B.app(gates, m), w)))), pr.nat_le(B.nat_lit(3), fg.wcnt(gates, k, w))),
                            lambda ih: B.lam(
                                "hh", and_f(and_f(pr.nat_lt(i, j), and_f(pr.nat_lt(j, m), pr.nat_lt(m, B.succ(k)))), and_f(fg.reads_w(B.app(gates, i), w), and_f(fg.reads_w(B.app(gates, j), w), fg.reads_w(B.app(gates, m), w)))),
                                lambda hh: pr.or_elim(
                                    B.idf(B.nat(), m, k), not_f(B.idf(B.nat(), m, k)),
                                    pr.nat_le(B.nat_lit(3), fg.wcnt(gates, B.succ(k), w)),
                                    B.lam("heq", B.idf(B.nat(), m, k), lambda heq: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(B.nat_lit(3), pr.add(fg.wcnt(gates, k, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), c)))), T, fg.reads_b(B.app(gates, k), w), pr.sym(B.bool_t(), fg.reads_b(B.app(gates, k), w), T, B.app(B.const(fg.d_reads_b_true), B.app(gates, k), w, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(gates, u), w)), m, k, heq, B.snd(B.snd(B.snd(hh)))))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), fg.wcnt(gates, k, w), B.nat_lit(1), B.nat_lit(1), B.app(B.const(self.d_wcnt_2readers_ge2), gates, k, w, i, j, pair_f(and_f(pr.nat_lt(i, j), pr.nat_lt(j, k)), and_f(fg.reads_w(B.app(gates, i), w), fg.reads_w(B.app(gates, j), w)), pair_f(pr.nat_lt(i, j), pr.nat_lt(j, k), B.fst(B.fst(hh)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(j, u)), m, k, heq, B.fst(B.snd(B.fst(hh))))), pair_f(fg.reads_w(B.app(gates, i), w), fg.reads_w(B.app(gates, j), w), B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh)))))), pr.nat_le_const(1, 1)))),
                                    B.lam("hne", not_f(B.idf(B.nat(), m, k)), lambda hne: B.app(B.const(pr.nat_le_trans_d), B.nat_lit(3), fg.wcnt(gates, k, w), fg.wcnt(gates, B.succ(k), w), B.app(ih, pair_f(and_f(pr.nat_lt(i, j), and_f(pr.nat_lt(j, m), pr.nat_lt(m, k))), and_f(fg.reads_w(B.app(gates, i), w), and_f(fg.reads_w(B.app(gates, j), w), fg.reads_w(B.app(gates, m), w))), pair_f(pr.nat_lt(i, j), and_f(pr.nat_lt(j, m), pr.nat_lt(m, k)), B.fst(B.fst(hh)), pair_f(pr.nat_lt(j, m), pr.nat_lt(m, k), B.fst(B.snd(B.fst(hh))), B.app(B.const(rw.d_lt_of_lt_succ_ne), m, k, B.snd(B.snd(B.fst(hh))), B.app(B.const(rw.d_eq_b_false_of_ne), m, k, hne)))), B.snd(hh))), B.pair(pr.nat_le(fg.wcnt(gates, k, w), fg.wcnt(gates, B.succ(k), w)), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, k), w)), B.refl_f(B.nat(), fg.wcnt(gates, B.succ(k), w))))),
                                    B.app(B.const(pr.nat_eq_dec_d), m, k),
                                ),
                            ),
                        ),
                    ),
                    s,
                ),
            ),
        )
        # (4) `d_deg_pair_in_01uv`: `fst (d_deg_pair gt) < 2 \/ reads_w gt (fst (d_deg_pair gt))`!
        self.d_cs_in_01w = sb.add_import_def(
            B.pis([("b0", B.bool_t()), ("b1", B.bool_t()), ("w", B.nat())], lambda b0, b1, w: or_f(pr.nat_lt(B.fst(B.app(B.const(rw.d_const_simplify), b0, b1, w)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_const_simplify), b0, b1, w)), w))),
            B.lams(
                [("b0", B.bool_t()), ("b1", B.bool_t()), ("w", B.nat())],
                lambda b0, b1, w: B.bool_rec(
                    B.lam("x0", B.bool_t(), lambda x0: or_f(pr.nat_lt(B.fst(B.app(B.const(rw.d_const_simplify), x0, b1, w)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_const_simplify), x0, b1, w)), w))),
                    B.bool_rec(
                        B.lam("x1", B.bool_t(), lambda x1: or_f(pr.nat_lt(B.fst(B.app(B.const(rw.d_const_simplify), F, x1, w)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_const_simplify), F, x1, w)), w))),
                        inl_f(pr.nat_lt(B.zero(), B.nat_lit(2)), B.idf(B.nat(), B.zero(), w), pr.nat_lt_const(0, 2)),
                        inr_f(pr.nat_lt(w, B.nat_lit(2)), B.idf(B.nat(), w, w), B.refl_f(B.nat(), w)),
                        b1,
                    ),
                    B.bool_rec(
                        B.lam("x1", B.bool_t(), lambda x1: or_f(pr.nat_lt(B.fst(B.app(B.const(rw.d_const_simplify), T, x1, w)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_const_simplify), T, x1, w)), w))),
                        inr_f(pr.nat_lt(w, B.nat_lit(2)), B.idf(B.nat(), w, w), B.refl_f(B.nat(), w)),
                        inl_f(pr.nat_lt(B.nat_lit(1), B.nat_lit(2)), B.idf(B.nat(), B.nat_lit(1), w), pr.nat_lt_const(1, 2)),
                        b1,
                    ),
                    b0,
                ),
            ),
        )
        self.d_deg_pair_in_01uv = sb.add_import_def(
            B.pi("g", cc.gate_ty, lambda g: or_f(pr.nat_lt(B.fst(B.app(B.const(gt.d_deg_pair), g)), B.nat_lit(2)), fg.reads_w(g, B.fst(B.app(B.const(gt.d_deg_pair), g))))),
            B.lam(
                "g", cc.gate_ty,
                lambda g: (
                    lambda op, u, v: (
                        lambda _lift_u, _lift_v: B.bool_rec(
                            B.lam("c0", B.bool_t(), lambda c0: (lambda r: or_f(pr.nat_lt(r, B.nat_lit(2)), fg.reads_w(g, r)))(B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_const_simplify), B.fst(B.fst(op)), B.snd(B.snd(op)), u), B.app(B.const(rw.d_const_simplify), B.snd(B.fst(op)), B.snd(B.snd(op)), u), pr.eq_b(v, B.nat_lit(1))), B.app(B.const(rw.d_const_simplify), B.fst(B.fst(op)), B.fst(B.snd(op)), u), pr.eq_b(v, B.zero())), B.app(B.const(rw.d_const_simplify), B.fst(B.snd(op)), B.snd(B.snd(op)), v), pr.eq_b(u, B.nat_lit(1))), B.app(B.const(rw.d_const_simplify), B.fst(B.fst(op)), B.snd(B.fst(op)), v), c0)))),
                            B.bool_rec(
                                B.lam("c1", B.bool_t(), lambda c1: (lambda r: or_f(pr.nat_lt(r, B.nat_lit(2)), fg.reads_w(g, r)))(B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_const_simplify), B.fst(B.fst(op)), B.snd(B.snd(op)), u), B.app(B.const(rw.d_const_simplify), B.snd(B.fst(op)), B.snd(B.snd(op)), u), pr.eq_b(v, B.nat_lit(1))), B.app(B.const(rw.d_const_simplify), B.fst(B.fst(op)), B.fst(B.snd(op)), u), pr.eq_b(v, B.zero())), B.app(B.const(rw.d_const_simplify), B.fst(B.snd(op)), B.snd(B.snd(op)), v), c1)))),
                                B.bool_rec(
                                    B.lam("c2", B.bool_t(), lambda c2: (lambda r: or_f(pr.nat_lt(r, B.nat_lit(2)), fg.reads_w(g, r)))(B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_const_simplify), B.fst(B.fst(op)), B.snd(B.snd(op)), u), B.app(B.const(rw.d_const_simplify), B.snd(B.fst(op)), B.snd(B.snd(op)), u), pr.eq_b(v, B.nat_lit(1))), B.app(B.const(rw.d_const_simplify), B.fst(B.fst(op)), B.fst(B.snd(op)), u), c2)))),
                                    B.bool_rec(
                                        B.lam("c3", B.bool_t(), lambda c3: (lambda r: or_f(pr.nat_lt(r, B.nat_lit(2)), fg.reads_w(g, r)))(B.fst(bool_if(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_const_simplify), B.fst(B.fst(op)), B.snd(B.snd(op)), u), B.app(B.const(rw.d_const_simplify), B.snd(B.fst(op)), B.snd(B.snd(op)), u), c3)))),
                                        _lift_u(B.fst(B.fst(op)), B.snd(B.snd(op))),
                                        _lift_u(B.snd(B.fst(op)), B.snd(B.snd(op))),
                                        pr.eq_b(v, B.nat_lit(1)),
                                    ),
                                    _lift_u(B.fst(B.fst(op)), B.fst(B.snd(op))),
                                    pr.eq_b(v, B.zero()),
                                ),
                                _lift_v(B.fst(B.snd(op)), B.snd(B.snd(op))),
                                pr.eq_b(u, B.nat_lit(1)),
                            ),
                            _lift_v(B.fst(B.fst(op)), B.snd(B.fst(op))),
                            pr.eq_b(u, B.zero()),
                        )
                    )(
                        lambda b0, b1: (lambda r: pr.or_elim(pr.nat_lt(r, B.nat_lit(2)), B.idf(B.nat(), r, u), or_f(pr.nat_lt(r, B.nat_lit(2)), fg.reads_w(g, r)), B.lam("h", pr.nat_lt(r, B.nat_lit(2)), lambda h: inl_f(pr.nat_lt(r, B.nat_lit(2)), fg.reads_w(g, r), h)), B.lam("h", B.idf(B.nat(), r, u), lambda h: inr_f(pr.nat_lt(r, B.nat_lit(2)), fg.reads_w(g, r), inl_f(B.idf(B.nat(), u, r), B.idf(B.nat(), v, r), pr.sym(B.nat(), r, u, h)))), B.app(B.const(self.d_cs_in_01w), b0, b1, u)))(B.fst(B.app(B.const(rw.d_const_simplify), b0, b1, u))),
                        lambda b0, b1: (lambda r: pr.or_elim(pr.nat_lt(r, B.nat_lit(2)), B.idf(B.nat(), r, v), or_f(pr.nat_lt(r, B.nat_lit(2)), fg.reads_w(g, r)), B.lam("h", pr.nat_lt(r, B.nat_lit(2)), lambda h: inl_f(pr.nat_lt(r, B.nat_lit(2)), fg.reads_w(g, r), h)), B.lam("h", B.idf(B.nat(), r, v), lambda h: inr_f(pr.nat_lt(r, B.nat_lit(2)), fg.reads_w(g, r), inr_f(B.idf(B.nat(), u, r), B.idf(B.nat(), v, r), pr.sym(B.nat(), r, v, h)))), B.app(B.const(self.d_cs_in_01w), b0, b1, v)))(B.fst(B.app(B.const(rw.d_const_simplify), b0, b1, v))),
                    )
                )(B.fst(g), B.fst(B.snd(g)), B.snd(B.snd(g))),
            ),
        )

    def _init_kpins_and_drain(self) -> None:
        sb, pr, cc, ge, rw, hm, fg, gt = self.sb, self.pr, self.cc, self.ge, self.rw, self.hm, self.fg, self.gt
        F, T = B.false_v(), B.true_v()

        # Tiny helpers: `d_h2mixed_to_2mixed`, `d_reads_b_false_of_nr`, `d_wcnt_zero_of_all_nr`
        self.d_h2mixed_to_2mixed = sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("f", cc.boolfn_ty)], lambda d, n, f: B.arrow(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), B.arrow(hm.is_h2mixed(d, n, f), hm.is_2mixed(n, f)))),
            B.lams(
                [("d", B.nat()), ("n", B.nat())],
                lambda d, n: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.pi("f", cc.boolfn_ty, lambda f: B.arrow(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, nv)), B.arrow(hm.is_h2mixed(d, nv, f), hm.is_2mixed(nv, f))))),
                    B.lam("f", cc.boolfn_ty, lambda f: B.lam("hh", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, B.zero())), lambda hh: lam_const(B.unit(), exfalso_f(hm.is_2mixed(B.zero(), f), B.app(B.const(pr.nat_not_succ_le_zero_d), B.nat_lit(1), B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), d, B.zero(), B.fst(hh), B.snd(hh))))))),
                    B.lam("n1", B.nat(), lambda n1: lam_const(B.pi("f", cc.boolfn_ty, lambda f: B.arrow(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)), B.arrow(hm.is_h2mixed(d, n1, f), hm.is_2mixed(n1, f)))), B.lam("f", cc.boolfn_ty, lambda f: B.lam("hh", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, B.succ(n1))), lambda hh: B.lam("hf", hm.is_h2mixed(d, B.succ(n1), f), lambda hf: B.app(B.fst(hf), B.snd(hh))))))),
                    n,
                ),
            ),
        )
        self.d_reads_b_false_of_nr = sb.add_import_def(
            B.pis([("g", cc.gate_ty), ("w", B.nat())], lambda g, w: B.arrow(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(g)), w)), not_f(B.idf(B.nat(), B.snd(B.snd(g)), w))), B.idf(B.bool_t(), fg.reads_b(g, w), F))),
            B.lams(
                [("g", cc.gate_ty), ("w", B.nat())],
                lambda g, w: B.lam(
                    "hnr", and_f(not_f(B.idf(B.nat(), B.fst(B.snd(g)), w)), not_f(B.idf(B.nat(), B.snd(B.snd(g)), w))),
                    lambda hnr: pr.bool_cases_eq(
                        fg.reads_b(g, w), B.idf(B.bool_t(), fg.reads_b(g, w), F),
                        lambda hf: hf,
                        lambda ht: exfalso_f(B.idf(B.bool_t(), fg.reads_b(g, w), F), pr.or_elim(B.idf(B.nat(), B.fst(B.snd(g)), w), B.idf(B.nat(), B.snd(B.snd(g)), w), B.empty(), B.fst(hnr), B.snd(hnr), B.app(B.const(fg.d_reads_b_sound), g, w, ht))),
                    ),
                ),
            ),
        )
        self.d_wcnt_zero_of_all_nr = sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat())], lambda gates, s, w: B.arrow(B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s), B.idf(B.bool_t(), fg.reads_b(B.app(gates, j), w), F))), B.idf(B.nat(), fg.wcnt(gates, s, w), B.zero()))),
            B.lams(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat())],
                lambda gates, s, w: B.nat_rec(
                    B.lam("sv", B.nat(), lambda sv: B.arrow(B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, sv), B.idf(B.bool_t(), fg.reads_b(B.app(gates, j), w), F))), B.idf(B.nat(), fg.wcnt(gates, sv, w), B.zero()))),
                    lam_const(B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, B.zero()), B.idf(B.bool_t(), fg.reads_b(B.app(gates, j), w), F))), B.refl_f(B.nat(), B.zero())),
                    B.lam("k", B.nat(), lambda k: B.lam("ih", B.arrow(B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, k), B.idf(B.bool_t(), fg.reads_b(B.app(gates, j), w), F))), B.idf(B.nat(), fg.wcnt(gates, k, w), B.zero())), lambda ih: B.lam("hall", B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, B.succ(k)), B.idf(B.bool_t(), fg.reads_b(B.app(gates, j), w), F))), lambda hall: pr.trans(B.nat(), pr.add(fg.wcnt(gates, k, w), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, k), w))), pr.add(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, k), w))), B.zero(), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(gates, k), w)))), fg.wcnt(gates, k, w), B.zero(), B.app(ih, B.lam("j", B.nat(), lambda j: B.lam("hj", pr.nat_lt(j, k), lambda hj: B.app(hall, j, B.app(B.const(pr.nat_le_succ_r_d), B.succ(j), k, hj)))))), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), B.zero(), B.nat_lit(1), c)), fg.reads_b(B.app(gates, k), w), F, B.app(hall, k, B.app(B.const(pr.nat_le_refl_d), B.succ(k)))))))),
                    s,
                ),
            ),
        )

        # `pin_cnt(g) = ind(u < 2) + ind(v < 2)` (`0, 1, 2`)
        self.d_pin_cnt = sb.add_import_def(
            B.arrow(cc.gate_ty, B.nat()),
            B.lam("g", cc.gate_ty, lambda g: pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g)), B.nat_lit(2))), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g)), B.nat_lit(2))))),
        )
        self.pin_cnt = lambda g: B.app(B.const(self.d_pin_cnt), g)

        # `kpins_from lo s gates := sum_{j < s} (if lt_b j lo then 0 else pin_cnt (gates j))`
        self.d_kpins_from = sb.add_import_def(
            B.pis([("lo", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty)], lambda *_a: B.nat()),
            B.lams(
                [("lo", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty)],
                lambda lo, s, gates: B.nat_rec(
                    lam_const(B.nat(), B.nat()), B.zero(),
                    B.lam("j", B.nat(), lambda j: B.lam("acc", B.nat(), lambda acc: pr.add(acc, bool_if(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero(), ge.lt_b(j, lo))))),
                    s,
                ),
            ),
        )
        self.kpins_from = lambda lo, s, gates: B.app(B.const(self.d_kpins_from), lo, s, gates)

        # `AllLiveFrom lo n s C`: every `lo <= g < s` with `2+n+g != out_w` has `1 <= wcnt gates s (2+n+g)`!
        self.d_all_live_from = sb.add_import_def(
            B.pis([("lo", B.nat()), ("n", B.nat()), ("s", B.nat())], lambda lo, n, s: B.arrow(cc.circuit_ty(n, s), B.sort_f(0))),
            B.lams(
                [("lo", B.nat()), ("n", B.nat()), ("s", B.nat())],
                lambda lo, n, s: B.lam(
                    "C", cc.circuit_ty(n, s),
                    lambda C: B.pi(
                        "g", B.nat(),
                        lambda g: B.arrow(
                            and_f(pr.nat_le(lo, g), and_f(pr.nat_lt(g, s), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), B.fst(B.snd(C)))))),
                            pr.nat_le(B.nat_lit(1), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), pr.add(n, g)))),
                        ),
                    ),
                ),
            ),
        )
        self.all_live_from = lambda lo, n, s, C: B.app(B.const(self.d_all_live_from), lo, n, s, C)

        # (1) `pin_cnt` monotonicity under `del_wires_at` (`2 <= tw`!):
        #   - ALWAYS: `pin_cnt g_old <= pin_cnt g_new`!
        #   - If `rw_w < 2` and `reads_w g_old tw`: `pin_cnt g_old + 1 <= pin_cnt g_new`!
        self.d_lt2_remap_pres = sb.add_import_def(
            B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("u", B.nat())], lambda tw, rw_w, rn, u: B.arrow(and_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(u, B.nat_lit(2))), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u)), u))),
            B.lams([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("u", B.nat())], lambda tw, rw_w, rn, u: B.lam("hh", and_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(u, B.nat_lit(2))), lambda hh: B.app(B.const(fg.d_remap_fst_lt), tw, rw_w, rn, u, B.app(B.const(pr.nat_le_trans_d), B.succ(u), B.nat_lit(2), tw, B.snd(hh), B.fst(hh))))),
        )
        self.d_pin_cnt_del_mono = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty)],
                lambda tw, rw_w, rn, g_old, g_new: B.arrow(
                    and_f(pr.nat_le(B.nat_lit(2), tw), fg.del_wires_at(tw, rw_w, rn, g_old, g_new)),
                    pr.nat_le(self.pin_cnt(g_old), self.pin_cnt(g_new)),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty)],
                lambda tw, rw_w, rn, g_old, g_new: B.lam(
                    "hh", and_f(pr.nat_le(B.nat_lit(2), tw), fg.del_wires_at(tw, rw_w, rn, g_old, g_new)),
                    lambda hh: (
                        lambda _pin_le: B.app(
                            B.const(pr.nat_le_mono_add_d),
                            bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g_old)), B.nat_lit(2))),
                            bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g_new)), B.nat_lit(2))),
                            bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g_old)), B.nat_lit(2))),
                            bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g_new)), B.nat_lit(2))),
                            _pin_le(B.fst(B.snd(g_old)), B.fst(B.snd(g_new)), B.fst(B.snd(hh))),
                            _pin_le(B.snd(B.snd(g_old)), B.snd(B.snd(g_new)), B.snd(B.snd(hh))),
                        )
                    )(
                        lambda u_old, u_new, hrem: B.app(
                            B.const(fg.d_bool_ind_mono), ge.lt_b(u_old, B.nat_lit(2)), ge.lt_b(u_new, B.nat_lit(2)),
                            B.lam("ht", B.idf(B.bool_t(), ge.lt_b(u_old, B.nat_lit(2)), T), lambda ht: pr.trans(B.bool_t(), ge.lt_b(u_new, B.nat_lit(2)), ge.lt_b(u_old, B.nat_lit(2)), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(u, B.nat_lit(2))), u_new, u_old, pr.trans(B.nat(), u_new, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u_old)), u_old, hrem, B.app(B.const(self.d_lt2_remap_pres), tw, rw_w, rn, u_old, pair_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(u_old, B.nat_lit(2)), B.fst(hh), B.app(B.const(ge.d_lt_b_sound), u_old, B.nat_lit(2), ht))))), ht)),
                        )
                    ),
                ),
            ),
        )
        # Strict pin gain (`pin_cnt g_old + 1 <= pin_cnt g_new`) when `2 <= tw`, `rw_w < 2`, and `reads_w g_old tw`:
        self.d_remap_fst_eq = sb.add_import_def(
            B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())], lambda tw, rw_w, rn: B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, tw)), rw_w)),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda tw, rw_w, rn: pr.trans(
                    B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, tw)), B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(tw), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(tw, tw))), rw_w,
                    pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(tw), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(tw, tw)), pair_f(B.nat(), B.bool_t(), tw, F), c))), ge.lt_b(tw, tw), F, B.app(B.const(rw.d_lt_b_false_of_ge), tw, tw, B.app(B.const(pr.nat_le_refl_d), tw))),
                    pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(tw), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), c))), pr.eq_b(tw, tw), T, B.app(B.const(pr.nat_eq_b_refl_d), tw)),
                ),
            ),
        )
        self.d_pin_cnt_del_gain1 = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty)],
                lambda tw, rw_w, rn, g_old, g_new: B.arrow(
                    and_f(and_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(rw_w, B.nat_lit(2))), and_f(fg.reads_w(g_old, tw), fg.del_wires_at(tw, rw_w, rn, g_old, g_new))),
                    pr.nat_le(pr.add(self.pin_cnt(g_old), B.nat_lit(1)), self.pin_cnt(g_new)),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty)],
                lambda tw, rw_w, rn, g_old, g_new: B.lam(
                    "hh", and_f(and_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(rw_w, B.nat_lit(2))), and_f(fg.reads_w(g_old, tw), fg.del_wires_at(tw, rw_w, rn, g_old, g_new))),
                    lambda hh: (
                        lambda _pin_le, _pin_strict: pr.or_elim(
                            B.idf(B.nat(), B.fst(B.snd(g_old)), tw), B.idf(B.nat(), B.snd(B.snd(g_old)), tw),
                            pr.nat_le(pr.add(self.pin_cnt(g_old), B.nat_lit(1)), self.pin_cnt(g_new)),
                            B.lam(
                                "hu", B.idf(B.nat(), B.fst(B.snd(g_old)), tw),
                                lambda hu: pr.transport(
                                    B.nat(), B.lam("x", B.nat(), lambda x: pr.nat_le(x, self.pin_cnt(g_new))),
                                    pr.add(pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g_old)), B.nat_lit(2))), B.nat_lit(1)), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g_old)), B.nat_lit(2)))),
                                    pr.add(self.pin_cnt(g_old), B.nat_lit(1)),
                                    B.app(B.const(fg.d_add_rswap), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g_old)), B.nat_lit(2))), B.nat_lit(1), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g_old)), B.nat_lit(2)))),
                                    B.app(B.const(pr.nat_le_mono_add_d), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g_old)), B.nat_lit(2))), B.nat_lit(1)), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g_new)), B.nat_lit(2))), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g_old)), B.nat_lit(2))), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g_new)), B.nat_lit(2))), _pin_strict(B.fst(B.snd(g_old)), B.fst(B.snd(g_new)), hu, B.fst(B.snd(B.snd(hh)))), _pin_le(B.snd(B.snd(g_old)), B.snd(B.snd(g_new)), B.snd(B.snd(B.snd(hh))))),
                                ),
                            ),
                            B.lam(
                                "hv", B.idf(B.nat(), B.snd(B.snd(g_old)), tw),
                                lambda hv: pr.transport(
                                    B.nat(), B.lam("x", B.nat(), lambda x: pr.nat_le(x, self.pin_cnt(g_new))),
                                    pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g_old)), B.nat_lit(2))), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g_old)), B.nat_lit(2))), B.nat_lit(1))),
                                    pr.add(self.pin_cnt(g_old), B.nat_lit(1)),
                                    pr.sym(B.nat(), pr.add(self.pin_cnt(g_old), B.nat_lit(1)), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g_old)), B.nat_lit(2))), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g_old)), B.nat_lit(2))), B.nat_lit(1))), B.app(B.const(pr.nat_add_assoc), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g_old)), B.nat_lit(2))), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g_old)), B.nat_lit(2))), B.nat_lit(1))),
                                    B.app(B.const(pr.nat_le_mono_add_d), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g_old)), B.nat_lit(2))), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g_new)), B.nat_lit(2))), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g_old)), B.nat_lit(2))), B.nat_lit(1)), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g_new)), B.nat_lit(2))), _pin_le(B.fst(B.snd(g_old)), B.fst(B.snd(g_new)), B.fst(B.snd(B.snd(hh)))), _pin_strict(B.snd(B.snd(g_old)), B.snd(B.snd(g_new)), hv, B.snd(B.snd(B.snd(hh))))),
                                ),
                            ),
                            B.fst(B.snd(hh)),
                        )
                    )(
                        lambda u_old, u_new, hrem: B.app(B.const(fg.d_bool_ind_mono), ge.lt_b(u_old, B.nat_lit(2)), ge.lt_b(u_new, B.nat_lit(2)), B.lam("ht", B.idf(B.bool_t(), ge.lt_b(u_old, B.nat_lit(2)), T), lambda ht: pr.trans(B.bool_t(), ge.lt_b(u_new, B.nat_lit(2)), ge.lt_b(u_old, B.nat_lit(2)), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(u, B.nat_lit(2))), u_new, u_old, pr.trans(B.nat(), u_new, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u_old)), u_old, hrem, B.app(B.const(self.d_lt2_remap_pres), tw, rw_w, rn, u_old, pair_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(u_old, B.nat_lit(2)), B.fst(B.fst(hh)), B.app(B.const(ge.d_lt_b_sound), u_old, B.nat_lit(2), ht))))), ht))),
                        lambda u_old, u_new, hueq, hrem: pr.transport(
                            B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), c), B.nat_lit(1)), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(u_new, B.nat_lit(2))))),
                            F, ge.lt_b(u_old, B.nat_lit(2)),
                            pr.sym(B.bool_t(), ge.lt_b(u_old, B.nat_lit(2)), F, pr.trans(B.bool_t(), ge.lt_b(u_old, B.nat_lit(2)), ge.lt_b(tw, B.nat_lit(2)), F, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(u, B.nat_lit(2))), u_old, tw, hueq), B.app(B.const(rw.d_lt_b_false_of_ge), tw, B.nat_lit(2), B.fst(B.fst(hh))))),
                            pr.transport(
                                B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(B.nat_lit(1), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))),
                                T, ge.lt_b(u_new, B.nat_lit(2)),
                                pr.sym(B.bool_t(), ge.lt_b(u_new, B.nat_lit(2)), T, pr.trans(B.bool_t(), ge.lt_b(u_new, B.nat_lit(2)), ge.lt_b(rw_w, B.nat_lit(2)), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(u, B.nat_lit(2))), u_new, rw_w, pr.trans(B.nat(), u_new, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u_old)), rw_w, hrem, pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u_old)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, tw)), rw_w, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u))), u_old, tw, hueq), B.app(B.const(self.d_remap_fst_eq), tw, rw_w, rn)))), B.app(B.const(fg.d_lt_b_true), rw_w, B.nat_lit(2), B.snd(B.fst(hh))))),
                                pr.nat_le_const(1, 1),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # (2) `kpins_from` deletion bounds (deleting gate `k` with `k <= s1`, `lo <= k`, and ALL `lo <= j < k` have `pin_cnt = 0`):
        #   - `d_kpins_del_any`: `kpins_from lo (succ s1) gates <= kpins_from k s1 gates2 + pin_cnt (gates k)`!
        #   - `d_kpins_del_const_r`: if ALSO `rw_w < 2` and `k < r < succ s1` reads `2+n+k`:
        #     `kpins_from lo (succ s1) gates + 1 <= kpins_from k s1 gates2 + pin_cnt (gates k)`!
        #     Wait: if `pin_cnt (gates k) <= 2` (`d_pin_cnt_le2`), that gives `kpins_from lo <= kpins_from k + 1`!
        self.d_pin_cnt_le2 = sb.add_import_def(
            B.pi("g", cc.gate_ty, lambda g: pr.nat_le(self.pin_cnt(g), B.nat_lit(2))),
            B.lam("g", cc.gate_ty, lambda g: B.app(B.const(pr.nat_le_mono_add_d), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(g)), B.nat_lit(2))), B.nat_lit(1), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(g)), B.nat_lit(2))), B.nat_lit(1), B.app(B.const(fg.d_bool_ind_le1), ge.lt_b(B.fst(B.snd(g)), B.nat_lit(2))), B.app(B.const(fg.d_bool_ind_le1), ge.lt_b(B.snd(B.snd(g)), B.nat_lit(2))))),
        )
        # First: if `∀ j, lo <= j < k -> pin_cnt (gates j) = 0`, then `kpins_from lo k gates = 0`!
        self.d_kpins_zero_prefix = sb.add_import_def(
            B.pis(
                [("lo", B.nat()), ("k", B.nat()), ("gates", rw.gates_ty)],
                lambda lo, k, gates: B.arrow(
                    B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))),
                    B.idf(B.nat(), self.kpins_from(lo, k, gates), B.zero()),
                ),
            ),
            B.lams(
                [("lo", B.nat()), ("k", B.nat()), ("gates", rw.gates_ty)],
                lambda lo, k, gates: B.nat_rec(
                    B.lam("kv", B.nat(), lambda kv: B.arrow(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, kv)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))), B.idf(B.nat(), self.kpins_from(lo, kv, gates), B.zero()))),
                    lam_const(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, B.zero())), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))), B.refl_f(B.nat(), B.zero())),
                    B.lam(
                        "m", B.nat(),
                        lambda m: B.lam(
                            "ih", B.arrow(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, m)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))), B.idf(B.nat(), self.kpins_from(lo, m, gates), B.zero())),
                            lambda ih: B.lam(
                                "hall", B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, B.succ(m))), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))),
                                lambda hall: pr.trans(
                                    B.nat(),
                                    pr.add(self.kpins_from(lo, m, gates), bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo))),
                                    pr.add(B.zero(), bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo))),
                                    B.zero(),
                                    pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo)))), self.kpins_from(lo, m, gates), B.zero(), B.app(ih, B.lam("j", B.nat(), lambda j: B.lam("hj", and_f(pr.nat_le(lo, j), pr.nat_lt(j, m)), lambda hj: B.app(hall, j, pair_f(pr.nat_le(lo, j), pr.nat_lt(j, B.succ(m)), B.fst(hj), B.app(B.const(pr.nat_le_succ_r_d), B.succ(j), m, B.snd(hj)))))))),
                                    pr.bool_cases_eq(
                                        ge.lt_b(m, lo), B.idf(B.nat(), bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo)), B.zero()),
                                        lambda hlf: pr.trans(B.nat(), bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo)), self.pin_cnt(B.app(gates, m)), B.zero(), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), c)), ge.lt_b(m, lo), F, hlf), B.app(hall, m, pair_f(pr.nat_le(lo, m), pr.nat_lt(m, B.succ(m)), B.app(B.const(ge.d_lt_b_false_le), m, lo, hlf), B.app(B.const(pr.nat_le_refl_d), B.succ(m))))),
                                        lambda hlt: pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), c)), ge.lt_b(m, lo), T, hlt),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    k,
                ),
            ),
        )
        # Also `kpins_from k k gates2 = 0` ALWAYS (since `j < k -> lt_b j k = T -> term is 0`!):
        self.d_kpins_self_zero = sb.add_import_def(
            B.pis([("k", B.nat()), ("gates", rw.gates_ty)], lambda k, gates: B.idf(B.nat(), self.kpins_from(k, k, gates), B.zero())),
            B.lams([("k", B.nat()), ("gates", rw.gates_ty)], lambda k, gates: B.app(B.const(self.d_kpins_zero_prefix), k, k, gates, B.lam("j", B.nat(), lambda j: B.lam("hj", and_f(pr.nat_le(k, j), pr.nat_lt(j, k)), lambda hj: exfalso_f(B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()), B.app(B.const(ge.d_lt_ne), j, j, B.app(B.const(pr.nat_le_trans_d), B.succ(j), k, j, B.snd(hj), B.fst(hj)), B.refl_f(B.nat(), j))))))),
        )
        # Main `kpins` deletion lemma (`d_kpins_del_le`):
        # For `lo <= k <= s1`, `∀ lo <= j < k, pin_cnt (gates j) = 0`, `del_wire_spec`:
        #   `kpins_from lo (succ s1) gates <= kpins_from k s1 gates2 + pin_cnt (gates k)`!
        self.d_kpins_del_le = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, lo, s1, gates, gates2, k, rw_w, rn: B.arrow(
                    and_f(
                        and_f(pr.nat_le(lo, k), pr.nat_le(k, s1)),
                        and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2)),
                    ),
                    pr.nat_le(self.kpins_from(lo, B.succ(s1), gates), pr.add(self.kpins_from(k, s1, gates2), self.pin_cnt(B.app(gates, k)))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, lo, s1, gates, gates2, k, rw_w, rn: B.lam(
                    "hh", and_f(and_f(pr.nat_le(lo, k), pr.nat_le(k, s1)), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    lambda hh: (
                        lambda tw, h2tw, pk: B.app(
                            B.nat_rec(
                                B.lam("mv", B.nat(), lambda mv: B.arrow(pr.nat_le(k, mv), pr.nat_le(self.kpins_from(lo, B.succ(mv), gates), pr.add(self.kpins_from(k, mv, gates2), pk)))),
                                # `mv = 0`: `k = 0`, `lo = 0` -> `0 + pk <= 0 + pk`!
                                B.lam(
                                    "hk0", pr.nat_le(k, B.zero()),
                                    lambda hk0: (
                                        lambda hk_eq, hlo_eq: pr.transport(
                                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(bool_if(B.nat(), self.pin_cnt(B.app(gates, B.zero())), B.zero(), ge.lt_b(B.zero(), u)), self.pin_cnt(B.app(gates, k)))),
                                            B.zero(), lo, pr.sym(B.nat(), lo, B.zero(), hlo_eq),
                                            pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(self.pin_cnt(B.app(gates, B.zero())), self.pin_cnt(B.app(gates, u)))), B.zero(), k, pr.sym(B.nat(), k, B.zero(), hk_eq), B.app(B.const(pr.nat_le_refl_d), self.pin_cnt(B.app(gates, B.zero())))),
                                        )
                                    )(B.app(B.const(fg.d_le_zero_eq), k, hk0), B.app(B.const(fg.d_le_zero_eq), lo, B.app(B.const(pr.nat_le_trans_d), lo, k, B.zero(), B.fst(B.fst(hh)), hk0))),
                                ),
                                B.lam(
                                    "j", B.nat(),
                                    lambda j: B.lam(
                                        "ih", B.arrow(pr.nat_le(k, j), pr.nat_le(self.kpins_from(lo, B.succ(j), gates), pr.add(self.kpins_from(k, j, gates2), pk))),
                                        lambda ih: B.lam(
                                            "hk", pr.nat_le(k, B.succ(j)),
                                            lambda hk: pr.or_elim(
                                                B.idf(B.nat(), k, B.succ(j)), not_f(B.idf(B.nat(), k, B.succ(j))),
                                                pr.nat_le(self.kpins_from(lo, B.succ(B.succ(j)), gates), pr.add(self.kpins_from(k, B.succ(j), gates2), pk)),
                                                # `k == succ j`: LHS = `kpins_from lo k gates + pin_cnt (gates k) = 0 + pk`, RHS = `0 + pk`!
                                                B.lam(
                                                    "heq", B.idf(B.nat(), k, B.succ(j)),
                                                    lambda heq: pr.transport(
                                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(self.kpins_from(lo, u, gates), bool_if(B.nat(), self.pin_cnt(B.app(gates, u)), B.zero(), ge.lt_b(u, lo))), pr.add(self.kpins_from(k, u, gates2), pk))),
                                                        k, B.succ(j), heq,
                                                        pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(u, bool_if(B.nat(), pk, B.zero(), ge.lt_b(k, lo))), pr.add(self.kpins_from(k, k, gates2), pk))), B.zero(), self.kpins_from(lo, k, gates), pr.sym(B.nat(), self.kpins_from(lo, k, gates), B.zero(), B.app(B.const(self.d_kpins_zero_prefix), lo, k, gates, B.fst(B.snd(hh)))), pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(bool_if(B.nat(), pk, B.zero(), c), pr.add(self.kpins_from(k, k, gates2), pk))), F, ge.lt_b(k, lo), pr.sym(B.bool_t(), ge.lt_b(k, lo), F, B.app(B.const(rw.d_lt_b_false_of_ge), k, lo, B.fst(B.fst(hh)))), B.pair(pr.nat_le(pk, pr.add(self.kpins_from(k, k, gates2), pk)), self.kpins_from(k, k, gates2), B.app(B.const(pr.nat_add_comm), pk, self.kpins_from(k, k, gates2))))),
                                                    ),
                                                ),
                                                # `k != succ j` -> `k <= j`: `lo <= succ j` and `k <= j`, use `ih` + `d_pin_cnt_del_mono`!
                                                B.lam(
                                                    "hne", not_f(B.idf(B.nat(), k, B.succ(j))),
                                                    lambda hne: (
                                                        lambda hkj: pr.transport(
                                                            B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(self.kpins_from(lo, B.succ(j), gates), bool_if(B.nat(), self.pin_cnt(B.app(gates, B.succ(j))), B.zero(), c)), pr.add(self.kpins_from(k, B.succ(j), gates2), pk))),
                                                            F, ge.lt_b(B.succ(j), lo),
                                                            pr.sym(B.bool_t(), ge.lt_b(B.succ(j), lo), F, B.app(B.const(rw.d_lt_b_false_of_ge), B.succ(j), lo, B.app(B.const(pr.nat_le_trans_d), lo, k, B.succ(j), B.fst(B.fst(hh)), hk))),
                                                            pr.transport(
                                                                B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(self.kpins_from(lo, B.succ(j), gates), self.pin_cnt(B.app(gates, B.succ(j)))), pr.add(pr.add(self.kpins_from(k, j, gates2), bool_if(B.nat(), self.pin_cnt(B.app(gates2, j)), B.zero(), c)), pk))),
                                                                F, ge.lt_b(j, k),
                                                                pr.sym(B.bool_t(), ge.lt_b(j, k), F, B.app(B.const(rw.d_lt_b_false_of_ge), j, k, hkj)),
                                                                pr.transport(
                                                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(self.kpins_from(lo, B.succ(j), gates), self.pin_cnt(B.app(gates, B.succ(j)))), u)),
                                                                    pr.add(pr.add(self.kpins_from(k, j, gates2), pk), self.pin_cnt(B.app(gates2, j))),
                                                                    pr.add(pr.add(self.kpins_from(k, j, gates2), self.pin_cnt(B.app(gates2, j))), pk),
                                                                    B.app(B.const(fg.d_add_rswap), self.kpins_from(k, j, gates2), pk, self.pin_cnt(B.app(gates2, j))),
                                                                    B.app(B.const(pr.nat_le_mono_add_d), self.kpins_from(lo, B.succ(j), gates), pr.add(self.kpins_from(k, j, gates2), pk), self.pin_cnt(B.app(gates, B.succ(j))), self.pin_cnt(B.app(gates2, j)), B.app(ih, hkj), B.app(B.const(self.d_pin_cnt_del_mono), tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j), pair_f(pr.nat_le(B.nat_lit(2), tw), fg.del_wires_at(tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j)), h2tw, B.app(B.snd(B.snd(B.snd(hh))), j, hkj)))),
                                                                ),
                                                            ),
                                                        )
                                                    )(B.app(B.const(pr.nat_le_pred_both_d), k, j, B.app(B.const(rw.d_lt_of_lt_succ_ne), k, B.succ(j), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k, B.succ(j), pr.nat_le_const(1, 1), hk), B.app(B.const(rw.d_eq_b_false_of_ne), k, B.succ(j), hne)))),
                                                ),
                                                B.app(B.const(pr.nat_eq_dec_d), k, B.succ(j)),
                                            ),
                                        ),
                                    ),
                                ),
                                s1,
                            ),
                            B.snd(B.fst(hh)),
                        )
                    )(pr.add(B.nat_lit(2), pr.add(n, k)), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n, k))), pr.add(n, k), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k)))), self.pin_cnt(B.app(gates, k))),
                ),
            ),
        )
        # Strict +1 gain version when `rw_w < 2` and reader `r` (`k < r < succ s1`) reads `tw = 2+n+k`:
        # `kpins_from lo (succ s1) gates + 1 <= kpins_from k s1 gates2 + pin_cnt (gates k)`!
        self.d_kpins_del_gain1 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("r", B.nat())],
                lambda n, lo, s1, gates, gates2, k, rw_w, rn, r: B.arrow(
                    and_f(
                        and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, r)), and_f(pr.nat_lt(r, B.succ(s1)), pr.nat_lt(rw_w, B.nat_lit(2)))),
                        and_f(fg.reads_w(B.app(gates, r), pr.add(B.nat_lit(2), pr.add(n, k))), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2))),
                    ),
                    pr.nat_le(pr.add(self.kpins_from(lo, B.succ(s1), gates), B.nat_lit(1)), pr.add(self.kpins_from(k, s1, gates2), self.pin_cnt(B.app(gates, k)))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("gates2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("r", B.nat())],
                lambda n, lo, s1, gates, gates2, k, rw_w, rn, r: B.lam(
                    "hh",
                    and_f(and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, r)), and_f(pr.nat_lt(r, B.succ(s1)), pr.nat_lt(rw_w, B.nat_lit(2)))), and_f(fg.reads_w(B.app(gates, r), pr.add(B.nat_lit(2), pr.add(n, k))), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2)))),
                    lambda hh: (
                        lambda tw, h2tw, pk: B.app(
                            B.nat_rec(
                                B.lam("mv", B.nat(), lambda mv: B.arrow(pr.nat_lt(r, B.succ(mv)), pr.nat_le(pr.add(self.kpins_from(lo, B.succ(mv), gates), B.nat_lit(1)), pr.add(self.kpins_from(k, mv, gates2), pk)))),
                                B.lam("hr0", pr.nat_lt(r, B.nat_lit(1)), lambda hr0: exfalso_f(pr.nat_le(pr.add(self.kpins_from(lo, B.nat_lit(1), gates), B.nat_lit(1)), pr.add(self.kpins_from(k, B.zero(), gates2), pk)), B.app(B.const(pr.nat_not_succ_le_zero_d), k, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(k, u)), r, B.zero(), B.app(B.const(fg.d_le_zero_eq), r, B.app(B.const(pr.nat_le_pred_both_d), r, B.zero(), hr0)), B.snd(B.fst(B.fst(hh))))))),
                                B.lam(
                                    "j", B.nat(),
                                    lambda j: B.lam(
                                        "ih", B.arrow(pr.nat_lt(r, B.succ(j)), pr.nat_le(pr.add(self.kpins_from(lo, B.succ(j), gates), B.nat_lit(1)), pr.add(self.kpins_from(k, j, gates2), pk))),
                                        lambda ih: B.lam(
                                            "hrj", pr.nat_lt(r, B.succ(B.succ(j))),
                                            lambda hrj: (
                                                lambda hkj: pr.transport(
                                                    B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(pr.add(self.kpins_from(lo, B.succ(j), gates), bool_if(B.nat(), self.pin_cnt(B.app(gates, B.succ(j))), B.zero(), c)), B.nat_lit(1)), pr.add(self.kpins_from(k, B.succ(j), gates2), pk))),
                                                    F, ge.lt_b(B.succ(j), lo),
                                                    pr.sym(B.bool_t(), ge.lt_b(B.succ(j), lo), F, B.app(B.const(rw.d_lt_b_false_of_ge), B.succ(j), lo, B.app(B.const(pr.nat_le_trans_d), lo, k, B.succ(j), B.fst(B.fst(B.fst(hh))), B.app(B.const(pr.nat_le_succ_r_d), k, j, hkj)))),
                                                    pr.transport(
                                                        B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(pr.add(self.kpins_from(lo, B.succ(j), gates), self.pin_cnt(B.app(gates, B.succ(j)))), B.nat_lit(1)), pr.add(pr.add(self.kpins_from(k, j, gates2), bool_if(B.nat(), self.pin_cnt(B.app(gates2, j)), B.zero(), c)), pk))),
                                                        F, ge.lt_b(j, k),
                                                        pr.sym(B.bool_t(), ge.lt_b(j, k), F, B.app(B.const(rw.d_lt_b_false_of_ge), j, k, hkj)),
                                                        pr.transport(
                                                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.add(self.kpins_from(lo, B.succ(j), gates), self.pin_cnt(B.app(gates, B.succ(j)))), B.nat_lit(1)), u)),
                                                            pr.add(pr.add(self.kpins_from(k, j, gates2), pk), self.pin_cnt(B.app(gates2, j))),
                                                            pr.add(pr.add(self.kpins_from(k, j, gates2), self.pin_cnt(B.app(gates2, j))), pk),
                                                            B.app(B.const(fg.d_add_rswap), self.kpins_from(k, j, gates2), pk, self.pin_cnt(B.app(gates2, j))),
                                                            pr.or_elim(
                                                                B.idf(B.nat(), r, B.succ(j)), not_f(B.idf(B.nat(), r, B.succ(j))),
                                                                pr.nat_le(pr.add(pr.add(self.kpins_from(lo, B.succ(j), gates), self.pin_cnt(B.app(gates, B.succ(j)))), B.nat_lit(1)), pr.add(pr.add(self.kpins_from(k, j, gates2), pk), self.pin_cnt(B.app(gates2, j)))),
                                                                # `r == succ j`: use `d_kpins_del_le` at `j` + `d_pin_cnt_del_gain1` at `succ j`!
                                                                B.lam(
                                                                    "heq", B.idf(B.nat(), r, B.succ(j)),
                                                                    lambda heq: pr.transport(
                                                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(self.kpins_from(k, j, gates2), pk), self.pin_cnt(B.app(gates2, j))))),
                                                                        pr.add(self.kpins_from(lo, B.succ(j), gates), pr.add(self.pin_cnt(B.app(gates, B.succ(j))), B.nat_lit(1))),
                                                                        pr.add(pr.add(self.kpins_from(lo, B.succ(j), gates), self.pin_cnt(B.app(gates, B.succ(j)))), B.nat_lit(1)),
                                                                        pr.sym(B.nat(), pr.add(pr.add(self.kpins_from(lo, B.succ(j), gates), self.pin_cnt(B.app(gates, B.succ(j)))), B.nat_lit(1)), pr.add(self.kpins_from(lo, B.succ(j), gates), pr.add(self.pin_cnt(B.app(gates, B.succ(j))), B.nat_lit(1))), B.app(B.const(pr.nat_add_assoc), self.kpins_from(lo, B.succ(j), gates), self.pin_cnt(B.app(gates, B.succ(j))), B.nat_lit(1))),
                                                                        B.app(
                                                                            B.const(pr.nat_le_mono_add_d), self.kpins_from(lo, B.succ(j), gates), pr.add(self.kpins_from(k, j, gates2), pk), pr.add(self.pin_cnt(B.app(gates, B.succ(j))), B.nat_lit(1)), self.pin_cnt(B.app(gates2, j)),
                                                                            B.app(B.const(self.d_kpins_del_le), n, lo, j, gates, gates2, k, rw_w, rn, pair_f(and_f(pr.nat_le(lo, k), pr.nat_le(k, j)), and_f(B.pi("m", B.nat(), lambda m: B.arrow(and_f(pr.nat_le(lo, m), pr.nat_lt(m, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero()))), fg.del_wire_spec(n, gates, k, rw_w, rn, gates2)), pair_f(pr.nat_le(lo, k), pr.nat_le(k, j), B.fst(B.fst(B.fst(hh))), hkj), B.snd(B.snd(hh)))),
                                                                            B.app(B.const(self.d_pin_cnt_del_gain1), tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j), pair_f(and_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(rw_w, B.nat_lit(2))), and_f(fg.reads_w(B.app(gates, B.succ(j)), tw), fg.del_wires_at(tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j))), pair_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(rw_w, B.nat_lit(2)), h2tw, B.snd(B.snd(B.fst(hh)))), pair_f(fg.reads_w(B.app(gates, B.succ(j)), tw), fg.del_wires_at(tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(gates, u), tw)), r, B.succ(j), heq, B.fst(B.snd(hh))), B.app(B.snd(B.snd(B.snd(B.snd(hh)))), j, hkj)))),
                                                                        ),
                                                                    ),
                                                                ),
                                                                # `r != succ j` -> `r < succ j`: use `ih` + `d_pin_cnt_del_mono`!
                                                                B.lam(
                                                                    "hne", not_f(B.idf(B.nat(), r, B.succ(j))),
                                                                    lambda hne: pr.transport(
                                                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(self.kpins_from(k, j, gates2), pk), self.pin_cnt(B.app(gates2, j))))),
                                                                        pr.add(pr.add(self.kpins_from(lo, B.succ(j), gates), B.nat_lit(1)), self.pin_cnt(B.app(gates, B.succ(j)))),
                                                                        pr.add(pr.add(self.kpins_from(lo, B.succ(j), gates), self.pin_cnt(B.app(gates, B.succ(j)))), B.nat_lit(1)),
                                                                        B.app(B.const(fg.d_add_rswap), self.kpins_from(lo, B.succ(j), gates), B.nat_lit(1), self.pin_cnt(B.app(gates, B.succ(j)))),
                                                                        B.app(B.const(pr.nat_le_mono_add_d), pr.add(self.kpins_from(lo, B.succ(j), gates), B.nat_lit(1)), pr.add(self.kpins_from(k, j, gates2), pk), self.pin_cnt(B.app(gates, B.succ(j))), self.pin_cnt(B.app(gates2, j)), B.app(ih, B.app(B.const(rw.d_lt_of_lt_succ_ne), r, B.succ(j), hrj, B.app(B.const(rw.d_eq_b_false_of_ne), r, B.succ(j), hne))), B.app(B.const(self.d_pin_cnt_del_mono), tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j), pair_f(pr.nat_le(B.nat_lit(2), tw), fg.del_wires_at(tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(gates2, j)), h2tw, B.app(B.snd(B.snd(B.snd(B.snd(hh)))), j, hkj)))),
                                                                    ),
                                                                ),
                                                                B.app(B.const(pr.nat_eq_dec_d), r, B.succ(j)),
                                                            ),
                                                        ),
                                                    ),
                                                )
                                            )(B.app(B.const(pr.nat_le_pred_both_d), k, j, B.app(B.const(pr.nat_le_trans_d), B.succ(k), r, B.succ(j), B.snd(B.fst(B.fst(hh))), B.app(B.const(pr.nat_le_pred_both_d), r, B.succ(j), hrj)))),
                                        ),
                                    ),
                                ),
                                s1,
                            ),
                            B.fst(B.snd(B.fst(hh))),
                        )
                    )(pr.add(B.nat_lit(2), pr.add(n, k)), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n, k))), pr.add(n, k), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k)))), self.pin_cnt(B.app(gates, k))),
                ),
            ),
        )

        # Helper: `a + b = 0 -> a = 0 /\ b = 0` and `kpins_from lo m gates = 0 -> ∀ lo <= j < m, pin_cnt (gates j) = 0`!
        self.d_add_eq_zero = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(B.idf(B.nat(), pr.add(a, b), B.zero()), and_f(B.idf(B.nat(), a, B.zero()), B.idf(B.nat(), b, B.zero())))),
            B.lams(
                [("a", B.nat()), ("b", B.nat())],
                lambda a, b: B.nat_rec(
                    B.lam("av", B.nat(), lambda av: B.arrow(B.idf(B.nat(), pr.add(av, b), B.zero()), and_f(B.idf(B.nat(), av, B.zero()), B.idf(B.nat(), b, B.zero())))),
                    B.lam("hb", B.idf(B.nat(), b, B.zero()), lambda hb: pair_f(B.idf(B.nat(), B.zero(), B.zero()), B.idf(B.nat(), b, B.zero()), B.refl_f(B.nat(), B.zero()), hb)),
                    B.lam("m", B.nat(), lambda m: lam_const(B.arrow(B.idf(B.nat(), pr.add(m, b), B.zero()), and_f(B.idf(B.nat(), m, B.zero()), B.idf(B.nat(), b, B.zero()))), B.lam("h", B.idf(B.nat(), B.succ(pr.add(m, b)), B.zero()), lambda h: exfalso_f(and_f(B.idf(B.nat(), B.succ(m), B.zero()), B.idf(B.nat(), b, B.zero())), B.app(B.const(pr.nat_zero_ne_succ), pr.add(m, b), pr.sym(B.nat(), B.succ(pr.add(m, b)), B.zero(), h)))))),
                    a,
                ),
            ),
        )
        self.d_kpins_zero_at = sb.add_import_def(
            B.pis(
                [("lo", B.nat()), ("m", B.nat()), ("gates", rw.gates_ty)],
                lambda lo, m, gates: B.arrow(
                    B.idf(B.nat(), self.kpins_from(lo, m, gates), B.zero()),
                    B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, m)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))),
                ),
            ),
            B.lams(
                [("lo", B.nat()), ("m", B.nat()), ("gates", rw.gates_ty)],
                lambda lo, m, gates: B.nat_rec(
                    B.lam("mv", B.nat(), lambda mv: B.arrow(B.idf(B.nat(), self.kpins_from(lo, mv, gates), B.zero()), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, mv)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))))),
                    lam_const(B.idf(B.nat(), B.zero(), B.zero()), B.lam("j", B.nat(), lambda j: B.lam("hj", and_f(pr.nat_le(lo, j), pr.nat_lt(j, B.zero())), lambda hj: exfalso_f(B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), j, B.snd(hj)))))),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(B.idf(B.nat(), self.kpins_from(lo, k, gates), B.zero()), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero())))),
                            lambda ih: B.lam(
                                "hz", B.idf(B.nat(), self.kpins_from(lo, B.succ(k), gates), B.zero()),
                                lambda hz: (
                                    lambda hp: B.lam(
                                        "j", B.nat(),
                                        lambda j: B.lam(
                                            "hj", and_f(pr.nat_le(lo, j), pr.nat_lt(j, B.succ(k))),
                                            lambda hj: pr.or_elim(
                                                B.idf(B.nat(), j, k), not_f(B.idf(B.nat(), j, k)),
                                                B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()),
                                                B.lam("heq", B.idf(B.nat(), j, k), lambda heq: pr.trans(B.nat(), self.pin_cnt(B.app(gates, j)), self.pin_cnt(B.app(gates, k)), B.zero(), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.pin_cnt(B.app(gates, u))), j, k, heq), pr.trans(B.nat(), self.pin_cnt(B.app(gates, k)), bool_if(B.nat(), self.pin_cnt(B.app(gates, k)), B.zero(), ge.lt_b(k, lo)), B.zero(), pr.sym(B.nat(), bool_if(B.nat(), self.pin_cnt(B.app(gates, k)), B.zero(), ge.lt_b(k, lo)), self.pin_cnt(B.app(gates, k)), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), self.pin_cnt(B.app(gates, k)), B.zero(), c)), ge.lt_b(k, lo), F, B.app(B.const(rw.d_lt_b_false_of_ge), k, lo, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(lo, u)), j, k, heq, B.fst(hj))))), B.snd(hp)))),
                                                B.lam("hne", not_f(B.idf(B.nat(), j, k)), lambda hne: B.app(ih, B.fst(hp), j, pair_f(pr.nat_le(lo, j), pr.nat_lt(j, k), B.fst(hj), B.app(B.const(rw.d_lt_of_lt_succ_ne), j, k, B.snd(hj), B.app(B.const(rw.d_eq_b_false_of_ne), j, k, hne))))),
                                                B.app(B.const(pr.nat_eq_dec_d), j, k),
                                            ),
                                        ),
                                    )
                                )(B.app(B.const(self.d_add_eq_zero), self.kpins_from(lo, k, gates), bool_if(B.nat(), self.pin_cnt(B.app(gates, k)), B.zero(), ge.lt_b(k, lo)), hz)),
                            ),
                        ),
                    ),
                    m,
                ),
            ),
        )
        # (3) Find SMALLEST `k` (`lo <= k < s`) with `pin_cnt (gates k) >= 1` (or prove `kpins_from lo s gates = 0`!):
        self.d_find_first_const_pin = sb.add_import_def(
            B.pis(
                [("lo", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty)],
                lambda lo, s, gates: or_f(
                    B.idf(B.nat(), self.kpins_from(lo, s, gates), B.zero()),
                    B.sigma(
                        "k", B.nat(),
                        lambda k: and_f(
                            and_f(pr.nat_le(lo, k), pr.nat_lt(k, s)),
                            and_f(
                                or_f(pr.nat_lt(B.fst(B.snd(B.app(gates, k))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, k))), B.nat_lit(2))),
                                B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("lo", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty)],
                lambda lo, s, gates: (
                    lambda res_ty: B.nat_rec(
                        B.lam("sv", B.nat(), res_ty),
                        inl_f(B.idf(B.nat(), B.zero(), B.zero()), B.sigma("k", B.nat(), lambda k: and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, B.zero())), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(gates, k))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, k))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero())))))), B.refl_f(B.nat(), B.zero())),
                        B.lam(
                            "m", B.nat(),
                            lambda m: B.lam(
                                "ih", res_ty(m),
                                lambda ih: (
                                    lambda t_l, t_r: pr.or_elim(
                                        B.idf(B.nat(), self.kpins_from(lo, m, gates), B.zero()),
                                        B.sigma("k", B.nat(), lambda k: and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, m)), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(gates, k))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, k))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero())))))),
                                        res_ty(B.succ(m)),
                                        # Prefix `lo..m-1` has `kpins = 0` -> check gate `m`!
                                        B.lam(
                                            "hz", B.idf(B.nat(), self.kpins_from(lo, m, gates), B.zero()),
                                            lambda hz: pr.bool_cases_eq(
                                                ge.lt_b(m, lo), res_ty(B.succ(m)),
                                                lambda hlf: pr.bool_cases_eq(
                                                    ge.lt_b(B.fst(B.snd(B.app(gates, m))), B.nat_lit(2)), res_ty(B.succ(m)),
                                                    lambda huf: pr.bool_cases_eq(
                                                        ge.lt_b(B.snd(B.snd(B.app(gates, m))), B.nat_lit(2)), res_ty(B.succ(m)),
                                                        # Neither `u` nor `v` is `< 2` -> `pin_cnt m = 0` -> `kpins_from lo (succ m) = 0`!
                                                        lambda hvf: inl_f(t_l, t_r, pr.trans(B.nat(), pr.add(self.kpins_from(lo, m, gates), bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo))), pr.add(B.zero(), self.pin_cnt(B.app(gates, m))), B.zero(), pr.trans(B.nat(), pr.add(self.kpins_from(lo, m, gates), bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo))), pr.add(B.zero(), bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo))), pr.add(B.zero(), self.pin_cnt(B.app(gates, m))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo)))), self.kpins_from(lo, m, gates), B.zero(), hz), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), c)), ge.lt_b(m, lo), F, hlf)), pr.trans(B.nat(), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(B.app(gates, m))), B.nat_lit(2))), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(B.app(gates, m))), B.nat_lit(2)))), pr.add(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(B.app(gates, m))), B.nat_lit(2)))), B.zero(), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), c), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(B.app(gates, m))), B.nat_lit(2))))), ge.lt_b(B.fst(B.snd(B.app(gates, m))), B.nat_lit(2)), F, huf), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), B.zero(), B.nat_lit(1), c)), ge.lt_b(B.snd(B.snd(B.app(gates, m))), B.nat_lit(2)), F, hvf)))),
                                                        # `v < 2` -> witness `m`!
                                                        lambda hvt: inr_f(t_l, t_r, B.pair(t_r, m, pair_f(and_f(pr.nat_le(lo, m), pr.nat_lt(m, B.succ(m))), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(gates, m))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, m))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, m)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero())))), pair_f(pr.nat_le(lo, m), pr.nat_lt(m, B.succ(m)), B.app(B.const(ge.d_lt_b_false_le), m, lo, hlf), B.app(B.const(pr.nat_le_refl_d), B.succ(m))), pair_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(gates, m))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, m))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, m)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))), inr_f(pr.nat_lt(B.fst(B.snd(B.app(gates, m))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, m))), B.nat_lit(2)), B.app(B.const(ge.d_lt_b_sound), B.snd(B.snd(B.app(gates, m))), B.nat_lit(2), hvt)), B.app(B.const(self.d_kpins_zero_at), lo, m, gates, hz))))),
                                                    ),
                                                    # `u < 2` -> witness `m`!
                                                    lambda hut: inr_f(t_l, t_r, B.pair(t_r, m, pair_f(and_f(pr.nat_le(lo, m), pr.nat_lt(m, B.succ(m))), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(gates, m))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, m))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, m)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero())))), pair_f(pr.nat_le(lo, m), pr.nat_lt(m, B.succ(m)), B.app(B.const(ge.d_lt_b_false_le), m, lo, hlf), B.app(B.const(pr.nat_le_refl_d), B.succ(m))), pair_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(gates, m))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, m))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, m)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))), inl_f(pr.nat_lt(B.fst(B.snd(B.app(gates, m))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, m))), B.nat_lit(2)), B.app(B.const(ge.d_lt_b_sound), B.fst(B.snd(B.app(gates, m))), B.nat_lit(2), hut)), B.app(B.const(self.d_kpins_zero_at), lo, m, gates, hz))))),
                                                ),
                                                # `m < lo` -> `kpins_from lo (succ m) = kpins_from lo m + 0 = 0`!
                                                lambda hlt: inl_f(t_l, t_r, pr.trans(B.nat(), pr.add(self.kpins_from(lo, m, gates), bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo))), pr.add(B.zero(), B.zero()), B.zero(), pr.trans(B.nat(), pr.add(self.kpins_from(lo, m, gates), bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo))), pr.add(B.zero(), bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo))), pr.add(B.zero(), B.zero()), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), ge.lt_b(m, lo)))), self.kpins_from(lo, m, gates), B.zero(), hz), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), self.pin_cnt(B.app(gates, m)), B.zero(), c)), ge.lt_b(m, lo), T, hlt)), B.refl_f(B.nat(), B.zero()))),
                                            ),
                                        ),
                                        # Already found `k < m` -> lift `k < succ m`!
                                        B.lam("hex", B.sigma("k", B.nat(), lambda k: and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, m)), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(gates, k))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, k))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero())))))), lambda hex: inr_f(t_l, t_r, B.pair(t_r, B.fst(hex), pair_f(and_f(pr.nat_le(lo, B.fst(hex)), pr.nat_lt(B.fst(hex), B.succ(m))), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(gates, B.fst(hex)))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, B.fst(hex)))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, B.fst(hex))), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero())))), pair_f(pr.nat_le(lo, B.fst(hex)), pr.nat_lt(B.fst(hex), B.succ(m)), B.fst(B.fst(B.snd(hex))), B.app(B.const(pr.nat_le_succ_r_d), B.succ(B.fst(hex)), m, B.snd(B.fst(B.snd(hex))))), B.snd(B.snd(hex)))))),
                                        ih,
                                    )
                                )(B.idf(B.nat(), self.kpins_from(lo, B.succ(m), gates), B.zero()), B.sigma("k", B.nat(), lambda k: and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, B.succ(m))), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(gates, k))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, k))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero()))))))),
                            ),
                        ),
                        s,
                    )
                )(lambda sv: or_f(B.idf(B.nat(), self.kpins_from(lo, sv, gates), B.zero()), B.sigma("k", B.nat(), lambda k: and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, sv)), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(gates, k))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gates, k))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(gates, j)), B.zero())))))))),
            ),
        )

        # (4) Preservation of `AllLiveFrom`:
        #   - `d_all_live_from_sub`: `AllLiveFrom 0 (succ n1) s C -> AllLiveFrom 0 n1 s C_sub`
        #   - `d_all_live_from_del`: `AllLiveFrom lo n (succ s1) C -> lo <= k <= s1 -> AllLiveFrom k n s1 C_del`
        #   - `d_all_live_from_del_shift`: `AllLiveFrom (succ lo) n (succ s1) C -> AllLiveFrom lo n s1 (del k=0)`!
        self.d_add_succ_l_r = sb.add_import_def(
            B.pis([("n", B.nat()), ("g", B.nat())], lambda n, g: B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(B.succ(n), g)), B.succ(pr.add(B.nat_lit(2), pr.add(n, g))))),
            B.lams([("n", B.nat()), ("g", B.nat())], lambda n, g: B.refl_f(B.nat(), B.succ(B.succ(B.succ(pr.add(n, g)))))),
        )
        self.d_add_succ_r_2 = sb.add_import_def(
            B.pis([("n", B.nat()), ("g", B.nat())], lambda n, g: B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(g))), B.succ(pr.add(B.nat_lit(2), pr.add(n, g))))),
            B.lams([("n", B.nat()), ("g", B.nat())], lambda n, g: pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), pr.add(n, B.succ(g)), B.succ(pr.add(n, g)), B.app(B.const(rw.d_add_succ_r), n, g))),
        )
        self.d_all_live_from_sub = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t())],
                lambda n1, s, p, b: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), s),
                    lambda C: B.pi(
                        "hp", pr.nat_lt(p, B.succ(n1)),
                        lambda hp: B.arrow(
                            self.all_live_from(B.zero(), B.succ(n1), s, C),
                            self.all_live_from(B.zero(), n1, s, B.app(B.const(gt.d_mk_sub_ckt), n1, s, p, b, C, hp)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t())],
                lambda n1, s, p, b: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), s),
                    lambda C: B.lam(
                        "hp", pr.nat_lt(p, B.succ(n1)),
                        lambda hp: B.lam(
                            "hlive", self.all_live_from(B.zero(), B.succ(n1), s, C),
                            lambda hlive: B.lam(
                                "g", B.nat(),
                                lambda g: B.lam(
                                    "hg", and_f(pr.nat_le(B.zero(), g), and_f(pr.nat_lt(g, s), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, g)), B.fst(B.snd(B.app(B.const(gt.d_mk_sub_ckt), n1, s, p, b, C, hp))))))),
                                    lambda hg: (
                                        lambda hp_le_ng, hwc_eq, hne_old: pr.transport(
                                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(1), u)),
                                            fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), pr.add(B.succ(n1), g))),
                                            fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, b), s, pr.add(B.nat_lit(2), pr.add(n1, g))),
                                            pr.sym(B.nat(), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, b), s, pr.add(B.nat_lit(2), pr.add(n1, g))), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), pr.add(B.succ(n1), g))), hwc_eq),
                                            B.app(hlive, g, pair_f(pr.nat_le(B.zero(), g), and_f(pr.nat_lt(g, s), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(B.succ(n1), g)), B.fst(B.snd(C))))), B.fst(hg), pair_f(pr.nat_lt(g, s), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(B.succ(n1), g)), B.fst(B.snd(C)))), B.fst(B.snd(hg)), hne_old))),
                                        )
                                    )(
                                        B.app(B.const(pr.nat_le_trans_d), p, n1, pr.add(n1, g), B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp), B.pair(pr.nat_le(n1, pr.add(n1, g)), g, B.refl_f(B.nat(), pr.add(n1, g)))),
                                        B.app(B.const(fg.d_wcnt_sub_ge), B.fst(C), s, p, b, pr.add(n1, g), B.app(B.const(pr.nat_le_trans_d), p, n1, pr.add(n1, g), B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp), B.pair(pr.nat_le(n1, pr.add(n1, g)), g, B.refl_f(B.nat(), pr.add(n1, g))))),
                                        B.lam("heq", B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(B.succ(n1), g)), B.fst(B.snd(C))), lambda heq: B.app(B.snd(B.snd(hg)), pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C)))), pr.add(B.nat_lit(2), pr.add(n1, g)), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.succ(pr.add(B.nat_lit(2), pr.add(n1, g))))), pr.add(B.nat_lit(2), pr.add(n1, g)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, u))), B.fst(B.snd(C)), B.succ(pr.add(B.nat_lit(2), pr.add(n1, g))), pr.sym(B.nat(), B.succ(pr.add(B.nat_lit(2), pr.add(n1, g))), B.fst(B.snd(C)), heq)), B.app(B.const(fg.d_remap_fst_succ_ge), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, pr.add(B.nat_lit(2), pr.add(n1, g)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), p, pr.add(n1, g), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_trans_d), p, n1, pr.add(n1, g), B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp), B.pair(pr.nat_le(n1, pr.add(n1, g)), g, B.refl_f(B.nat(), pr.add(n1, g)))))))))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Reusable standalone `d_mk_del_wire_spec` (polymorphic `op_new/u_new/v_new` -> ZERO `d_apply_neg_op` unfolding!)
        d_gate_wires_of_eq = sb.add_import_def(
            B.pis(
                [("op_new", cc.op_b2_ty), ("u_new", B.nat()), ("v_new", B.nat()), ("g_new", cc.gate_ty)],
                lambda op_new, u_new, v_new, g_new: B.arrow(
                    B.idf(cc.gate_ty, g_new, pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), op_new, pair_f(B.nat(), B.nat(), u_new, v_new))),
                    and_f(B.idf(B.nat(), B.fst(B.snd(g_new)), u_new), B.idf(B.nat(), B.snd(B.snd(g_new)), v_new)),
                ),
            ),
            B.lams(
                [("op_new", cc.op_b2_ty), ("u_new", B.nat()), ("v_new", B.nat()), ("g_new", cc.gate_ty)],
                lambda op_new, u_new, v_new, g_new: B.lam(
                    "heq", B.idf(cc.gate_ty, g_new, pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), op_new, pair_f(B.nat(), B.nat(), u_new, v_new))),
                    lambda heq: (
                        lambda rhs: pair_f(
                            B.idf(B.nat(), B.fst(B.snd(g_new)), u_new), B.idf(B.nat(), B.snd(B.snd(g_new)), v_new),
                            pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.fst(B.snd(g))), g_new, rhs, heq),
                            pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.snd(B.snd(g))), g_new, rhs, heq),
                        )
                    )(pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), op_new, pair_f(B.nat(), B.nat(), u_new, v_new))),
                ),
            ),
        )
        d_del_wires_lt_of_eq = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty)],
                lambda tw, rw_w, rn, g_old, g_new: B.arrow(
                    and_f(B.idf(cc.gate_ty, g_new, g_old), and_f(pr.nat_lt(B.fst(B.snd(g_old)), tw), pr.nat_lt(B.snd(B.snd(g_old)), tw))),
                    fg.del_wires_at(tw, rw_w, rn, g_old, g_new),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g_old", cc.gate_ty), ("g_new", cc.gate_ty)],
                lambda tw, rw_w, rn, g_old, g_new: B.lam(
                    "hh", and_f(B.idf(cc.gate_ty, g_new, g_old), and_f(pr.nat_lt(B.fst(B.snd(g_old)), tw), pr.nat_lt(B.snd(B.snd(g_old)), tw))),
                    lambda hh: pair_f(
                        B.idf(B.nat(), B.fst(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old))))),
                        B.idf(B.nat(), B.snd(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old))))),
                        pr.trans(B.nat(), B.fst(B.snd(g_new)), B.fst(B.snd(g_old)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.fst(B.snd(g))), g_new, g_old, B.fst(hh)), pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), B.fst(B.snd(g_old)), B.app(B.const(fg.d_remap_fst_lt), tw, rw_w, rn, B.fst(B.snd(g_old)), B.fst(B.snd(hh))))),
                        pr.trans(B.nat(), B.snd(B.snd(g_new)), B.snd(B.snd(g_old)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.snd(B.snd(g))), g_new, g_old, B.fst(hh)), pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))), B.snd(B.snd(g_old)), B.app(B.const(fg.d_remap_fst_lt), tw, rw_w, rn, B.snd(B.snd(g_old)), B.snd(B.snd(hh))))),
                    ),
                ),
            ),
        )
        d_mk_del_wire_ge = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("gates", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("j", B.nat())],
                lambda n, gates, k, rw_w, rn, j: B.arrow(
                    pr.nat_le(k, j),
                    fg.del_wires_at(pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(gates, B.succ(j)), B.app(B.const(rw.d_del_gates), n, gates, k, rw_w, rn, j)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("gates", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("j", B.nat())],
                lambda n, gates, k, rw_w, rn, j: B.lam(
                    "hj", pr.nat_le(k, j),
                    lambda hj: (
                        lambda tw, go, ctx: (
                            lambda ru, rv: B.app(
                                B.const(d_gate_wires_of_eq),
                                B.app(B.const(rw.d_apply_neg_op), B.fst(go), B.snd(ru), B.snd(rv)), B.fst(ru), B.fst(rv),
                                B.app(B.const(rw.d_del_gates), n, gates, k, rw_w, rn, j),
                                B.app(B.const(rw.d_del_gates_ge), ctx, j, B.app(B.const(rw.d_lt_b_false_of_ge), j, k, hj)),
                            )
                        )(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(go))), B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(go))))
                    )(pr.add(B.nat_lit(2), pr.add(n, k)), B.app(gates, B.succ(j)), pair_f(B.prod(B.nat(), rw.gates_ty), B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), pair_f(B.nat(), rw.gates_ty, n, gates), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn)))),
                ),
            ),
        )
        d_mk_del_wire_lt = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("j", B.nat())],
                lambda n, s1, gates, k, rw_w, rn, j: B.arrow(
                    and_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), gates), and_f(pr.nat_le(k, s1), pr.nat_lt(j, k))),
                    fg.del_wires_at(pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(gates, j), B.app(B.const(rw.d_del_gates), n, gates, k, rw_w, rn, j)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("j", B.nat())],
                lambda n, s1, gates, k, rw_w, rn, j: B.lam(
                    "hh", and_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), gates), and_f(pr.nat_le(k, s1), pr.nat_lt(j, k))),
                    lambda hh: (
                        lambda tw, ctx, gj, g2j, hacyc_j, h2j_lt: B.app(
                            B.const(d_del_wires_lt_of_eq), tw, rw_w, rn, gj, g2j,
                            pair_f(B.idf(cc.gate_ty, g2j, gj), and_f(pr.nat_lt(B.fst(B.snd(gj)), tw), pr.nat_lt(B.snd(B.snd(gj)), tw)), B.app(B.const(rw.d_del_gates_lt), ctx, j, B.app(B.const(fg.d_lt_b_true), j, k, B.snd(B.snd(hh)))), pair_f(pr.nat_lt(B.fst(B.snd(gj)), tw), pr.nat_lt(B.snd(B.snd(gj)), tw), B.app(B.const(pr.nat_le_trans_d), B.succ(B.fst(B.snd(gj))), pr.add(B.nat_lit(2), pr.add(n, j)), tw, B.fst(hacyc_j), h2j_lt), B.app(B.const(pr.nat_le_trans_d), B.succ(B.snd(B.snd(gj))), pr.add(B.nat_lit(2), pr.add(n, j)), tw, B.snd(hacyc_j), h2j_lt))),
                        )
                    )(
                        pr.add(B.nat_lit(2), pr.add(n, k)),
                        pair_f(B.prod(B.nat(), rw.gates_ty), B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), pair_f(B.nat(), rw.gates_ty, n, gates), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn))),
                        B.app(gates, j),
                        B.app(B.const(rw.d_del_gates), n, gates, k, rw_w, rn, j),
                        B.app(B.fst(hh), j, B.app(B.const(pr.nat_le_trans_d), B.succ(j), k, B.succ(s1), B.snd(B.snd(hh)), B.app(B.const(pr.nat_le_succ_r_d), k, s1, B.fst(B.snd(hh))))),
                        B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, j), pr.add(n, k), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, j, k, B.app(B.const(pr.nat_le_refl_d), n), B.app(B.const(pr.nat_le_trans_d), j, B.succ(j), k, B.app(B.const(rw.d_le_succ_self), j), B.snd(B.snd(hh))))),
                    ),
                ),
            ),
        )
        self.d_mk_del_wire_spec = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, k, rw_w, rn: B.arrow(
                    and_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), gates), pr.nat_le(k, s1)),
                    fg.del_wire_spec(n, gates, k, rw_w, rn, B.app(B.const(rw.d_del_gates), n, gates, k, rw_w, rn)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("gates", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, gates, k, rw_w, rn: B.lam(
                    "hh", and_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), gates), pr.nat_le(k, s1)),
                    lambda hh: (
                        lambda tw, g2: pair_f(
                            B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, k), fg.del_wires_at(tw, rw_w, rn, B.app(gates, j), B.app(g2, j)))),
                            B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_le(k, j), fg.del_wires_at(tw, rw_w, rn, B.app(gates, B.succ(j)), B.app(g2, j)))),
                            B.lam("j", B.nat(), lambda j: B.lam("hj", pr.nat_lt(j, k), lambda hj: B.app(B.const(d_mk_del_wire_lt), n, s1, gates, k, rw_w, rn, j, pair_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), gates), and_f(pr.nat_le(k, s1), pr.nat_lt(j, k)), B.fst(hh), pair_f(pr.nat_le(k, s1), pr.nat_lt(j, k), B.snd(hh), hj))))),
                            B.lam("j", B.nat(), lambda j: B.lam("hj", pr.nat_le(k, j), lambda hj: B.app(B.const(d_mk_del_wire_ge), n, gates, k, rw_w, rn, j, hj))),
                        )
                    )(pr.add(B.nat_lit(2), pr.add(n, k)), B.app(B.const(rw.d_del_gates), n, gates, k, rw_w, rn)),
                ),
            ),
        )
        # `d_all_live_from_del_go`: takes `C2` + flat curried arguments (ZERO nested `pair_f` duplication!)
        d_all_live_from_del_go = sb.add_import_def(
            B.pis(
                [("lo", B.nat()), ("lo2", B.nat()), ("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda lo, lo2, n, s1, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "C2", cc.circuit_ty(n, s1),
                        lambda C2: B.arrow(
                            and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                            B.arrow(
                                and_f(pr.nat_le(k, lo2), and_f(pr.nat_le(lo, B.succ(lo2)), self.all_live_from(lo, n, B.succ(s1), C))),
                                B.arrow(
                                    fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)),
                                    B.arrow(
                                        B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                        self.all_live_from(lo2, n, s1, C2),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("lo", B.nat()), ("lo2", B.nat()), ("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda lo, lo2, n, s1, k, rw_w, rn: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "C2", cc.circuit_ty(n, s1),
                        lambda C2: B.lam(
                            "hh", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                            lambda hh: B.lam(
                                "hctx", and_f(pr.nat_le(k, lo2), and_f(pr.nat_le(lo, B.succ(lo2)), self.all_live_from(lo, n, B.succ(s1), C))),
                                lambda hctx: B.lam(
                                    "dws", fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)),
                                    lambda dws: B.lam(
                                        "how2", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                        lambda how2: B.lam(
                                            "g", B.nat(),
                                            lambda g: B.lam(
                                                "hg", and_f(pr.nat_le(lo2, g), and_f(pr.nat_lt(g, s1), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), B.fst(B.snd(C2)))))),
                                                lambda hg: (
                                                    lambda w_g, hwc_eq, hne_old: pr.transport(
                                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(1), u)),
                                                        fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, B.succ(g)))),
                                                        fg.wcnt(B.fst(C2), s1, w_g),
                                                        pr.sym(B.nat(), fg.wcnt(B.fst(C2), s1, w_g), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, B.succ(g)))), pr.trans(B.nat(), fg.wcnt(B.fst(C2), s1, w_g), fg.wcnt(B.fst(C), B.succ(s1), B.succ(w_g)), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, B.succ(g)))), hwc_eq, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: fg.wcnt(B.fst(C), B.succ(s1), u)), B.succ(w_g), pr.add(B.nat_lit(2), pr.add(n, B.succ(g))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(g))), B.succ(w_g), B.app(B.const(self.d_add_succ_r_2), n, g))))),
                                                        B.app(B.snd(B.snd(hctx)), B.succ(g), pair_f(pr.nat_le(lo, B.succ(g)), and_f(pr.nat_lt(B.succ(g), B.succ(s1)), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(g))), B.fst(B.snd(C))))), B.app(B.const(pr.nat_le_trans_d), lo, B.succ(lo2), B.succ(g), B.fst(B.snd(hctx)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), lo2, g, pr.nat_le_const(1, 1), B.fst(hg))), pair_f(pr.nat_lt(B.succ(g), B.succ(s1)), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(g))), B.fst(B.snd(C)))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), B.succ(g), s1, pr.nat_le_const(1, 1), B.fst(B.snd(hg))), hne_old))),
                                                    )
                                                )(
                                                    pr.add(B.nat_lit(2), pr.add(n, g)),
                                                    B.app(B.const(self.d_wcnt_del_ge_eq), n, s1, B.fst(C), B.fst(C2), k, rw_w, rn, pr.add(B.nat_lit(2), pr.add(n, g)), pair_f(and_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C)), B.app(B.const(cc.acyclic_d), n, s1, B.fst(C2))), and_f(pr.nat_le(k, s1), and_f(pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, k)), pr.add(B.nat_lit(2), pr.add(n, g))), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))), fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2))))), pair_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C)), B.app(B.const(cc.acyclic_d), n, s1, B.fst(C2)), B.fst(B.snd(B.snd(C))), B.fst(B.snd(B.snd(C2)))), pair_f(pr.nat_le(k, s1), and_f(pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, k)), pr.add(B.nat_lit(2), pr.add(n, g))), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))), fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)))), B.fst(hh), pair_f(pr.nat_le(pr.add(B.nat_lit(2), pr.add(n, k)), pr.add(B.nat_lit(2), pr.add(n, g))), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))), fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, k), pr.add(n, g), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, k, g, B.app(B.const(pr.nat_le_refl_d), n), B.app(B.const(pr.nat_le_trans_d), k, lo2, g, B.fst(hctx), B.fst(hg)))), pair_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))), fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)), B.snd(hh), dws))))),
                                                    B.lam("heq", B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(g))), B.fst(B.snd(C))), lambda heq: B.app(B.snd(B.snd(hg)), pr.sym(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), pr.add(n, g)), pr.trans(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), pr.add(B.nat_lit(2), pr.add(n, g)), how2, pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.succ(pr.add(B.nat_lit(2), pr.add(n, g))))), pr.add(B.nat_lit(2), pr.add(n, g)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, u))), B.fst(B.snd(C)), B.succ(pr.add(B.nat_lit(2), pr.add(n, g))), pr.trans(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, B.succ(g))), B.succ(pr.add(B.nat_lit(2), pr.add(n, g))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(g))), B.fst(B.snd(C)), heq), B.app(B.const(self.d_add_succ_r_2), n, g))), B.app(B.const(fg.d_remap_fst_succ_ge), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, pr.add(B.nat_lit(2), pr.add(n, g)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, k), pr.add(n, g), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, k, g, B.app(B.const(pr.nat_le_refl_d), n), B.app(B.const(pr.nat_le_trans_d), k, lo2, g, B.fst(hctx), B.fst(hg)))))))))),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_all_live_from_del_go = d_all_live_from_del_go
        # Pure-parts CPS eliminators `d_with_del_ckt`, `d_with_del_dead_ckt`, `d_with_sub_ckt`:
        # `rw.d_del_acyclic` is NEVER inside `OP_FST(OP_PAIR(...))`, so NBE NEVER evaluates `d_del_acyclic`!
        unread_after = lambda n, gates, s1, k: B.pi(
            "j", B.nat(),
            lambda j: B.arrow(
                and_f(pr.nat_lt(k, j), pr.nat_lt(j, B.succ(s1))),
                and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, j))), pr.add(B.nat_lit(2), pr.add(n, k)))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, j))), pr.add(B.nat_lit(2), pr.add(n, k))))),
            ),
        )
        self.unread_after = unread_after
        d_del_eval_pt_raw = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "hh", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                        lambda hh: B.pi(
                            "x", cc.assign_ty,
                            lambda x: B.arrow(
                                B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)),
                                B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn), x, s1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(n, B.succ(s1), C, x))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                        lambda hh: B.lam(
                            "x", cc.assign_ty,
                            lambda x: B.lam(
                                "hkeq", B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)),
                                lambda hkeq: (
                                    lambda gates, out_w, tw, dg, ow_new: B.app(
                                        B.const(gt.d_eval_wn_to_xor),
                                        B.app(B.const(cc.eval_table_d), n, dg, x, s1), ow_new,
                                        B.snd(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, out_w)),
                                        B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(s1), out_w),
                                        B.app(
                                            B.const(rw.d_del_eval_equiv),
                                            pair_f(B.prod(B.nat(), cc.assign_ty), B.prod(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))), pair_f(B.nat(), cc.assign_ty, n, x), pair_f(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), gates, pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn)))),
                                            s1, out_w,
                                            pair_f(and_f(pr.nat_le(k, s1), B.app(B.const(cc.acyclic_d), n, B.succ(s1), gates)), and_f(pr.nat_lt(rw_w, tw), and_f(pr.nat_lt(out_w, pr.add(B.nat_lit(2), pr.add(n, B.succ(s1)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), tw), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, gates, x, k), rw_w, rn)))), pair_f(pr.nat_le(k, s1), B.app(B.const(cc.acyclic_d), n, B.succ(s1), gates), B.fst(hh), B.fst(B.snd(B.snd(C)))), pair_f(pr.nat_lt(rw_w, tw), and_f(pr.nat_lt(out_w, pr.add(B.nat_lit(2), pr.add(n, B.succ(s1)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), tw), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, gates, x, k), rw_w, rn))), B.snd(hh), pair_f(pr.nat_lt(out_w, pr.add(B.nat_lit(2), pr.add(n, B.succ(s1)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), tw), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, gates, x, k), rw_w, rn)), B.snd(B.snd(B.snd(C))), hkeq))),
                                        ),
                                    )
                                )(B.fst(C), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k)), B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_del_dead_eval_raw = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "hks", pr.nat_le(k, s1),
                        lambda hks: B.arrow(
                            and_f(unread_after(n, B.fst(C), s1, k), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k))))),
                            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, B.zero(), F), x, s1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C))))), cc.eval_circuit(n, B.succ(s1), C, x))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hks", pr.nat_le(k, s1),
                        lambda hks: B.lam(
                            "hd", and_f(unread_after(n, B.fst(C), s1, k), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k))))),
                            lambda hd: B.lam(
                                "x", cc.assign_ty,
                                lambda x: B.app(
                                    B.const(rw.d_del_eval_dead),
                                    pair_f(B.prod(B.nat(), cc.assign_ty), B.prod(rw.gates_ty, B.nat()), pair_f(B.nat(), cc.assign_ty, n, x), pair_f(rw.gates_ty, B.nat(), B.fst(C), k)),
                                    s1, B.fst(B.snd(C)),
                                    pair_f(and_f(pr.nat_le(k, s1), B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C))), and_f(unread_after(n, B.fst(C), s1, k), and_f(pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, B.succ(s1)))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k)))))), pair_f(pr.nat_le(k, s1), B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C)), hks, B.fst(B.snd(B.snd(C)))), pair_f(unread_after(n, B.fst(C), s1, k), and_f(pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, B.succ(s1)))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k))))), B.fst(hd), pair_f(pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, B.succ(s1)))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k)))), B.snd(B.snd(B.snd(C))), B.snd(hd)))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_mk_del_from_parts = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pis(
                        [("g2", rw.gates_ty), ("ow2", B.nat())],
                        lambda g2, ow2: B.arrow(
                            B.app(B.const(cc.acyclic_d), n, s1, g2),
                            B.arrow(
                                pr.nat_lt(ow2, pr.add(B.nat_lit(2), pr.add(n, s1))),
                                B.arrow(
                                    fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, g2),
                                    B.arrow(
                                        B.idf(B.nat(), ow2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                        B.arrow(
                                            B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s1), B.app(B.const(cc.basis_u2_d), B.fst(B.app(g2, j))))),
                                            B.arrow(
                                                B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g2, x, s1, ow2), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(n, B.succ(s1), C, x))))),
                                                B.pi(
                                                    "R", B.sort_f(0),
                                                    lambda R: B.arrow(
                                                        B.pi(
                                                            "C2", cc.circuit_ty(n, s1),
                                                            lambda C2: B.arrow(
                                                                fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)),
                                                                B.arrow(
                                                                    B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                                                    B.arrow(
                                                                        cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2),
                                                                        B.arrow(
                                                                            B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(n, B.succ(s1), C, x))))),
                                                                            R,
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                        R,
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lams(
                        [("g2", rw.gates_ty), ("ow2", B.nat())],
                        lambda g2, ow2: B.lam(
                            "hacyc2", B.app(B.const(cc.acyclic_d), n, s1, g2),
                            lambda hacyc2: B.lam(
                                "hout2", pr.nat_lt(ow2, pr.add(B.nat_lit(2), pr.add(n, s1))),
                                lambda hout2: B.lam(
                                    "dws", fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, g2),
                                    lambda dws: B.lam(
                                        "how2", B.idf(B.nat(), ow2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                        lambda how2: B.lam(
                                            "hu2_2", B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s1), B.app(B.const(cc.basis_u2_d), B.fst(B.app(g2, j))))),
                                            lambda hu2_2: B.lam(
                                                "hev2", B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g2, x, s1, ow2), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(n, B.succ(s1), C, x))))),
                                                lambda hev2: B.lam(
                                                    "R", B.sort_f(0),
                                                    lambda R: B.lam(
                                                        "cont",
                                                        B.pi("C2", cc.circuit_ty(n, s1), lambda C2: B.arrow(fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)), B.arrow(B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))), B.arrow(cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2), B.arrow(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(n, B.succ(s1), C, x))))), R))))),
                                                        lambda cont: B.app(
                                                            cont,
                                                            B.pair(cc.circuit_ty(n, s1), g2, B.pair(B.sigma("ow", B.nat(), lambda ow: and_f(B.app(B.const(cc.acyclic_d), n, s1, g2), pr.nat_lt(ow, pr.add(B.nat_lit(2), pr.add(n, s1))))), ow2, pair_f(B.app(B.const(cc.acyclic_d), n, s1, g2), pr.nat_lt(ow2, pr.add(B.nat_lit(2), pr.add(n, s1))), hacyc2, hout2))),
                                                            dws, how2, hu2_2, hev2,
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # 3-stage curried budget split (`step1` discharges `acyc+out`, `step2` discharges `dws+how+ev`, `d_with_del_ckt` discharges `d_del_u2`!)
        # Each stage checks at most ONE `d_del_gates` property (~1.5M << 4.19M arena cap!).
        del_cont_ty = lambda n, s1, k, rw_w, rn, C: B.pi(
            "R", B.sort_f(0),
            lambda R: B.arrow(
                B.pi(
                    "C2", cc.circuit_ty(n, s1),
                    lambda C2: B.arrow(
                        fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)),
                        B.arrow(
                            B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                            B.arrow(
                                cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(n, B.succ(s1), C, x))))),
                                    R,
                                ),
                            ),
                        ),
                    ),
                ),
                R,
            ),
        )
        d_with_del_s1 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "hh", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                        lambda hh: B.arrow(
                            fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn)),
                            B.arrow(
                                B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                B.arrow(
                                    B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s1), B.app(B.const(cc.basis_u2_d), B.fst(B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn, j))))),
                                    B.arrow(
                                        B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn), x, s1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(n, B.succ(s1), C, x))))),
                                        del_cont_ty(n, s1, k, rw_w, rn, C),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                        lambda hh: (
                            lambda tw, lim, dg, ow_new, htw_le, hlim_eq, del_ctx: B.app(
                                B.const(d_mk_del_from_parts), n, s1, k, rw_w, rn, C, dg, ow_new,
                                B.app(B.const(rw.d_del_acyclic), del_ctx, pair_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C)), pr.nat_lt(rw_w, tw), B.fst(B.snd(B.snd(C))), B.snd(hh))),
                                B.app(B.const(rw.d_remap_lt), tw, rw_w, rn, lim, B.fst(B.snd(C)), htw_le, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), tw, lim, B.snd(hh), htw_le), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(B.fst(B.snd(C)), u)), pr.add(B.nat_lit(2), pr.add(n, B.succ(s1))), B.succ(lim), hlim_eq, B.snd(B.snd(B.snd(C))))),
                            )
                        )(
                            pr.add(B.nat_lit(2), pr.add(n, k)), pr.add(B.nat_lit(2), pr.add(n, s1)),
                            B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn),
                            B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))),
                            B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, k), pr.add(n, s1), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, k, s1, B.app(B.const(pr.nat_le_refl_d), n), B.fst(hh))),
                            B.app(B.const(self.d_add_succ_r_2), n, s1),
                            pair_f(B.prod(B.nat(), B.nat()), B.prod(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))), pair_f(B.nat(), B.nat(), n, s1), pair_f(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), B.fst(C), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn)))),
                        ),
                    ),
                ),
            ),
        )
        d_with_del_s2 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "hh", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                        lambda hh: B.arrow(
                            B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s1), B.app(B.const(cc.basis_u2_d), B.fst(B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn, j))))),
                            B.arrow(
                                B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn), x, s1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(n, B.succ(s1), C, x))))),
                                del_cont_ty(n, s1, k, rw_w, rn, C),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                        lambda hh: B.app(
                            B.const(d_with_del_s1), n, s1, k, rw_w, rn, C, hh,
                            B.app(B.const(self.d_mk_del_wire_spec), n, s1, B.fst(C), k, rw_w, rn, pair_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C)), pr.nat_le(k, s1), B.fst(B.snd(B.snd(C))), B.fst(hh))),
                            B.refl_f(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                        ),
                    ),
                ),
            ),
        )
        self.d_with_del_ckt = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "hh", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                        lambda hh: B.arrow(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), del_cont_ty(n, s1, k, rw_w, rn, C)),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                        lambda hh: B.lam(
                            "hu2", cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C),
                            lambda hu2: B.app(
                                B.const(d_with_del_s2), n, s1, k, rw_w, rn, C, hh,
                                B.app(B.const(rw.d_del_u2), pair_f(B.prod(B.nat(), B.nat()), B.prod(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))), pair_f(B.nat(), B.nat(), n, s1), pair_f(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), B.fst(C), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn)))), hu2),
                                B.app(B.const(d_del_eval_pt_raw), n, s1, k, rw_w, rn, C, hh),
                            ),
                        ),
                    ),
                ),
            ),
        )
        del_dead_cont_ty = lambda n, s1, k, C: B.pi(
            "R", B.sort_f(0),
            lambda R: B.arrow(
                B.pi(
                    "C2", cc.circuit_ty(n, s1),
                    lambda C2: B.arrow(
                        fg.del_wire_spec(n, B.fst(C), k, B.zero(), F, B.fst(C2)),
                        B.arrow(
                            B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C))))),
                            B.arrow(
                                cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2),
                                B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), cc.eval_circuit(n, B.succ(s1), C, x))), R),
                            ),
                        ),
                    ),
                ),
                R,
            ),
        )
        d_mk_del_dead_from_parts = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pis(
                        [("g2", rw.gates_ty), ("ow2", B.nat())],
                        lambda g2, ow2: B.arrow(
                            B.app(B.const(cc.acyclic_d), n, s1, g2),
                            B.arrow(
                                pr.nat_lt(ow2, pr.add(B.nat_lit(2), pr.add(n, s1))),
                                B.arrow(
                                    fg.del_wire_spec(n, B.fst(C), k, B.zero(), F, g2),
                                    B.arrow(
                                        B.idf(B.nat(), ow2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C))))),
                                        B.arrow(
                                            B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s1), B.app(B.const(cc.basis_u2_d), B.fst(B.app(g2, j))))),
                                            B.arrow(
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g2, x, s1, ow2), cc.eval_circuit(n, B.succ(s1), C, x))),
                                                del_dead_cont_ty(n, s1, k, C),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lams(
                        [("g2", rw.gates_ty), ("ow2", B.nat())],
                        lambda g2, ow2: B.lam(
                            "hacyc2", B.app(B.const(cc.acyclic_d), n, s1, g2),
                            lambda hacyc2: B.lam(
                                "hout2", pr.nat_lt(ow2, pr.add(B.nat_lit(2), pr.add(n, s1))),
                                lambda hout2: B.lam(
                                    "dws", fg.del_wire_spec(n, B.fst(C), k, B.zero(), F, g2),
                                    lambda dws: B.lam(
                                        "how2", B.idf(B.nat(), ow2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C))))),
                                        lambda how2: B.lam(
                                            "hu2_2", B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s1), B.app(B.const(cc.basis_u2_d), B.fst(B.app(g2, j))))),
                                            lambda hu2_2: B.lam(
                                                "hdead2", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g2, x, s1, ow2), cc.eval_circuit(n, B.succ(s1), C, x))),
                                                lambda hdead2: B.lam(
                                                    "R", B.sort_f(0),
                                                    lambda R: B.lam(
                                                        "cont",
                                                        B.pi("C2", cc.circuit_ty(n, s1), lambda C2: B.arrow(fg.del_wire_spec(n, B.fst(C), k, B.zero(), F, B.fst(C2)), B.arrow(B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C))))), B.arrow(cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2), B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), cc.eval_circuit(n, B.succ(s1), C, x))), R))))),
                                                        lambda cont: B.app(
                                                            cont,
                                                            B.pair(cc.circuit_ty(n, s1), g2, B.pair(B.sigma("ow", B.nat(), lambda ow: and_f(B.app(B.const(cc.acyclic_d), n, s1, g2), pr.nat_lt(ow, pr.add(B.nat_lit(2), pr.add(n, s1))))), ow2, pair_f(B.app(B.const(cc.acyclic_d), n, s1, g2), pr.nat_lt(ow2, pr.add(B.nat_lit(2), pr.add(n, s1))), hacyc2, hout2))),
                                                            dws, how2, hu2_2, hdead2,
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_with_del_dead_s1 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "hks", pr.nat_le(k, s1),
                        lambda hks: B.arrow(
                            fg.del_wire_spec(n, B.fst(C), k, B.zero(), F, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, B.zero(), F)),
                            B.arrow(
                                B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C))))),
                                B.arrow(
                                    B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s1), B.app(B.const(cc.basis_u2_d), B.fst(B.app(B.const(rw.d_del_gates), n, B.fst(C), k, B.zero(), F, j))))),
                                    B.arrow(
                                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, B.zero(), F), x, s1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C))))), cc.eval_circuit(n, B.succ(s1), C, x))),
                                        del_dead_cont_ty(n, s1, k, C),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hks", pr.nat_le(k, s1),
                        lambda hks: (
                            lambda tw, lim, dg, ow_new, h0_lt, htw_le, hlim_eq, del_ctx: B.app(
                                B.const(d_mk_del_dead_from_parts), n, s1, k, C, dg, ow_new,
                                B.app(B.const(rw.d_del_acyclic), del_ctx, pair_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C)), pr.nat_lt(B.zero(), tw), B.fst(B.snd(B.snd(C))), h0_lt)),
                                B.app(B.const(rw.d_remap_lt), tw, B.zero(), F, lim, B.fst(B.snd(C)), htw_le, B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), tw, lim, h0_lt, htw_le), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(B.fst(B.snd(C)), u)), pr.add(B.nat_lit(2), pr.add(n, B.succ(s1))), B.succ(lim), hlim_eq, B.snd(B.snd(B.snd(C))))),
                            )
                        )(
                            pr.add(B.nat_lit(2), pr.add(n, k)), pr.add(B.nat_lit(2), pr.add(n, s1)),
                            B.app(B.const(rw.d_del_gates), n, B.fst(C), k, B.zero(), F),
                            B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C)))),
                            B.pair(pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(n, k))), B.succ(pr.add(n, k)), B.refl_f(B.nat(), B.succ(B.succ(pr.add(n, k))))),
                            B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, k), pr.add(n, s1), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, k, s1, B.app(B.const(pr.nat_le_refl_d), n), hks)),
                            B.app(B.const(self.d_add_succ_r_2), n, s1),
                            pair_f(B.prod(B.nat(), B.nat()), B.prod(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))), pair_f(B.nat(), B.nat(), n, s1), pair_f(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), B.fst(C), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), B.zero(), F)))),
                        ),
                    ),
                ),
            ),
        )
        d_with_del_dead_s2 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "hks", pr.nat_le(k, s1),
                        lambda hks: B.arrow(
                            B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s1), B.app(B.const(cc.basis_u2_d), B.fst(B.app(B.const(rw.d_del_gates), n, B.fst(C), k, B.zero(), F, j))))),
                            B.arrow(
                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, B.zero(), F), x, s1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C))))), cc.eval_circuit(n, B.succ(s1), C, x))),
                                del_dead_cont_ty(n, s1, k, C),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hks", pr.nat_le(k, s1),
                        lambda hks: B.app(
                            B.const(d_with_del_dead_s1), n, s1, k, C, hks,
                            B.app(B.const(self.d_mk_del_wire_spec), n, s1, B.fst(C), k, B.zero(), F, pair_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C)), pr.nat_le(k, s1), B.fst(B.snd(B.snd(C))), hks)),
                            B.refl_f(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C))))),
                        ),
                    ),
                ),
            ),
        )
        self.d_with_del_dead_ckt = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "hks", pr.nat_le(k, s1),
                        lambda hks: B.arrow(
                            and_f(unread_after(n, B.fst(C), s1, k), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k))))),
                            B.arrow(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), del_dead_cont_ty(n, s1, k, C)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hks", pr.nat_le(k, s1),
                        lambda hks: B.lam(
                            "hd", and_f(unread_after(n, B.fst(C), s1, k), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k))))),
                            lambda hd: B.lam(
                                "hu2", cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C),
                                lambda hu2: B.app(
                                    B.const(d_with_del_dead_s2), n, s1, k, C, hks,
                                    B.app(B.const(rw.d_del_u2), pair_f(B.prod(B.nat(), B.nat()), B.prod(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))), pair_f(B.nat(), B.nat(), n, s1), pair_f(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), B.fst(C), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), B.zero(), F)))), hu2),
                                    B.app(B.const(d_del_dead_eval_raw), n, s1, k, C, hks, hd),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_with_sub_ckt = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t())],
                lambda n1, s, p, b: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), s),
                    lambda C: B.pi(
                        "hp", pr.nat_lt(p, B.succ(n1)),
                        lambda hp: B.arrow(
                            cc.in_basis(B.succ(n1), s, B.const(cc.basis_u2_d), C),
                            B.pi(
                                "R", B.sort_f(0),
                                lambda R: B.arrow(
                                    B.pi(
                                        "C1", cc.circuit_ty(n1, s),
                                        lambda C1: B.arrow(
                                            B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, b)),
                                            B.arrow(
                                                B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C))))),
                                                B.arrow(cc.in_basis(n1, s, B.const(cc.basis_u2_d), C1), R),
                                            ),
                                        ),
                                    ),
                                    R,
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t())],
                lambda n1, s, p, b: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), s),
                    lambda C: B.lam(
                        "hp", pr.nat_lt(p, B.succ(n1)),
                        lambda hp: B.lam(
                            "hu2", cc.in_basis(B.succ(n1), s, B.const(cc.basis_u2_d), C),
                            lambda hu2: B.lam(
                                "R", B.sort_f(0),
                                lambda R: B.lam(
                                    "cont",
                                    B.pi("C1", cc.circuit_ty(n1, s), lambda C1: B.arrow(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, b)), B.arrow(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C))))), B.arrow(cc.in_basis(n1, s, B.const(cc.basis_u2_d), C1), R)))),
                                    lambda cont: B.app(
                                        cont,
                                        B.app(B.const(gt.d_mk_sub_ckt), n1, s, p, b, C, hp),
                                        B.refl_f(rw.gates_ty, B.app(B.const(rw.d_sub_gates), B.fst(C), p, b)),
                                        B.refl_f(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C))))),
                                        hu2,
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_eval_of_sub_eq = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t())],
                lambda n1, s, p, b: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), s),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, s),
                        lambda C1: B.arrow(
                            pr.nat_lt(p, B.succ(n1)),
                            B.arrow(
                                B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, b)),
                                B.arrow(
                                    B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C))))),
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(n1, s, C1, x), cc.eval_circuit(B.succ(n1), s, C, B.app(B.const(rw.d_insert_bit), x, p, b)))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t())],
                lambda n1, s, p, b: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), s),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, s),
                        lambda C1: B.lam(
                            "hp", pr.nat_lt(p, B.succ(n1)),
                            lambda hp: B.lam(
                                "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, b)),
                                lambda hfst: B.lam(
                                    "how", B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C))))),
                                    lambda how: B.lam(
                                        "x", cc.assign_ty,
                                        lambda x: (
                                            lambda sg, ow_new: pr.trans(
                                                B.bool_t(),
                                                B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, s, B.fst(B.snd(C1))),
                                                B.app(B.const(cc.eval_table_d), n1, sg, x, s, ow_new),
                                                B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), B.app(B.const(rw.d_insert_bit), x, p, b), s, B.fst(B.snd(C))),
                                                pr.trans(
                                                    B.bool_t(),
                                                    B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, s, B.fst(B.snd(C1))),
                                                    B.app(B.const(cc.eval_table_d), n1, sg, x, s, B.fst(B.snd(C1))),
                                                    B.app(B.const(cc.eval_table_d), n1, sg, x, s, ow_new),
                                                    pr.cong(rw.gates_ty, B.bool_t(), B.lam("gs", rw.gates_ty, lambda gs: B.app(B.const(cc.eval_table_d), n1, gs, x, s, B.fst(B.snd(C1)))), B.fst(C1), sg, hfst),
                                                    pr.cong(B.nat(), B.bool_t(), B.lam("w", B.nat(), lambda w: B.app(B.const(cc.eval_table_d), n1, sg, x, s, w)), B.fst(B.snd(C1)), ow_new, how),
                                                ),
                                                B.app(
                                                    B.const(rw.d_sub_eval),
                                                    pair_f(B.prod(B.nat(), cc.assign_ty), B.prod(rw.gates_ty, B.prod(B.nat(), B.bool_t())), pair_f(B.nat(), cc.assign_ty, n1, x), pair_f(rw.gates_ty, B.prod(B.nat(), B.bool_t()), B.fst(C), pair_f(B.nat(), B.bool_t(), p, b))),
                                                    s, B.fst(B.snd(C)),
                                                    pair_f(pr.nat_lt(p, B.succ(n1)), and_f(B.app(B.const(cc.acyclic_d), B.succ(n1), s, B.fst(C)), pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), s)))), hp, pair_f(B.app(B.const(cc.acyclic_d), B.succ(n1), s, B.fst(C)), pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), s))), B.fst(B.snd(B.snd(C))), B.snd(B.snd(B.snd(C))))),
                                                ),
                                            )
                                        )(B.app(B.const(rw.d_sub_gates), B.fst(C), p, b), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C))))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_all_live_from_sub_eq = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t())],
                lambda n1, s, p, b: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), s),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, s),
                        lambda C1: B.arrow(
                            pr.nat_lt(p, B.succ(n1)),
                            B.arrow(
                                B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, b)),
                                B.arrow(
                                    B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C))))),
                                    B.arrow(self.all_live_from(B.zero(), B.succ(n1), s, C), self.all_live_from(B.zero(), n1, s, C1)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t())],
                lambda n1, s, p, b: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), s),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, s),
                        lambda C1: B.lam(
                            "hp", pr.nat_lt(p, B.succ(n1)),
                            lambda hp: B.lam(
                                "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, b)),
                                lambda hfst: B.lam(
                                    "how", B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C))))),
                                    lambda how: B.lam(
                                        "hlive", self.all_live_from(B.zero(), B.succ(n1), s, C),
                                        lambda hlive: B.lam(
                                            "g", B.nat(),
                                            lambda g: B.lam(
                                                "hg", and_f(pr.nat_le(B.zero(), g), and_f(pr.nat_lt(g, s), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, g)), B.fst(B.snd(C1)))))),
                                                lambda hg: (
                                                    lambda hwc_eq, hne_old: pr.transport(
                                                        rw.gates_ty,
                                                        B.lam("gs", rw.gates_ty, lambda gs: pr.nat_le(B.nat_lit(1), fg.wcnt(gs, s, pr.add(B.nat_lit(2), pr.add(n1, g))))),
                                                        B.app(B.const(rw.d_sub_gates), B.fst(C), p, b), B.fst(C1),
                                                        pr.sym(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, b), hfst),
                                                        pr.transport(
                                                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(1), u)),
                                                            fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), pr.add(B.succ(n1), g))),
                                                            fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, b), s, pr.add(B.nat_lit(2), pr.add(n1, g))),
                                                            pr.sym(B.nat(), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, b), s, pr.add(B.nat_lit(2), pr.add(n1, g))), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), pr.add(B.succ(n1), g))), hwc_eq),
                                                            B.app(hlive, g, pair_f(pr.nat_le(B.zero(), g), and_f(pr.nat_lt(g, s), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(B.succ(n1), g)), B.fst(B.snd(C))))), B.fst(hg), pair_f(pr.nat_lt(g, s), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(B.succ(n1), g)), B.fst(B.snd(C)))), B.fst(B.snd(hg)), hne_old))),
                                                        ),
                                                    )
                                                )(
                                                    B.app(B.const(fg.d_wcnt_sub_ge), B.fst(C), s, p, b, pr.add(n1, g), B.app(B.const(pr.nat_le_trans_d), p, n1, pr.add(n1, g), B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp), B.pair(pr.nat_le(n1, pr.add(n1, g)), g, B.refl_f(B.nat(), pr.add(n1, g))))),
                                                    B.lam("heq", B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(B.succ(n1), g)), B.fst(B.snd(C))), lambda heq: B.app(B.snd(B.snd(hg)), pr.sym(B.nat(), B.fst(B.snd(C1)), pr.add(B.nat_lit(2), pr.add(n1, g)), pr.trans(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C)))), pr.add(B.nat_lit(2), pr.add(n1, g)), how, pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.succ(pr.add(B.nat_lit(2), pr.add(n1, g))))), pr.add(B.nat_lit(2), pr.add(n1, g)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, u))), B.fst(B.snd(C)), B.succ(pr.add(B.nat_lit(2), pr.add(n1, g))), pr.sym(B.nat(), B.succ(pr.add(B.nat_lit(2), pr.add(n1, g))), B.fst(B.snd(C)), heq)), B.app(B.const(fg.d_remap_fst_succ_ge), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, pr.add(B.nat_lit(2), pr.add(n1, g)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), p, pr.add(n1, g), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_trans_d), p, n1, pr.add(n1, g), B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp), B.pair(pr.nat_le(n1, pr.add(n1, g)), g, B.refl_f(B.nat(), pr.add(n1, g))))))))))),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # (5) Constant gate `k` (`rw_w < 2`) CANNOT be `out_w` when `2 <= n` and `Is2Mixed n f`!
        self.d_const_gate_ne_out = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda n, s1, k, rw_w, rn, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(
                            and_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))),
                            and_f(and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, B.nat_lit(2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)))),
                        ),
                        not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C)))),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda n, s1, k, rw_w, rn, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh",
                        and_f(and_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))), and_f(and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, B.nat_lit(2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))))),
                        lambda hh: B.lam(
                            "heq_out", B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C))),
                            lambda heq_out: (
                                lambda c_val, hconst: B.app(B.const(hm.d_2mixed_not_const), n, f, c_val, B.fst(B.fst(hh)), B.fst(B.snd(B.fst(hh))), hconst)
                            )(
                                bool_xor(rn, pr.eq_b(rw_w, B.nat_lit(1))),
                                B.lam(
                                    "x", cc.assign_ty,
                                    lambda x: pr.trans(
                                        B.bool_t(), B.app(f, x), cc.eval_circuit(n, B.succ(s1), C, x), bool_xor(rn, pr.eq_b(rw_w, B.nat_lit(1))),
                                        pr.sym(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x), B.app(f, x), B.app(B.snd(B.snd(B.fst(hh))), x)),
                                        pr.trans(
                                            B.bool_t(),
                                            B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), B.fst(B.snd(C))),
                                            B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))),
                                            bool_xor(rn, pr.eq_b(rw_w, B.nat_lit(1))),
                                            pr.trans(
                                                B.bool_t(),
                                                B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), B.fst(B.snd(C))),
                                                B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))),
                                                B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))),
                                                pr.cong(B.nat(), B.bool_t(), B.lam("w", B.nat(), lambda w: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), w)), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k)), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C)), heq_out)),
                                                B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), x)), B.succ(k), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k, s1, pr.nat_le_const(1, 1), B.fst(B.fst(B.snd(hh)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), pr.add(n, k)), u)), B.succ(pr.add(B.nat_lit(2), pr.add(n, k))), pr.add(B.nat_lit(2), pr.add(n, B.succ(k))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(k))), B.succ(pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(self.d_add_succ_r_2), n, k)), B.app(B.const(pr.nat_le_refl_d), B.succ(pr.add(B.nat_lit(2), pr.add(n, k)))))),
                                            ),
                                            pr.trans(
                                                B.bool_t(),
                                                B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))),
                                                B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn),
                                                bool_xor(rn, pr.eq_b(rw_w, B.nat_lit(1))),
                                                B.app(B.snd(B.snd(hh)), x),
                                                B.app(
                                                    B.nat_rec(
                                                        B.lam("rv", B.nat(), lambda rv: B.arrow(pr.nat_lt(rv, B.nat_lit(2)), B.idf(B.bool_t(), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rv, rn), bool_xor(rn, pr.eq_b(rv, B.nat_lit(1)))))),
                                                        lam_const(pr.nat_lt(B.zero(), B.nat_lit(2)), pr.trans(B.bool_t(), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), B.zero(), rn), bool_if(B.bool_t(), F, T, rn), bool_xor(rn, F), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), c, bool_not(c), rn)), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k, B.zero()), F, B.app(B.const(rw.d_eval_table_c0), n, B.fst(C), x, k)), B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), bool_if(B.bool_t(), F, T, u), bool_xor(u, F))), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T), rn))),
                                                        B.lam("r1", B.nat(), lambda r1: lam_const(B.arrow(pr.nat_lt(r1, B.nat_lit(2)), B.idf(B.bool_t(), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), r1, rn), bool_xor(rn, pr.eq_b(r1, B.nat_lit(1))))), B.nat_rec(B.lam("u", B.nat(), lambda u: B.arrow(pr.nat_lt(B.succ(u), B.nat_lit(2)), B.idf(B.bool_t(), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), B.succ(u), rn), bool_xor(rn, pr.eq_b(B.succ(u), B.nat_lit(1)))))), lam_const(pr.nat_lt(B.nat_lit(1), B.nat_lit(2)), pr.trans(B.bool_t(), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), B.nat_lit(1), rn), bool_if(B.bool_t(), T, F, rn), bool_xor(rn, T), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), c, bool_not(c), rn)), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k, B.nat_lit(1)), T, B.app(B.const(rw.d_eval_table_c1), n, B.fst(C), x, k)), B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), bool_if(B.bool_t(), T, F, u), bool_xor(u, T))), B.refl_f(B.bool_t(), T), B.refl_f(B.bool_t(), F), rn))), B.lam("r2", B.nat(), lambda r2: lam_const(B.arrow(pr.nat_lt(B.succ(r2), B.nat_lit(2)), B.idf(B.bool_t(), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), B.succ(r2), rn), bool_xor(rn, pr.eq_b(B.succ(r2), B.nat_lit(1))))), B.lam("hbad", pr.nat_lt(B.succ(B.succ(r2)), B.nat_lit(2)), lambda hbad: exfalso_f(B.idf(B.bool_t(), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), B.succ(B.succ(r2)), rn), bool_xor(rn, pr.eq_b(B.succ(B.succ(r2)), B.nat_lit(1)))), B.app(B.const(pr.nat_not_succ_le_zero_d), r2, B.app(B.const(pr.nat_le_pred_both_d), B.succ(r2), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(r2)), B.nat_lit(1), hbad))))))), r1))),
                                                        rw_w,
                                                    ),
                                                    B.snd(B.fst(B.snd(hh))),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # (6) Arithmetic step helpers for `d_drain_k_pins`:
        #   - `d_mul4_add`: `4 * (a + b) = 4 * a + 4 * b`
        #   - `d_mul4_mono`: `a <= b -> 4 * a <= 4 * b`
        #   - `d_drain_arith_4`: `A + 4*k2 <= 5*s1 + f2 + D -> k1 <= k2 + 1 -> f2 <= f1 + 1 -> A + 4*k1 <= 5*(succ s1) + f1 + D`!
        #   - `d_drain_arith_5`: `A + 4*k2 <= 5*s1 + f2 + D -> k1 <= k2 + 1 -> f2 <= f1 -> A + 4*k1 <= 5*(succ s1) + f1 + D`!
        self.d_mul4_mono = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(pr.nat_le(a, b), pr.nat_le(pr.mul(B.nat_lit(4), a), pr.mul(B.nat_lit(4), b)))),
            B.lams(
                [("a", B.nat()), ("b", B.nat())],
                lambda a, b: B.lam(
                    "h", pr.nat_le(a, b),
                    lambda h: (
                        lambda h2: B.app(B.const(pr.nat_le_mono_add_d), a, b, pr.add(a, pr.add(a, pr.add(a, B.zero()))), pr.add(b, pr.add(b, pr.add(b, B.zero()))), h, B.app(B.const(pr.nat_le_mono_add_d), a, b, pr.add(a, pr.add(a, B.zero())), pr.add(b, pr.add(b, B.zero())), h, h2))
                    )(B.app(B.const(pr.nat_le_mono_add_d), a, b, pr.add(a, B.zero()), pr.add(b, B.zero()), h, B.app(B.const(pr.nat_le_mono_add_d), a, b, B.zero(), B.zero(), h, pr.nat_le_const(0, 0)))),
                ),
            ),
        )
        self.d_mul4_add1 = sb.add_import_def(
            B.pi("a", B.nat(), lambda a: B.idf(B.nat(), pr.mul(B.nat_lit(4), pr.add(a, B.nat_lit(1))), pr.add(pr.mul(B.nat_lit(4), a), B.nat_lit(4)))),
            B.lam(
                "a", B.nat(),
                lambda a: (
                    lambda step1: (
                        lambda e1: (
                            lambda e2: (
                                lambda e3: pr.trans(
                                    B.nat(), pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, B.nat_lit(1)), B.zero())))),
                                    pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, pr.add(a, pr.add(a, B.zero()))), B.nat_lit(3))),
                                    pr.add(pr.add(a, pr.add(a, pr.add(a, pr.add(a, B.zero())))), B.nat_lit(4)),
                                    pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(pr.add(a, B.nat_lit(1)), u)), pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, B.nat_lit(1)), B.zero()))), pr.add(pr.add(a, pr.add(a, pr.add(a, B.zero()))), B.nat_lit(3)), e3),
                                    step1(pr.add(a, pr.add(a, pr.add(a, B.zero()))), B.nat_lit(3)),
                                )
                            )(
                                pr.trans(
                                    B.nat(), pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, B.nat_lit(1)), B.zero()))),
                                    pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, pr.add(a, B.zero())), B.nat_lit(2))),
                                    pr.add(pr.add(a, pr.add(a, pr.add(a, B.zero()))), B.nat_lit(3)),
                                    pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(pr.add(a, B.nat_lit(1)), u)), pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, B.nat_lit(1)), B.zero())), pr.add(pr.add(a, pr.add(a, B.zero())), B.nat_lit(2)), e2),
                                    step1(pr.add(a, pr.add(a, B.zero())), B.nat_lit(2)),
                                )
                            )
                        )(
                            pr.trans(
                                B.nat(), pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, B.nat_lit(1)), B.zero())),
                                pr.add(pr.add(a, B.nat_lit(1)), pr.add(pr.add(a, B.zero()), B.nat_lit(1))),
                                pr.add(pr.add(a, pr.add(a, B.zero())), B.nat_lit(2)),
                                pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(pr.add(a, B.nat_lit(1)), u)), pr.add(pr.add(a, B.nat_lit(1)), B.zero()), pr.add(pr.add(a, B.zero()), B.nat_lit(1)), e1),
                                step1(pr.add(a, B.zero()), B.nat_lit(1)),
                            )
                        )
                    )(B.app(B.const(fg.d_add_rswap), a, B.nat_lit(1), B.zero()))
                )(lambda x, c: pr.trans(B.nat(), pr.add(pr.add(a, B.nat_lit(1)), pr.add(x, c)), pr.add(pr.add(a, x), pr.add(B.nat_lit(1), c)), pr.add(pr.add(a, x), B.succ(c)), B.app(B.const(fg.d_add4_swap), a, B.nat_lit(1), x, c), B.refl_f(B.nat(), pr.add(pr.add(a, x), B.succ(c))))),
            ),
        )
        self.d_mul5_succ = sb.add_import_def(
            B.pi("s", B.nat(), lambda s: B.idf(B.nat(), pr.mul(B.nat_lit(5), B.succ(s)), pr.add(pr.mul(B.nat_lit(5), s), B.nat_lit(5)))),
            B.lam(
                "s", B.nat(),
                lambda s: (
                    lambda st: (
                        lambda e1: (
                            lambda e2: (
                                lambda e3: (
                                    lambda e4: pr.trans(B.nat(), B.succ(pr.add(s, pr.mul(B.nat_lit(4), B.succ(s)))), B.succ(pr.add(s, pr.add(pr.mul(B.nat_lit(4), s), B.nat_lit(4)))), pr.add(pr.mul(B.nat_lit(5), s), B.nat_lit(5)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(pr.add(s, u))), pr.mul(B.nat_lit(4), B.succ(s)), pr.add(pr.mul(B.nat_lit(4), s), B.nat_lit(4)), e4), st(pr.mul(B.nat_lit(4), s), B.nat_lit(4)))
                                )(pr.trans(B.nat(), B.succ(pr.add(s, pr.mul(B.nat_lit(3), B.succ(s)))), B.succ(pr.add(s, pr.add(pr.mul(B.nat_lit(3), s), B.nat_lit(3)))), pr.add(pr.mul(B.nat_lit(4), s), B.nat_lit(4)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(pr.add(s, u))), pr.mul(B.nat_lit(3), B.succ(s)), pr.add(pr.mul(B.nat_lit(3), s), B.nat_lit(3)), e3), st(pr.mul(B.nat_lit(3), s), B.nat_lit(3))))
                            )(pr.trans(B.nat(), B.succ(pr.add(s, pr.mul(B.nat_lit(2), B.succ(s)))), B.succ(pr.add(s, pr.add(pr.mul(B.nat_lit(2), s), B.nat_lit(2)))), pr.add(pr.mul(B.nat_lit(3), s), B.nat_lit(3)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(pr.add(s, u))), pr.mul(B.nat_lit(2), B.succ(s)), pr.add(pr.mul(B.nat_lit(2), s), B.nat_lit(2)), e2), st(pr.mul(B.nat_lit(2), s), B.nat_lit(2))))
                        )(pr.trans(B.nat(), B.succ(pr.add(s, pr.add(B.succ(s), B.zero()))), B.succ(pr.add(s, pr.add(pr.add(s, B.zero()), B.nat_lit(1)))), pr.add(pr.mul(B.nat_lit(2), s), B.nat_lit(2)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(pr.add(s, u))), pr.add(B.succ(s), B.zero()), pr.add(pr.add(s, B.zero()), B.nat_lit(1)), e1), st(pr.add(s, B.zero()), B.nat_lit(1))))
                    )(pr.sym(B.nat(), pr.add(pr.add(s, B.zero()), B.nat_lit(1)), B.succ(pr.add(s, B.zero())), pr.trans(B.nat(), pr.add(pr.add(s, B.zero()), B.nat_lit(1)), B.succ(pr.add(pr.add(s, B.zero()), B.zero())), B.succ(pr.add(s, B.zero())), B.app(B.const(rw.d_add_succ_r), pr.add(s, B.zero()), B.zero()), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(pr.add(s, B.zero()), B.zero()), pr.add(s, B.zero()), B.app(B.const(rw.d_add_zero_r), pr.add(s, B.zero()))))))
                )(lambda x, c: pr.trans(B.nat(), B.succ(pr.add(s, pr.add(x, c))), pr.add(pr.add(s, x), B.succ(c)), pr.add(pr.add(s, x), B.succ(c)), pr.trans(B.nat(), B.succ(pr.add(s, pr.add(x, c))), B.succ(pr.add(pr.add(s, x), c)), pr.add(pr.add(s, x), B.succ(c)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(s, pr.add(x, c)), pr.add(pr.add(s, x), c), pr.sym(B.nat(), pr.add(pr.add(s, x), c), pr.add(s, pr.add(x, c)), B.app(B.const(pr.nat_add_assoc), s, x, c))), pr.sym(B.nat(), pr.add(pr.add(s, x), B.succ(c)), B.succ(pr.add(pr.add(s, x), c)), B.app(B.const(rw.d_add_succ_r), pr.add(s, x), c))), B.refl_f(B.nat(), pr.add(pr.add(s, x), B.succ(c))))),
            ),
        )
        self.d_drain_arith = sb.add_import_def(
            B.pis(
                [("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("f1", B.nat()), ("f2", B.nat()), ("k1", B.nat()), ("k2", B.nat())],
                lambda A, D, s1, f1, f2, k1, k2: B.arrow(
                    and_f(pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), k2)), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), f2), D)), and_f(pr.nat_le(k1, pr.add(k2, B.nat_lit(1))), pr.nat_le(f2, pr.add(f1, B.nat_lit(1))))),
                    pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), k1)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), f1), D)),
                ),
            ),
            B.lams(
                [("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("f1", B.nat()), ("f2", B.nat()), ("k1", B.nat()), ("k2", B.nat())],
                lambda A, D, s1, f1, f2, k1, k2: B.lam(
                    "hh", and_f(pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), k2)), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), f2), D)), and_f(pr.nat_le(k1, pr.add(k2, B.nat_lit(1))), pr.nat_le(f2, pr.add(f1, B.nat_lit(1))))),
                    lambda hh: (
                        lambda h1, h2, h3: B.app(
                            B.const(pr.nat_le_trans_d),
                            pr.add(A, pr.mul(B.nat_lit(4), k1)),
                            pr.add(pr.add(A, pr.mul(B.nat_lit(4), k2)), B.nat_lit(4)),
                            pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), f1), D),
                            h1,
                            B.app(B.const(pr.nat_le_trans_d), pr.add(pr.add(A, pr.mul(B.nat_lit(4), k2)), B.nat_lit(4)), pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), f2), D), B.nat_lit(4)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), f1), D), h2, h3),
                        )
                    )(
                        pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), k1)), u)), pr.add(A, pr.add(pr.mul(B.nat_lit(4), k2), B.nat_lit(4))), pr.add(pr.add(A, pr.mul(B.nat_lit(4), k2)), B.nat_lit(4)), pr.sym(B.nat(), pr.add(pr.add(A, pr.mul(B.nat_lit(4), k2)), B.nat_lit(4)), pr.add(A, pr.add(pr.mul(B.nat_lit(4), k2), B.nat_lit(4))), B.app(B.const(pr.nat_add_assoc), A, pr.mul(B.nat_lit(4), k2), B.nat_lit(4))), B.app(B.const(pr.nat_le_mono_add_d), A, A, pr.mul(B.nat_lit(4), k1), pr.add(pr.mul(B.nat_lit(4), k2), B.nat_lit(4)), B.app(B.const(pr.nat_le_refl_d), A), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.mul(B.nat_lit(4), k1), u)), pr.mul(B.nat_lit(4), pr.add(k2, B.nat_lit(1))), pr.add(pr.mul(B.nat_lit(4), k2), B.nat_lit(4)), B.app(B.const(self.d_mul4_add1), k2), B.app(B.const(self.d_mul4_mono), k1, pr.add(k2, B.nat_lit(1)), B.fst(B.snd(hh)))))),
                        B.app(B.const(pr.nat_le_mono_add_d), pr.add(A, pr.mul(B.nat_lit(4), k2)), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), f2), D), B.nat_lit(4), B.nat_lit(4), B.fst(hh), pr.nat_le_const(4, 4)),
                        # `((5*s1 + f2) + D) + 4 <= ((5*s1 + (f1 + 1)) + 4) + D = ((5*s1 + 5) + f1) + D = (5*(succ s1) + f1) + D`!
                        pr.transport(
                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), f2), D), B.nat_lit(4)), pr.add(pr.add(u, f1), D))),
                            pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), pr.mul(B.nat_lit(5), B.succ(s1)),
                            pr.sym(B.nat(), pr.mul(B.nat_lit(5), B.succ(s1)), pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), B.app(B.const(self.d_mul5_succ), s1)),
                            pr.transport(
                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), f1), D))),
                                pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), f2), B.nat_lit(4)), D),
                                pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), f2), D), B.nat_lit(4)),
                                B.app(B.const(fg.d_add_rswap), pr.add(pr.mul(B.nat_lit(5), s1), f2), B.nat_lit(4), D),
                                B.app(
                                    B.const(pr.nat_le_mono_add_d), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), f2), B.nat_lit(4)), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), f1), D, D,
                                    pr.transport(
                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), f2), B.nat_lit(4)), u)),
                                        pr.add(pr.add(pr.mul(B.nat_lit(5), s1), pr.add(f1, B.nat_lit(1))), B.nat_lit(4)),
                                        pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), f1),
                                        pr.trans(
                                            B.nat(), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), pr.add(f1, B.nat_lit(1))), B.nat_lit(4)),
                                            pr.add(pr.mul(B.nat_lit(5), s1), pr.add(f1, B.nat_lit(5))),
                                            pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), f1),
                                            pr.trans(B.nat(), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), pr.add(f1, B.nat_lit(1))), B.nat_lit(4)), pr.add(pr.mul(B.nat_lit(5), s1), pr.add(pr.add(f1, B.nat_lit(1)), B.nat_lit(4))), pr.add(pr.mul(B.nat_lit(5), s1), pr.add(f1, B.nat_lit(5))), B.app(B.const(pr.nat_add_assoc), pr.mul(B.nat_lit(5), s1), pr.add(f1, B.nat_lit(1)), B.nat_lit(4)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(pr.mul(B.nat_lit(5), s1), u)), pr.add(pr.add(f1, B.nat_lit(1)), B.nat_lit(4)), pr.add(f1, B.nat_lit(5)), B.app(B.const(pr.nat_add_assoc), f1, B.nat_lit(1), B.nat_lit(4)))),
                                            pr.trans(B.nat(), pr.add(pr.mul(B.nat_lit(5), s1), pr.add(f1, B.nat_lit(5))), pr.add(pr.mul(B.nat_lit(5), s1), pr.add(B.nat_lit(5), f1)), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), f1), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(pr.mul(B.nat_lit(5), s1), u)), pr.add(f1, B.nat_lit(5)), pr.add(B.nat_lit(5), f1), B.app(B.const(pr.nat_add_comm), f1, B.nat_lit(5))), pr.sym(B.nat(), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), f1), pr.add(pr.mul(B.nat_lit(5), s1), pr.add(B.nat_lit(5), f1)), B.app(B.const(pr.nat_add_assoc), pr.mul(B.nat_lit(5), s1), B.nat_lit(5), f1))),
                                        ),
                                        B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), s1), f2), pr.add(pr.mul(B.nat_lit(5), s1), pr.add(f1, B.nat_lit(1))), B.nat_lit(4), B.nat_lit(4), B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), s1), pr.mul(B.nat_lit(5), s1), f2, pr.add(f1, B.nat_lit(1)), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), s1)), B.snd(B.snd(hh))), pr.nat_le_const(4, 4)),
                                    ),
                                    B.app(B.const(pr.nat_le_refl_d), D),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # (7) THE UNIVERSAL TOPOLOGICAL `K`-PIN DRAINER (`d_drain_k_pins`!)
        # Parameterized over arbitrary pure-BVAR `A, D : Nat` (ZERO `mul 17` inside drainer -> tiny arena budget!):
        # Given `ih_n : ∀ s' f' C', IsH2Mixed d n f' -> InBasis U2 C' -> Computes n s' C' f' -> A <= 5*s' + F_ge2(n, s', C') + D`,
        # proves `A + 4 * kpins_from lo s (fst C) <= 5*s + F_ge2(n, s, fst C) + D` for ALL `s, lo, f, C` with `AllLiveFrom lo n s C`!
        self.p_u2_gen = lambda d, n, A, D: B.pi(
            "s", B.nat(),
            lambda s: B.pi(
                "f", cc.boolfn_ty,
                lambda f: B.pi(
                    "C", cc.circuit_ty(n, s),
                    lambda C: B.arrow(
                        hm.is_h2mixed(d, n, f),
                        B.arrow(
                            cc.in_basis(n, s, B.const(cc.basis_u2_d), C),
                            B.arrow(cc.computes(n, s, C, f), pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(n, s, B.fst(C))), D))),
                        ),
                    ),
                ),
            ),
        )
        self.p_u2_at = lambda d, n: self.p_u2_gen(d, n, pr.mul(B.nat_lit(17), n), pr.mul(B.nat_lit(17), d))
        drain_at = lambda d, n, A, D, s: B.pis(
            [("lo", B.nat()), ("f", cc.boolfn_ty)],
            lambda lo, f: B.pi(
                "C", cc.circuit_ty(n, s),
                lambda C: B.arrow(
                    and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), and_f(cc.computes(n, s, C, f), self.all_live_from(lo, n, s, C)))),
                    pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), self.kpins_from(lo, s, B.fst(C)))), pr.add(pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(n, s, B.fst(C))), D)),
                ),
            ),
        )
        # Reusable degenerate-gate eval helper (used in `d_drain_step_k` AND Pre-pass 2 of `U2Elim3p2n`!)
        self.d_deg_eval_at_k = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        or_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C), k))), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(B.app(B.fst(C), k))), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k))), B.snd(B.snd(B.app(B.fst(C), k)))))),
                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), B.fst(B.app(B.const(gt.d_deg_pair), B.app(B.fst(C), k))), B.snd(B.app(B.const(gt.d_deg_pair), B.app(B.fst(C), k)))))),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat())],
                lambda n, s1, k: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hdeg", or_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C), k))), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(B.app(B.fst(C), k))), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k))), B.snd(B.snd(B.app(B.fst(C), k)))))),
                        lambda hdeg: B.lam(
                            "x", cc.assign_ty,
                            lambda x: (
                                lambda gk, dp: pr.trans(
                                    B.bool_t(),
                                    B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))),
                                    B.app(B.const(cc.eval_b2), B.fst(gk), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k, B.fst(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k, B.snd(B.snd(gk)))),
                                    B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), B.fst(dp), B.snd(dp)),
                                    B.app(B.const(rw.d_eval_table_at_g), n, B.fst(C), x, k),
                                    B.app(B.const(gt.d_deg_gate_simp), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), gk, pair_f(and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k, B.zero()), F), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k, B.nat_lit(1)), T)), or_f(pr.nat_lt(B.fst(B.snd(gk)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(gk)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(gk)), B.snd(B.snd(gk))))), pair_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k, B.zero()), F), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k, B.nat_lit(1)), T), B.app(B.const(rw.d_eval_table_c0), n, B.fst(C), x, k), B.app(B.const(rw.d_eval_table_c1), n, B.fst(C), x, k)), hdeg)),
                                )
                            )(B.app(B.fst(C), k), B.app(B.const(gt.d_deg_pair), B.app(B.fst(C), k))),
                        ),
                    ),
                ),
            ),
        )
        # Step helper for `d_drain_k_pins` — PURE BVARs `rw_w, rn` (ZERO `gt.d_deg_pair` -> tiny arena budget!)
        d_kpins_step_both_lt2 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, lo, s1, k, rw_w, rn, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "g2", rw.gates_ty,
                        lambda g2: B.arrow(
                            fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, g2),
                            B.arrow(
                                pr.nat_lt(rw_w, B.nat_lit(2)),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    B.arrow(
                                        and_f(
                                            and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f))),
                                            and_f(
                                                and_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, s1), self.all_live_from(lo, n, B.succ(s1), C))),
                                                B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))),
                                            ),
                                        ),
                                        pr.nat_le(self.kpins_from(lo, B.succ(s1), B.fst(C)), pr.add(self.kpins_from(k, s1, g2), B.nat_lit(1))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, lo, s1, k, rw_w, rn, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "g2", rw.gates_ty,
                        lambda g2: B.lam(
                            "dws", fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, g2),
                            lambda dws: B.lam(
                                "hrw_lt2", pr.nat_lt(rw_w, B.nat_lit(2)),
                                lambda hrw_lt2: B.lam(
                                    "heq_k", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    lambda heq_k: B.lam(
                                        "hh",
                                        and_f(and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f))), and_f(and_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, s1), self.all_live_from(lo, n, B.succ(s1), C))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))))),
                                        lambda hh: (
                                            lambda gk, dws_ty, goal_ty, hne_out: (
                                                lambda hwc_pos: pr.or_elim(
                                                    B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.succ(k), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), pr.add(B.nat_lit(2), pr.add(n, k))))),
                                                    B.pi("r", B.nat(), lambda r: B.arrow(and_f(pr.nat_le(B.succ(k), r), pr.nat_lt(r, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), r))), pr.add(B.nat_lit(2), pr.add(n, k)))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), r))), pr.add(B.nat_lit(2), pr.add(n, k))))))),
                                                    goal_ty,
                                                    B.lam(
                                                        "hex", B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.succ(k), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), pr.add(B.nat_lit(2), pr.add(n, k))))),
                                                        lambda hex: B.app(
                                                            B.const(fg.d_le_cancel_add1_r), self.kpins_from(lo, B.succ(s1), B.fst(C)), pr.add(self.kpins_from(k, s1, g2), B.nat_lit(1)),
                                                            B.app(
                                                                B.const(pr.nat_le_trans_d), pr.add(self.kpins_from(lo, B.succ(s1), B.fst(C)), B.nat_lit(1)), pr.add(self.kpins_from(k, s1, g2), self.pin_cnt(gk)), pr.add(pr.add(self.kpins_from(k, s1, g2), B.nat_lit(1)), B.nat_lit(1)),
                                                                B.app(B.const(self.d_kpins_del_gain1), n, lo, s1, B.fst(C), g2, k, rw_w, rn, B.fst(hex), pair_f(and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, B.fst(hex))), and_f(pr.nat_lt(B.fst(hex), B.succ(s1)), pr.nat_lt(rw_w, B.nat_lit(2)))), and_f(fg.reads_w(B.app(B.fst(C), B.fst(hex)), pr.add(B.nat_lit(2), pr.add(n, k))), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))), dws_ty)), pair_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, B.fst(hex))), and_f(pr.nat_lt(B.fst(hex), B.succ(s1)), pr.nat_lt(rw_w, B.nat_lit(2))), pair_f(pr.nat_le(lo, k), pr.nat_lt(k, B.fst(hex)), B.fst(B.fst(B.snd(hh))), B.fst(B.fst(B.snd(hex)))), pair_f(pr.nat_lt(B.fst(hex), B.succ(s1)), pr.nat_lt(rw_w, B.nat_lit(2)), B.snd(B.fst(B.snd(hex))), hrw_lt2)), pair_f(fg.reads_w(B.app(B.fst(C), B.fst(hex)), pr.add(B.nat_lit(2), pr.add(n, k))), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))), dws_ty), B.snd(B.snd(hex)), pair_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))), dws_ty, B.snd(B.snd(hh)), dws)))),
                                                                pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(self.kpins_from(k, s1, g2), self.pin_cnt(gk)), u)), pr.add(self.kpins_from(k, s1, g2), B.nat_lit(2)), pr.add(pr.add(self.kpins_from(k, s1, g2), B.nat_lit(1)), B.nat_lit(1)), pr.sym(B.nat(), pr.add(pr.add(self.kpins_from(k, s1, g2), B.nat_lit(1)), B.nat_lit(1)), pr.add(self.kpins_from(k, s1, g2), B.nat_lit(2)), B.app(B.const(pr.nat_add_assoc), self.kpins_from(k, s1, g2), B.nat_lit(1), B.nat_lit(1))), B.app(B.const(pr.nat_le_mono_add_d), self.kpins_from(k, s1, g2), self.kpins_from(k, s1, g2), self.pin_cnt(gk), B.nat_lit(2), B.app(B.const(pr.nat_le_refl_d), self.kpins_from(k, s1, g2)), B.app(B.const(self.d_pin_cnt_le2), gk))),
                                                            ),
                                                        ),
                                                    ),
                                                    B.lam(
                                                        "hnone", B.pi("r", B.nat(), lambda r: B.arrow(and_f(pr.nat_le(B.succ(k), r), pr.nat_lt(r, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), r))), pr.add(B.nat_lit(2), pr.add(n, k)))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), r))), pr.add(B.nat_lit(2), pr.add(n, k))))))),
                                                        lambda hnone: exfalso_f(goal_ty, B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(1), u)), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero(), B.app(B.const(self.d_wcnt_zero_of_all_nr), B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k)), B.lam("j", B.nat(), lambda j: B.lam("hj", pr.nat_lt(j, B.succ(s1)), lambda hj: pr.bool_cases_eq(ge.lt_b(j, B.succ(k)), B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), j), pr.add(B.nat_lit(2), pr.add(n, k))), F), lambda hlf: B.app(B.const(self.d_reads_b_false_of_nr), B.app(B.fst(C), j), pr.add(B.nat_lit(2), pr.add(n, k)), B.app(hnone, j, pair_f(pr.nat_le(B.succ(k), j), pr.nat_lt(j, B.succ(s1)), B.app(B.const(ge.d_lt_b_false_le), j, B.succ(k), hlf), hj))), lambda hlt: B.app(B.const(self.d_reads_b_false_of_lt), B.app(B.fst(C), j), pr.add(B.nat_lit(2), pr.add(n, k)), pair_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(n, k))), pr.nat_lt(B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(pr.nat_le_trans_d), B.succ(B.fst(B.snd(B.app(B.fst(C), j)))), pr.add(B.nat_lit(2), pr.add(n, j)), pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.app(B.fst(B.snd(B.snd(C))), j, hj)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, j), pr.add(n, k), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, j, k, B.app(B.const(pr.nat_le_refl_d), n), B.app(B.const(pr.nat_le_pred_both_d), j, k, B.app(B.const(ge.d_lt_b_sound), j, B.succ(k), hlt))))), B.app(B.const(pr.nat_le_trans_d), B.succ(B.snd(B.snd(B.app(B.fst(C), j)))), pr.add(B.nat_lit(2), pr.add(n, j)), pr.add(B.nat_lit(2), pr.add(n, k)), B.snd(B.app(B.fst(B.snd(B.snd(C))), j, hj)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, j), pr.add(n, k), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, j, k, B.app(B.const(pr.nat_le_refl_d), n), B.app(B.const(pr.nat_le_pred_both_d), j, k, B.app(B.const(ge.d_lt_b_sound), j, B.succ(k), hlt))))))))))), hwc_pos))),
                                                    ),
                                                    B.app(B.const(gt.d_find_reader), B.fst(C), B.succ(k), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))),
                                                )
                                            )(B.app(B.snd(B.snd(B.fst(B.snd(hh)))), k, pair_f(pr.nat_le(lo, k), and_f(pr.nat_lt(k, B.succ(s1)), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C))))), B.fst(B.fst(B.snd(hh))), pair_f(pr.nat_lt(k, B.succ(s1)), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C)))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k, s1, pr.nat_le_const(1, 1), B.fst(B.snd(B.fst(B.snd(hh))))), hne_out))))
                                        )(
                                            B.app(B.fst(C), k),
                                            fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, g2),
                                            pr.nat_le(self.kpins_from(lo, B.succ(s1), B.fst(C)), pr.add(self.kpins_from(k, s1, g2), B.nat_lit(1))),
                                            B.app(B.const(self.d_const_gate_ne_out), n, s1, k, rw_w, rn, f, C, pair_f(and_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))), and_f(and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, B.nat_lit(2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)))), pair_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)), B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), d, n, B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh)))), pair_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f), B.app(B.const(self.d_h2mixed_to_2mixed), d, n, f, B.fst(B.fst(hh)), B.fst(B.snd(B.fst(hh)))), B.snd(B.snd(B.fst(hh))))), pair_f(and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, B.nat_lit(2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))), pair_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, B.nat_lit(2)), B.fst(B.snd(B.fst(B.snd(hh)))), hrw_lt2), heq_k))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_kpins_step_bound = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, lo, s1, k, rw_w, rn, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "g2", rw.gates_ty,
                        lambda g2: B.arrow(
                            fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, g2),
                            B.arrow(
                                or_f(pr.nat_lt(rw_w, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), k), rw_w)),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    B.arrow(
                                        and_f(
                                            and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f))),
                                            and_f(
                                                and_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, s1), self.all_live_from(lo, n, B.succ(s1), C))),
                                                B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))),
                                            ),
                                        ),
                                        pr.nat_le(self.kpins_from(lo, B.succ(s1), B.fst(C)), pr.add(self.kpins_from(k, s1, g2), B.nat_lit(1))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, lo, s1, k, rw_w, rn, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "g2", rw.gates_ty,
                        lambda g2: B.lam(
                            "dws", fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, g2),
                            lambda dws: B.lam(
                                "h01", or_f(pr.nat_lt(rw_w, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), k), rw_w)),
                                lambda h01: B.lam(
                                    "heq_k", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    lambda heq_k: B.lam(
                                        "hh",
                                        and_f(and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f))), and_f(and_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, s1), self.all_live_from(lo, n, B.succ(s1), C))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))))),
                                        lambda hh: (
                                            lambda gk, dws_ty, goal_ty: pr.bool_cases_eq(
                                                ge.lt_b(B.fst(B.snd(gk)), B.nat_lit(2)), goal_ty,
                                                lambda huf: B.app(
                                                    B.const(pr.nat_le_trans_d), self.kpins_from(lo, B.succ(s1), B.fst(C)), pr.add(self.kpins_from(k, s1, g2), self.pin_cnt(gk)), pr.add(self.kpins_from(k, s1, g2), B.nat_lit(1)),
                                                    B.app(B.const(self.d_kpins_del_le), n, lo, s1, B.fst(C), g2, k, rw_w, rn, pair_f(and_f(pr.nat_le(lo, k), pr.nat_le(k, s1)), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))), dws_ty), pair_f(pr.nat_le(lo, k), pr.nat_le(k, s1), B.fst(B.fst(B.snd(hh))), B.fst(B.snd(B.fst(B.snd(hh))))), pair_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))), dws_ty, B.snd(B.snd(hh)), dws))),
                                                    B.app(B.const(pr.nat_le_mono_add_d), self.kpins_from(k, s1, g2), self.kpins_from(k, s1, g2), self.pin_cnt(gk), B.nat_lit(1), B.app(B.const(pr.nat_le_refl_d), self.kpins_from(k, s1, g2)), pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), c), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(gk)), B.nat_lit(2)))), B.nat_lit(1))), F, ge.lt_b(B.fst(B.snd(gk)), B.nat_lit(2)), pr.sym(B.bool_t(), ge.lt_b(B.fst(B.snd(gk)), B.nat_lit(2)), F, huf), B.app(B.const(fg.d_bool_ind_le1), ge.lt_b(B.snd(B.snd(gk)), B.nat_lit(2))))),
                                                ),
                                                lambda hut: pr.bool_cases_eq(
                                                    ge.lt_b(B.snd(B.snd(gk)), B.nat_lit(2)), goal_ty,
                                                    lambda hvf: B.app(
                                                        B.const(pr.nat_le_trans_d), self.kpins_from(lo, B.succ(s1), B.fst(C)), pr.add(self.kpins_from(k, s1, g2), self.pin_cnt(gk)), pr.add(self.kpins_from(k, s1, g2), B.nat_lit(1)),
                                                        B.app(B.const(self.d_kpins_del_le), n, lo, s1, B.fst(C), g2, k, rw_w, rn, pair_f(and_f(pr.nat_le(lo, k), pr.nat_le(k, s1)), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))), dws_ty), pair_f(pr.nat_le(lo, k), pr.nat_le(k, s1), B.fst(B.fst(B.snd(hh))), B.fst(B.snd(B.fst(B.snd(hh))))), pair_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))), dws_ty, B.snd(B.snd(hh)), dws))),
                                                        B.app(B.const(pr.nat_le_mono_add_d), self.kpins_from(k, s1, g2), self.kpins_from(k, s1, g2), self.pin_cnt(gk), B.nat_lit(1), B.app(B.const(pr.nat_le_refl_d), self.kpins_from(k, s1, g2)), pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(gk)), B.nat_lit(2))), bool_if(B.nat(), B.zero(), B.nat_lit(1), c)), B.nat_lit(1))), F, ge.lt_b(B.snd(B.snd(gk)), B.nat_lit(2)), pr.sym(B.bool_t(), ge.lt_b(B.snd(B.snd(gk)), B.nat_lit(2)), F, hvf), pr.transport(B.nat(), B.lam("x", B.nat(), lambda x: pr.nat_le(x, B.nat_lit(1))), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(gk)), B.nat_lit(2))), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(gk)), B.nat_lit(2))), B.zero()), pr.sym(B.nat(), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(gk)), B.nat_lit(2))), B.zero()), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(gk)), B.nat_lit(2))), B.app(B.const(rw.d_add_zero_r), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(gk)), B.nat_lit(2))))), B.app(B.const(fg.d_bool_ind_le1), ge.lt_b(B.fst(B.snd(gk)), B.nat_lit(2)))))),
                                                    ),
                                                    lambda hvt: B.app(
                                                        B.const(d_kpins_step_both_lt2), d, n, lo, s1, k, rw_w, rn, f, C, g2, dws,
                                                        pr.or_elim(pr.nat_lt(rw_w, B.nat_lit(2)), fg.reads_w(gk, rw_w), pr.nat_lt(rw_w, B.nat_lit(2)), B.lam("h", pr.nat_lt(rw_w, B.nat_lit(2)), lambda h: h), B.lam("hr", fg.reads_w(gk, rw_w), lambda hr: pr.or_elim(B.idf(B.nat(), B.fst(B.snd(gk)), rw_w), B.idf(B.nat(), B.snd(B.snd(gk)), rw_w), pr.nat_lt(rw_w, B.nat_lit(2)), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(gk)), rw_w), lambda hu: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.fst(B.snd(gk)), rw_w, hu, B.app(B.const(ge.d_lt_b_sound), B.fst(B.snd(gk)), B.nat_lit(2), hut))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(gk)), rw_w), lambda hv: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.snd(B.snd(gk)), rw_w, hv, B.app(B.const(ge.d_lt_b_sound), B.snd(B.snd(gk)), B.nat_lit(2), hvt))), hr)), h01),
                                                        heq_k, hh,
                                                    ),
                                                ),
                                            )
                                        )(B.app(B.fst(C), k), fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, g2), pr.nat_le(self.kpins_from(lo, B.succ(s1), B.fst(C)), pr.add(self.kpins_from(k, s1, g2), B.nat_lit(1)))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Tiny helper: `d_deg_pair_lt_lim`: `2 <= lim /\ u < lim /\ v < lim -> fst(d_deg_pair g) < lim`!
        self.d_deg_pair_lt_lim = sb.add_import_def(
            B.pis([("g", cc.gate_ty), ("lim", B.nat())], lambda g, lim: B.arrow(and_f(pr.nat_le(B.nat_lit(2), lim), and_f(pr.nat_lt(B.fst(B.snd(g)), lim), pr.nat_lt(B.snd(B.snd(g)), lim))), pr.nat_lt(B.fst(B.app(B.const(gt.d_deg_pair), g)), lim))),
            B.lams(
                [("g", cc.gate_ty), ("lim", B.nat())],
                lambda g, lim: B.lam(
                    "hh", and_f(pr.nat_le(B.nat_lit(2), lim), and_f(pr.nat_lt(B.fst(B.snd(g)), lim), pr.nat_lt(B.snd(B.snd(g)), lim))),
                    lambda hh: (
                        lambda rw_w: pr.or_elim(
                            pr.nat_lt(rw_w, B.nat_lit(2)), fg.reads_w(g, rw_w), pr.nat_lt(rw_w, lim),
                            B.lam("h", pr.nat_lt(rw_w, B.nat_lit(2)), lambda h: B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), B.nat_lit(2), lim, h, B.fst(hh))),
                            B.lam("hr", fg.reads_w(g, rw_w), lambda hr: pr.or_elim(B.idf(B.nat(), B.fst(B.snd(g)), rw_w), B.idf(B.nat(), B.snd(B.snd(g)), rw_w), pr.nat_lt(rw_w, lim), B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g)), rw_w), lambda hu: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, lim)), B.fst(B.snd(g)), rw_w, hu, B.fst(B.snd(hh)))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g)), rw_w), lambda hv: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, lim)), B.snd(B.snd(g)), rw_w, hv, B.snd(B.snd(hh)))), hr)),
                            B.app(B.const(self.d_deg_pair_in_01uv), g),
                        )
                    )(B.fst(B.app(B.const(gt.d_deg_pair), g))),
                ),
            ),
        )
        # Reusable helper: turn `Computes n (succ s1) C f` + `heq_k` + `hev2` into `Computes n s1 C2 (xor_fn out_neg f)`.
        self.d_comp_of_hev2 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("out_neg", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda n, s1, k, rw_w, rn, out_neg, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "C2", cc.circuit_ty(n, s1),
                        lambda C2: B.arrow(
                            cc.computes(n, B.succ(s1), C, f),
                            B.arrow(
                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), bool_xor(out_neg, cc.eval_circuit(n, B.succ(s1), C, x))))),
                                    cc.computes(n, s1, C2, self.xor_fn(out_neg, f)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("out_neg", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda n, s1, k, rw_w, rn, out_neg, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "C2", cc.circuit_ty(n, s1),
                        lambda C2: B.lam(
                            "hcomp", cc.computes(n, B.succ(s1), C, f),
                            lambda hcomp: B.lam(
                                "heq_k", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                lambda heq_k: B.lam(
                                    "hev2", B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), bool_xor(out_neg, cc.eval_circuit(n, B.succ(s1), C, x))))),
                                    lambda hev2: B.lam(
                                        "x", cc.assign_ty,
                                        lambda x: pr.trans(
                                            B.bool_t(),
                                            cc.eval_circuit(n, s1, C2, x),
                                            bool_xor(out_neg, cc.eval_circuit(n, B.succ(s1), C, x)),
                                            bool_xor(out_neg, B.app(f, x)),
                                            B.app(hev2, x, B.app(heq_k, x)),
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(out_neg, u)), cc.eval_circuit(n, B.succ(s1), C, x), B.app(f, x), B.app(hcomp, x)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Step continuation body for `d_drain_k_pins`: flat top-level BVARs (NO `d_with_del_ckt`, NO inline `d_remap_w`!).
        d_drain_step_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("A", B.nat()), ("D", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("out_neg", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, A, D, lo, s1, k, rw_w, rn, out_neg, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        drain_at(d, n, A, D, s1),
                        B.arrow(
                            and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                            B.arrow(
                                or_f(pr.nat_lt(rw_w, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), k), rw_w)),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    B.arrow(
                                        and_f(
                                            and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), self.all_live_from(lo, n, B.succ(s1), C))))),
                                            and_f(pr.nat_le(lo, k), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero())))),
                                        ),
                                        B.pi(
                                            "C2", cc.circuit_ty(n, s1),
                                            lambda C2: B.arrow(
                                                fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)),
                                                B.arrow(
                                                    B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                                    B.arrow(
                                                        cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2),
                                                        B.arrow(
                                                            B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), bool_xor(out_neg, cc.eval_circuit(n, B.succ(s1), C, x))))),
                                                            pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), self.kpins_from(lo, B.succ(s1), B.fst(C)))), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D)),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("A", B.nat()), ("D", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("out_neg", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, A, D, lo, s1, k, rw_w, rn, out_neg, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", drain_at(d, n, A, D, s1),
                        lambda ihs: B.lam(
                            "hh_del", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                            lambda hh_del: B.lam(
                                "h01", or_f(pr.nat_lt(rw_w, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), k), rw_w)),
                                lambda h01: B.lam(
                                    "heq_k", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    lambda heq_k: B.lam(
                                        "hh",
                                        and_f(and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), self.all_live_from(lo, n, B.succ(s1), C))))), and_f(pr.nat_le(lo, k), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))))),
                                        lambda hh: B.lam(
                                            "C2", cc.circuit_ty(n, s1),
                                            lambda C2: B.lam(
                                                "dws", fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)),
                                                lambda dws: B.lam(
                                                    "how2", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                                    lambda how2: B.lam(
                                                        "hu2_2", cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2),
                                                        lambda hu2_2: B.lam(
                                                            "hev2", B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), bool_xor(out_neg, cc.eval_circuit(n, B.succ(s1), C, x))))),
                                                            lambda hev2: (
                                                                lambda hdn, hc, hlo_k, hall0, hks1, f2: B.app(
                                                                    B.const(self.d_drain_arith),
                                                                    A, D, s1, fg.fge2(n, B.succ(s1), B.fst(C)), fg.fge2(n, s1, B.fst(C2)), self.kpins_from(lo, B.succ(s1), B.fst(C)), self.kpins_from(k, s1, B.fst(C2)),
                                                                    pair_f(
                                                                        pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), self.kpins_from(k, s1, B.fst(C2)))), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), fg.fge2(n, s1, B.fst(C2))), D)),
                                                                        and_f(pr.nat_le(self.kpins_from(lo, B.succ(s1), B.fst(C)), pr.add(self.kpins_from(k, s1, B.fst(C2)), B.nat_lit(1))), pr.nat_le(fg.fge2(n, s1, B.fst(C2)), pr.add(fg.fge2(n, B.succ(s1), B.fst(C)), B.nat_lit(1)))),
                                                                        B.app(
                                                                            ihs, k, f2, C2,
                                                                            pair_f(
                                                                                hm.is_h2mixed(d, n, f2),
                                                                                and_f(cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2), and_f(cc.computes(n, s1, C2, f2), self.all_live_from(k, n, s1, C2))),
                                                                                B.app(B.const(self.d_h2mixed_xor), d, n, out_neg, f, B.fst(hc)),
                                                                                pair_f(
                                                                                    cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2),
                                                                                    and_f(cc.computes(n, s1, C2, f2), self.all_live_from(k, n, s1, C2)),
                                                                                    hu2_2,
                                                                                    pair_f(
                                                                                        cc.computes(n, s1, C2, f2),
                                                                                        self.all_live_from(k, n, s1, C2),
                                                                                        B.app(B.const(self.d_comp_of_hev2), n, s1, k, rw_w, rn, out_neg, f, C, C2, B.fst(B.snd(B.snd(hc))), heq_k, hev2),
                                                                                        B.app(B.const(self.d_all_live_from_del_go), lo, k, n, s1, k, rw_w, rn, C, C2, hh_del, pair_f(pr.nat_le(k, k), and_f(pr.nat_le(lo, B.succ(k)), self.all_live_from(lo, n, B.succ(s1), C)), B.app(B.const(pr.nat_le_refl_d), k), pair_f(pr.nat_le(lo, B.succ(k)), self.all_live_from(lo, n, B.succ(s1), C), B.app(B.const(pr.nat_le_succ_r_d), lo, k, hlo_k), B.snd(B.snd(B.snd(hc))))), dws, how2),
                                                                                    ),
                                                                                ),
                                                                            ),
                                                                        ),
                                                                        pair_f(
                                                                            pr.nat_le(self.kpins_from(lo, B.succ(s1), B.fst(C)), pr.add(self.kpins_from(k, s1, B.fst(C2)), B.nat_lit(1))),
                                                                            pr.nat_le(fg.fge2(n, s1, B.fst(C2)), pr.add(fg.fge2(n, B.succ(s1), B.fst(C)), B.nat_lit(1))),
                                                                            B.app(B.const(d_kpins_step_bound), d, n, lo, s1, k, rw_w, rn, f, C, B.fst(C2), dws, h01, heq_k, pair_f(and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f))), and_f(and_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, s1), self.all_live_from(lo, n, B.succ(s1), C))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero())))), pair_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f)), hdn, pair_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f), B.fst(hc), B.fst(B.snd(B.snd(hc))))), pair_f(and_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, s1), self.all_live_from(lo, n, B.succ(s1), C))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))), pair_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, s1), self.all_live_from(lo, n, B.succ(s1), C)), hlo_k, pair_f(pr.nat_le(k, s1), self.all_live_from(lo, n, B.succ(s1), C), hks1, B.snd(B.snd(B.snd(hc))))), hall0))),
                                                                            B.app(B.const(fg.d_fge2_del_any), n, s1, B.fst(C), B.fst(C2), k, rw_w, rn, pair_f(pr.nat_le(k, s1), fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)), hks1, dws)),
                                                                        ),
                                                                    ),
                                                                )
                                                            )(B.fst(B.fst(hh)), B.snd(B.fst(hh)), B.fst(B.snd(hh)), B.snd(B.snd(hh)), B.fst(hh_del), self.xor_fn(out_neg, f)),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Step wrapper for `d_drain_k_pins`: calls `d_with_del_ckt` with flat `d_drain_step_body`!
        d_drain_step_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("A", B.nat()), ("D", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, A, D, lo, s1, k, rw_w, rn, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        drain_at(d, n, A, D, s1),
                        B.arrow(
                            and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                            B.arrow(
                                or_f(pr.nat_lt(rw_w, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), k), rw_w)),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    B.arrow(
                                        and_f(
                                            and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), self.all_live_from(lo, n, B.succ(s1), C))))),
                                            and_f(pr.nat_le(lo, k), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero())))),
                                        ),
                                        pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), self.kpins_from(lo, B.succ(s1), B.fst(C)))), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("A", B.nat()), ("D", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, A, D, lo, s1, k, rw_w, rn, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", drain_at(d, n, A, D, s1),
                        lambda ihs: B.lam(
                            "hh_del", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                            lambda hh_del: B.lam(
                                "h01", or_f(pr.nat_lt(rw_w, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), k), rw_w)),
                                lambda h01: B.lam(
                                    "heq_k", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    lambda heq_k: B.lam(
                                        "hh",
                                        and_f(and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), self.all_live_from(lo, n, B.succ(s1), C))))), and_f(pr.nat_le(lo, k), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))))),
                                        lambda hh: B.app(
                                            B.const(self.d_with_del_ckt), n, s1, k, rw_w, rn, C, hh_del, B.fst(B.snd(B.snd(B.fst(hh)))),
                                            pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), self.kpins_from(lo, B.succ(s1), B.fst(C)))), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D)),
                                            B.app(B.const(d_drain_step_body), d, n, A, D, lo, s1, k, rw_w, rn, B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), f, C, ihs, hh_del, h01, heq_k, hh),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_drain_step_k = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("A", B.nat()), ("D", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, A, D, lo, s1, k, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        drain_at(d, n, A, D, s1),
                        B.arrow(
                            and_f(
                                and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), self.all_live_from(lo, n, B.succ(s1), C))))),
                                and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, B.succ(s1))), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C), k))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(B.fst(C), k))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))))),
                            ),
                            pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), self.kpins_from(lo, B.succ(s1), B.fst(C)))), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("A", B.nat()), ("D", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, A, D, lo, s1, k, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", drain_at(d, n, A, D, s1),
                        lambda ihs: B.lam(
                            "hh",
                            and_f(and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), self.all_live_from(lo, n, B.succ(s1), C))))), and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, B.succ(s1))), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C), k))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(B.fst(C), k))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero())))))),
                            lambda hh: (
                                lambda gk, hk_lt, hks1, hlt2_uv: (
                                    lambda rw_w, rn, hdeg_k: B.app(
                                        B.const(d_drain_step_go), d, n, A, D, lo, s1, k, rw_w, rn, f, C, ihs,
                                        pair_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))), hks1, B.app(B.const(self.d_deg_pair_lt_lim), gk, pr.add(B.nat_lit(2), pr.add(n, k)), pair_f(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n, k))), and_f(pr.nat_lt(B.fst(B.snd(gk)), pr.add(B.nat_lit(2), pr.add(n, k))), pr.nat_lt(B.snd(B.snd(gk)), pr.add(B.nat_lit(2), pr.add(n, k)))), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n, k))), pr.add(n, k), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k)))), B.app(B.fst(B.snd(B.snd(C))), k, hk_lt)))),
                                        B.app(B.const(self.d_deg_pair_in_01uv), gk),
                                        B.app(B.const(self.d_deg_eval_at_k), n, s1, k, C, hdeg_k),
                                        pair_f(and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), self.all_live_from(lo, n, B.succ(s1), C))))), and_f(pr.nat_le(lo, k), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero())))), B.fst(hh), pair_f(pr.nat_le(lo, k), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))), B.fst(B.fst(B.snd(hh))), B.snd(B.snd(B.snd(hh))))),
                                    )
                                )(
                                    B.fst(B.app(B.const(gt.d_deg_pair), gk)), B.snd(B.app(B.const(gt.d_deg_pair), gk)),
                                    pr.or_elim(pr.nat_lt(B.fst(B.snd(gk)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(gk)), B.nat_lit(2)), or_f(pr.nat_lt(B.fst(B.snd(gk)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(gk)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(gk)), B.snd(B.snd(gk))))), B.lam("hu", pr.nat_lt(B.fst(B.snd(gk)), B.nat_lit(2)), lambda hu: inl_f(pr.nat_lt(B.fst(B.snd(gk)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(gk)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(gk)), B.snd(B.snd(gk)))), hu)), B.lam("hv", pr.nat_lt(B.snd(B.snd(gk)), B.nat_lit(2)), lambda hv: inr_f(pr.nat_lt(B.fst(B.snd(gk)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(gk)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(gk)), B.snd(B.snd(gk)))), inl_f(pr.nat_lt(B.snd(B.snd(gk)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(gk)), B.snd(B.snd(gk))), hv))), hlt2_uv),
                                )
                            )(B.app(B.fst(C), k), B.snd(B.fst(B.snd(hh))), B.app(B.const(pr.nat_le_pred_both_d), k, s1, B.snd(B.fst(B.snd(hh)))), B.fst(B.snd(B.snd(hh)))),
                        ),
                    ),
                ),
            ),
        )
        # Main `d_drain_k_pins`: `Nat.rec` on `s` (polymorphic in pure-BVAR `A, D`!)
        self.d_drain_k_pins = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s", B.nat())],
                lambda d, n, A, D, s: B.arrow(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), B.arrow(self.p_u2_gen(d, n, A, D), drain_at(d, n, A, D, s))),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s", B.nat())],
                lambda d, n, A, D, s: B.lam(
                    "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)),
                    lambda hdn: B.lam(
                        "ihn", self.p_u2_gen(d, n, A, D),
                        lambda ihn: B.nat_rec(
                            B.lam("sv", B.nat(), lambda sv: drain_at(d, n, A, D, sv)),
                            B.lams(
                                [("lo", B.nat()), ("f", cc.boolfn_ty)],
                                lambda lo, f: B.lam(
                                    "C", cc.circuit_ty(n, B.zero()),
                                    lambda C: B.lam(
                                        "hc", and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.zero(), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.zero(), C, f), self.all_live_from(lo, n, B.zero(), C)))),
                                        lambda hc: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(B.zero(), fg.fge2(n, B.zero(), B.fst(C))), D))), A, pr.add(A, B.zero()), pr.sym(B.nat(), pr.add(A, B.zero()), A, B.app(B.const(rw.d_add_zero_r), A)), B.app(ihn, B.zero(), f, C, B.fst(hc), B.fst(B.snd(hc)), B.fst(B.snd(B.snd(hc))))),
                                    ),
                                ),
                            ),
                            B.lam(
                                "s1", B.nat(),
                                lambda s1: B.lam(
                                    "ihs", drain_at(d, n, A, D, s1),
                                    lambda ihs: B.lams(
                                        [("lo", B.nat()), ("f", cc.boolfn_ty)],
                                        lambda lo, f: B.lam(
                                            "C", cc.circuit_ty(n, B.succ(s1)),
                                            lambda C: B.lam(
                                                "hc", and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), self.all_live_from(lo, n, B.succ(s1), C)))),
                                                lambda hc: (
                                                    lambda goal_ty: pr.or_elim(
                                                        B.idf(B.nat(), self.kpins_from(lo, B.succ(s1), B.fst(C)), B.zero()),
                                                        B.sigma("k", B.nat(), lambda k: and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, B.succ(s1))), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C), k))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(B.fst(C), k))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero())))))),
                                                        goal_ty,
                                                        B.lam("hz", B.idf(B.nat(), self.kpins_from(lo, B.succ(s1), B.fst(C)), B.zero()), lambda hz: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), u)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))), B.zero(), self.kpins_from(lo, B.succ(s1), B.fst(C)), pr.sym(B.nat(), self.kpins_from(lo, B.succ(s1), B.fst(C)), B.zero(), hz), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))), A, pr.add(A, B.zero()), pr.sym(B.nat(), pr.add(A, B.zero()), A, B.app(B.const(rw.d_add_zero_r), A)), B.app(ihn, B.succ(s1), f, C, B.fst(hc), B.fst(B.snd(hc)), B.fst(B.snd(B.snd(hc))))))),
                                                        B.lam("hex", B.sigma("k", B.nat(), lambda k: and_f(and_f(pr.nat_le(lo, k), pr.nat_lt(k, B.succ(s1))), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C), k))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(B.fst(C), k))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero())))))), lambda hex: B.app(B.const(d_drain_step_k), d, n, A, D, lo, s1, B.fst(hex), f, C, ihs, pair_f(and_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), self.all_live_from(lo, n, B.succ(s1), C))))), and_f(and_f(pr.nat_le(lo, B.fst(hex)), pr.nat_lt(B.fst(hex), B.succ(s1))), and_f(or_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C), B.fst(hex)))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(B.fst(C), B.fst(hex)))), B.nat_lit(2))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, B.fst(hex))), B.idf(B.nat(), self.pin_cnt(B.app(B.fst(C), j)), B.zero()))))), pair_f(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n)), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), self.all_live_from(lo, n, B.succ(s1), C)))), hdn, hc), B.snd(hex)))),
                                                        B.app(B.const(self.d_find_first_const_pin), lo, B.succ(s1), B.fst(C)),
                                                    )
                                                )(pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), self.kpins_from(lo, B.succ(s1), B.fst(C)))), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            s,
                        ),
                    ),
                ),
            ),
        )
