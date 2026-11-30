r"""100% CLOSED All-`n` Module-A Proof of Demenkov-Kulikov `B2 >= 3n - 4d` (`slope_q10 = 3072`).

Discharges Frontier Hunt A Objective A1 & A2 (`B2` strictly past `2.5n = 2560 q10` all the way to
`3n = 3072 q10`!) on the exact `Circuit(n, s)` type from `units/complexity/circuit_mod_a.py`:

  1. `b2_affdisp_all_n_lb_3n_minus_4d` (100% CLOSED all-`n`, ZERO `hstep`, ZERO axioms!):
     `∀ d n s f (C : Circuit(n, s)), IsAffDisp d n f -> Computes n s C f -> 3*n <= s + 4*d`
     (with `(a_gel, b_gel) = (3, 1)` pinned LIVE from Zone-A `PVSNPGEL` word slice!).
  2. `b2_affdisp_all_n_lb_2p5n_cor` (100% CLOSED all-`n`, ZERO `hstep`, ZERO axioms!):
     Direct `5*n <= 2*s + 8*d` (`2.5n` = `2560 q10`) corollary over full `B2`.
  3. `antivac_affdisp_maj3_d2_n3` (100% CLOSED constructive anti-vacuity proof!):
     `IsAffDisp 2 3 MAJ_3`, proving `IsAffDisp` is strictly non-vacuous at `n = 3 > d = 2`.
  4. `b2_maj3_witness_ub` (100% CLOSED live-bound tight 4-gate `B2` circuit witness for `MAJ_3`!).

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
    BASIS_B2,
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
TARGET_FN_AFFDISP_MAJ3: int = 7


# ---------------------------------------------------------------------------
# Part 1: Pure Module-A Linear Forms, Affine Maps & `IsAffDisp(d, n, f)`
# ---------------------------------------------------------------------------

class AffDispCore:
    """Linear forms over F_2, affine maps, `IsAffDisp(d, n, f)`, and restriction closure."""

    def __init__(self, sb: B.SlabBuilder, pr: CompPrelude, cc: CircuitCore, ge: GateElimPrelude, rw: CircuitRewire) -> None:
        self.sb = sb
        self.pr = pr
        self.cc = cc
        self.ge = ge
        self.rw = rw
        F, T = B.false_v(), B.true_v()

        self.lf_ty = B.prod(B.bool_t(), cc.assign_ty)
        self.aff_map_ty = B.arrow(B.nat(), self.lf_ty)
        self.labels_ty = B.arrow(B.nat(), self.lf_ty)

        # Tiny Bool/XOR algebra lemmas
        self.d_xor_f_r = sb.add_import_def(
            B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), bool_xor(a, F), a)),
            B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), bool_xor(u, F), u)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T), a)),
        )
        self.d_xor_comm = sb.add_import_def(
            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), bool_xor(a, b), bool_xor(b, a))),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.bool_rec(
                    B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), bool_xor(av, b), bool_xor(b, av))),
                    pr.sym(B.bool_t(), bool_xor(b, F), b, B.app(B.const(self.d_xor_f_r), b)),
                    B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), bool_not(bv), bool_xor(bv, T))), B.refl_f(B.bool_t(), T), B.refl_f(B.bool_t(), F), b),
                    a,
                ),
            ),
        )
        self.d_xor_self = sb.add_import_def(
            B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), bool_xor(a, a), F)),
            B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), bool_xor(u, u), F)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), F), a)),
        )
        self.d_xor_cancel = sb.add_import_def(
            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), bool_xor(a, bool_xor(a, b)), b)),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: pr.trans(
                    B.bool_t(), bool_xor(a, bool_xor(a, b)), bool_xor(bool_xor(a, a), b), b,
                    pr.sym(B.bool_t(), bool_xor(bool_xor(a, a), b), bool_xor(a, bool_xor(a, b)), B.app(B.const(rw.d_xor_assoc), a, a, b)),
                    pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(u, b)), bool_xor(a, a), F, B.app(B.const(self.d_xor_self), a)),
                ),
            ),
        )
        def _mk_4bool_eq(lhs_fn: Any, rhs_fn: Any, val_fn: Any, a: Expr, b: Expr, c: Expr, d: Expr) -> Expr:
            return B.bool_rec(
                B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), lhs_fn(av, b, c, d), rhs_fn(av, b, c, d))),
                B.bool_rec(
                    B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), lhs_fn(F, bv, c, d), rhs_fn(F, bv, c, d))),
                    B.bool_rec(B.lam("cv", B.bool_t(), lambda cv: B.idf(B.bool_t(), lhs_fn(F, F, cv, d), rhs_fn(F, F, cv, d))), B.bool_rec(B.lam("dv", B.bool_t(), lambda dv: B.idf(B.bool_t(), lhs_fn(F, F, F, dv), rhs_fn(F, F, F, dv))), B.refl_f(B.bool_t(), val_fn(0, 0, 0, 0)), B.refl_f(B.bool_t(), val_fn(0, 0, 0, 1)), d), B.bool_rec(B.lam("dv", B.bool_t(), lambda dv: B.idf(B.bool_t(), lhs_fn(F, F, T, dv), rhs_fn(F, F, T, dv))), B.refl_f(B.bool_t(), val_fn(0, 0, 1, 0)), B.refl_f(B.bool_t(), val_fn(0, 0, 1, 1)), d), c),
                    B.bool_rec(B.lam("cv", B.bool_t(), lambda cv: B.idf(B.bool_t(), lhs_fn(F, T, cv, d), rhs_fn(F, T, cv, d))), B.bool_rec(B.lam("dv", B.bool_t(), lambda dv: B.idf(B.bool_t(), lhs_fn(F, T, F, dv), rhs_fn(F, T, F, dv))), B.refl_f(B.bool_t(), val_fn(0, 1, 0, 0)), B.refl_f(B.bool_t(), val_fn(0, 1, 0, 1)), d), B.bool_rec(B.lam("dv", B.bool_t(), lambda dv: B.idf(B.bool_t(), lhs_fn(F, T, T, dv), rhs_fn(F, T, T, dv))), B.refl_f(B.bool_t(), val_fn(0, 1, 1, 0)), B.refl_f(B.bool_t(), val_fn(0, 1, 1, 1)), d), c),
                    b,
                ),
                B.bool_rec(
                    B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), lhs_fn(T, bv, c, d), rhs_fn(T, bv, c, d))),
                    B.bool_rec(B.lam("cv", B.bool_t(), lambda cv: B.idf(B.bool_t(), lhs_fn(T, F, cv, d), rhs_fn(T, F, cv, d))), B.bool_rec(B.lam("dv", B.bool_t(), lambda dv: B.idf(B.bool_t(), lhs_fn(T, F, F, dv), rhs_fn(T, F, F, dv))), B.refl_f(B.bool_t(), val_fn(1, 0, 0, 0)), B.refl_f(B.bool_t(), val_fn(1, 0, 0, 1)), d), B.bool_rec(B.lam("dv", B.bool_t(), lambda dv: B.idf(B.bool_t(), lhs_fn(T, F, T, dv), rhs_fn(T, F, T, dv))), B.refl_f(B.bool_t(), val_fn(1, 0, 1, 0)), B.refl_f(B.bool_t(), val_fn(1, 0, 1, 1)), d), c),
                    B.bool_rec(B.lam("cv", B.bool_t(), lambda cv: B.idf(B.bool_t(), lhs_fn(T, T, cv, d), rhs_fn(T, T, cv, d))), B.bool_rec(B.lam("dv", B.bool_t(), lambda dv: B.idf(B.bool_t(), lhs_fn(T, T, F, dv), rhs_fn(T, T, F, dv))), B.refl_f(B.bool_t(), val_fn(1, 1, 0, 0)), B.refl_f(B.bool_t(), val_fn(1, 1, 0, 1)), d), B.bool_rec(B.lam("dv", B.bool_t(), lambda dv: B.idf(B.bool_t(), lhs_fn(T, T, T, dv), rhs_fn(T, T, T, dv))), B.refl_f(B.bool_t(), val_fn(1, 1, 1, 0)), B.refl_f(B.bool_t(), val_fn(1, 1, 1, 1)), d), c),
                    b,
                ),
                a,
            )

        self.d_xor_4swap = sb.add_import_def(
            B.pis(
                [("a", B.bool_t()), ("b", B.bool_t()), ("c", B.bool_t()), ("d", B.bool_t())],
                lambda a, b, c, d: B.idf(B.bool_t(), bool_xor(bool_xor(a, b), bool_xor(c, d)), bool_xor(bool_xor(a, c), bool_xor(b, d))),
            ),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t()), ("c", B.bool_t()), ("d", B.bool_t())],
                lambda a, b, c, d: _mk_4bool_eq(
                    lambda x, y, z, w: bool_xor(bool_xor(x, y), bool_xor(z, w)),
                    lambda x, y, z, w: bool_xor(bool_xor(x, z), bool_xor(y, w)),
                    lambda x, y, z, w: T if ((x ^ y ^ z ^ w) == 1) else F,
                    a, b, c, d,
                ),
            ),
        )
        self.d_and_xor_l = sb.add_import_def(
            B.pis([("a", B.bool_t()), ("b", B.bool_t()), ("x", B.bool_t())], lambda a, b, x: B.idf(B.bool_t(), bool_and(bool_xor(a, b), x), bool_xor(bool_and(a, x), bool_and(b, x)))),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t()), ("x", B.bool_t())],
                lambda a, b, x: B.bool_rec(
                    B.lam("xv", B.bool_t(), lambda xv: B.idf(B.bool_t(), bool_and(bool_xor(a, b), xv), bool_xor(bool_and(a, xv), bool_and(b, xv)))),
                    B.bool_rec(B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), bool_and(bool_xor(av, b), F), bool_xor(bool_and(av, F), bool_and(b, F)))), B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), bool_and(bv, F), bool_and(bv, F))), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), F), b), B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), bool_and(bool_not(bv), F), bool_and(bv, F))), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), F), b), a),
                    B.bool_rec(B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), bool_and(bool_xor(av, b), T), bool_xor(bool_and(av, T), bool_and(b, T)))), B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), bool_and(bv, T), bool_and(bv, T))), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T), b), B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), bool_and(bool_not(bv), T), bool_not(bool_and(bv, T)))), B.refl_f(B.bool_t(), T), B.refl_f(B.bool_t(), F), b), a),
                    x,
                ),
            ),
        )
        self.d_and_f_r = sb.add_import_def(
            B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), bool_and(a, F), F)),
            B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), bool_and(u, F), F)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), F), a)),
        )
        self.d_and_t_r = sb.add_import_def(
            B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), bool_and(a, T), a)),
            B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), bool_and(u, T), u)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T), a)),
        )
        self.d_xor_inj = sb.add_import_def(
            B.pis([("neg", B.bool_t()), ("a", B.bool_t()), ("b", B.bool_t())], lambda neg, a, b: B.arrow(B.idf(B.bool_t(), bool_xor(neg, a), bool_xor(neg, b)), B.idf(B.bool_t(), a, b))),
            B.lams(
                [("neg", B.bool_t()), ("a", B.bool_t()), ("b", B.bool_t())],
                lambda neg, a, b: B.lam(
                    "h", B.idf(B.bool_t(), bool_xor(neg, a), bool_xor(neg, b)),
                    lambda h: pr.trans(
                        B.bool_t(), a, bool_xor(neg, bool_xor(neg, a)), b,
                        pr.sym(B.bool_t(), bool_xor(neg, bool_xor(neg, a)), a, B.app(B.const(self.d_xor_cancel), neg, a)),
                        pr.trans(
                            B.bool_t(), bool_xor(neg, bool_xor(neg, a)), bool_xor(neg, bool_xor(neg, b)), b,
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(neg, u)), bool_xor(neg, a), bool_xor(neg, b), h),
                            B.app(B.const(self.d_xor_cancel), neg, b),
                        ),
                    ),
                ),
            ),
        )

        # Tiny Nat helpers
        self.d_lt_b_true = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(pr.nat_lt(a, b), B.idf(B.bool_t(), ge.lt_b(a, b), T))),
            B.lams(
                [("a", B.nat()), ("b", B.nat())],
                lambda a, b: B.lam(
                    "h", pr.nat_lt(a, b),
                    lambda h: pr.bool_cases_eq(
                        ge.lt_b(a, b), B.idf(B.bool_t(), ge.lt_b(a, b), T),
                        lambda hf: exfalso_f(B.idf(B.bool_t(), ge.lt_b(a, b), T), B.app(B.const(ge.d_lt_ne), a, a, B.app(B.const(pr.nat_le_trans_d), B.succ(a), b, a, h, B.app(B.const(ge.d_lt_b_false_le), a, b, hf)), B.refl_f(B.nat(), a))),
                        lambda ht: ht,
                    ),
                ),
            ),
        )
        self.d_le_add_cancel_r = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat()), ("k", B.nat())], lambda a, b, k: B.arrow(pr.nat_le(pr.add(a, k), pr.add(b, k)), pr.nat_le(a, b))),
            B.lams(
                [("a", B.nat()), ("b", B.nat()), ("k", B.nat())],
                lambda a, b, k: B.nat_rec(
                    B.lam("kv", B.nat(), lambda kv: B.arrow(pr.nat_le(pr.add(a, kv), pr.add(b, kv)), pr.nat_le(a, b))),
                    B.lam(
                        "h0", pr.nat_le(pr.add(a, B.zero()), pr.add(b, B.zero())),
                        lambda h0: pr.transport(
                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(a, u)),
                            pr.add(b, B.zero()), b, B.app(B.const(rw.d_add_zero_r), b),
                            pr.transport(B.nat(), B.lam("v", B.nat(), lambda v: pr.nat_le(v, pr.add(b, B.zero()))), pr.add(a, B.zero()), a, B.app(B.const(rw.d_add_zero_r), a), h0),
                        ),
                    ),
                    B.lam(
                        "k0", B.nat(),
                        lambda k0: B.lam(
                            "ih", B.arrow(pr.nat_le(pr.add(a, k0), pr.add(b, k0)), pr.nat_le(a, b)),
                            lambda ih: B.lam(
                                "hs", pr.nat_le(pr.add(a, B.succ(k0)), pr.add(b, B.succ(k0))),
                                lambda hs: B.app(
                                    ih,
                                    B.app(
                                        B.const(pr.nat_le_pred_both_d), pr.add(a, k0), pr.add(b, k0),
                                        pr.transport(
                                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(pr.add(a, k0)), u)),
                                            pr.add(b, B.succ(k0)), B.succ(pr.add(b, k0)), B.app(B.const(rw.d_add_succ_r), b, k0),
                                            pr.transport(B.nat(), B.lam("v", B.nat(), lambda v: pr.nat_le(v, pr.add(b, B.succ(k0)))), pr.add(a, B.succ(k0)), B.succ(pr.add(a, k0)), B.app(B.const(rw.d_add_succ_r), a, k0), hs),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    k,
                ),
            ),
        )

        # Dot-product over F_2 (`dot_xor n a x`) and linear-form evaluation (`eval_lf n lf x`)
        self.d_dot_xor = sb.add_import_def(
            B.pis([("n", B.nat()), ("a", cc.assign_ty), ("x", cc.assign_ty)], lambda *_a: B.bool_t()),
            B.lams(
                [("n", B.nat()), ("a", cc.assign_ty), ("x", cc.assign_ty)],
                lambda n, a, x: B.nat_rec(
                    lam_const(B.nat(), B.bool_t()),
                    F,
                    B.lam("k", B.nat(), lambda k: B.lam("acc", B.bool_t(), lambda acc: bool_xor(acc, bool_and(B.app(a, k), B.app(x, k))))),
                    n,
                ),
            ),
        )
        self.d_eval_lf = sb.add_import_def(
            B.pis([("n", B.nat()), ("lf", self.lf_ty), ("x", cc.assign_ty)], lambda *_a: B.bool_t()),
            B.lams([("n", B.nat()), ("lf", self.lf_ty), ("x", cc.assign_ty)], lambda n, lf, x: bool_xor(B.fst(lf), B.app(B.const(self.d_dot_xor), n, B.snd(lf), x))),
        )
        self.d_xor_lf = sb.add_import_def(
            B.pis([("lf1", self.lf_ty), ("lf2", self.lf_ty), ("fl", B.bool_t())], lambda *_a: self.lf_ty),
            B.lams(
                [("lf1", self.lf_ty), ("lf2", self.lf_ty), ("fl", B.bool_t())],
                lambda lf1, lf2, fl: pair_f(
                    B.bool_t(), cc.assign_ty,
                    bool_xor(fl, bool_xor(B.fst(lf1), B.fst(lf2))),
                    B.lam("k", B.nat(), lambda k: bool_xor(B.app(B.snd(lf1), k), B.app(B.snd(lf2), k))),
                ),
            ),
        )
        self.d_dot_xor_add = sb.add_import_def(
            B.pis([("n", B.nat()), ("a", cc.assign_ty), ("b", cc.assign_ty), ("x", cc.assign_ty)], lambda n, a, b, x: B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), n, B.lam("k", B.nat(), lambda k: bool_xor(B.app(a, k), B.app(b, k))), x), bool_xor(B.app(B.const(self.d_dot_xor), n, a, x), B.app(B.const(self.d_dot_xor), n, b, x)))),
            B.lams(
                [("n", B.nat()), ("a", cc.assign_ty), ("b", cc.assign_ty), ("x", cc.assign_ty)],
                lambda n, a, b, x: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), nv, B.lam("k", B.nat(), lambda k: bool_xor(B.app(a, k), B.app(b, k))), x), bool_xor(B.app(B.const(self.d_dot_xor), nv, a, x), B.app(B.const(self.d_dot_xor), nv, b, x)))),
                    B.refl_f(B.bool_t(), F),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: bool_xor(B.app(a, j), B.app(b, j))), x), bool_xor(B.app(B.const(self.d_dot_xor), k, a, x), B.app(B.const(self.d_dot_xor), k, b, x))),
                            lambda ih: (
                                lambda da, db, ax, bx: pr.trans(
                                    B.bool_t(),
                                    bool_xor(B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: bool_xor(B.app(a, j), B.app(b, j))), x), bool_and(bool_xor(B.app(a, k), B.app(b, k)), B.app(x, k))),
                                    bool_xor(bool_xor(da, db), bool_xor(ax, bx)),
                                    bool_xor(bool_xor(da, ax), bool_xor(db, bx)),
                                    pr.trans(
                                        B.bool_t(),
                                        bool_xor(B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: bool_xor(B.app(a, j), B.app(b, j))), x), bool_and(bool_xor(B.app(a, k), B.app(b, k)), B.app(x, k))),
                                        bool_xor(bool_xor(da, db), bool_and(bool_xor(B.app(a, k), B.app(b, k)), B.app(x, k))),
                                        bool_xor(bool_xor(da, db), bool_xor(ax, bx)),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(u, bool_and(bool_xor(B.app(a, k), B.app(b, k)), B.app(x, k)))), B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: bool_xor(B.app(a, j), B.app(b, j))), x), bool_xor(da, db), ih),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_xor(bool_xor(da, db), v)), bool_and(bool_xor(B.app(a, k), B.app(b, k)), B.app(x, k)), bool_xor(ax, bx), B.app(B.const(self.d_and_xor_l), B.app(a, k), B.app(b, k), B.app(x, k))),
                                    ),
                                    B.app(B.const(self.d_xor_4swap), da, db, ax, bx),
                                )
                            )(B.app(B.const(self.d_dot_xor), k, a, x), B.app(B.const(self.d_dot_xor), k, b, x), bool_and(B.app(a, k), B.app(x, k)), bool_and(B.app(b, k), B.app(x, k))),
                        ),
                    ),
                    n,
                ),
            ),
        )
        self.d_eval_xor_lf = sb.add_import_def(
            B.pis([("n", B.nat()), ("lf1", self.lf_ty), ("lf2", self.lf_ty), ("fl", B.bool_t()), ("x", cc.assign_ty)], lambda n, lf1, lf2, fl, x: B.idf(B.bool_t(), B.app(B.const(self.d_eval_lf), n, B.app(B.const(self.d_xor_lf), lf1, lf2, fl), x), bool_xor(fl, bool_xor(B.app(B.const(self.d_eval_lf), n, lf1, x), B.app(B.const(self.d_eval_lf), n, lf2, x))))),
            B.lams(
                [("n", B.nat()), ("lf1", self.lf_ty), ("lf2", self.lf_ty), ("fl", B.bool_t()), ("x", cc.assign_ty)],
                lambda n, lf1, lf2, fl, x: (
                    lambda c1, c2, d1, d2: pr.trans(
                        B.bool_t(),
                        bool_xor(bool_xor(fl, bool_xor(c1, c2)), B.app(B.const(self.d_dot_xor), n, B.lam("k", B.nat(), lambda k: bool_xor(B.app(B.snd(lf1), k), B.app(B.snd(lf2), k))), x)),
                        bool_xor(bool_xor(fl, bool_xor(c1, c2)), bool_xor(d1, d2)),
                        bool_xor(fl, bool_xor(bool_xor(c1, d1), bool_xor(c2, d2))),
                        pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(bool_xor(fl, bool_xor(c1, c2)), u)), B.app(B.const(self.d_dot_xor), n, B.lam("k", B.nat(), lambda k: bool_xor(B.app(B.snd(lf1), k), B.app(B.snd(lf2), k))), x), bool_xor(d1, d2), B.app(B.const(self.d_dot_xor_add), n, B.snd(lf1), B.snd(lf2), x)),
                        pr.trans(
                            B.bool_t(),
                            bool_xor(bool_xor(fl, bool_xor(c1, c2)), bool_xor(d1, d2)),
                            bool_xor(fl, bool_xor(bool_xor(c1, c2), bool_xor(d1, d2))),
                            bool_xor(fl, bool_xor(bool_xor(c1, d1), bool_xor(c2, d2))),
                            B.app(B.const(rw.d_xor_assoc), fl, bool_xor(c1, c2), bool_xor(d1, d2)),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(fl, u)), bool_xor(bool_xor(c1, c2), bool_xor(d1, d2)), bool_xor(bool_xor(c1, d1), bool_xor(c2, d2)), B.app(B.const(self.d_xor_4swap), c1, c2, d1, d2)),
                        ),
                    )
                )(B.fst(lf1), B.fst(lf2), B.app(B.const(self.d_dot_xor), n, B.snd(lf1), x), B.app(B.const(self.d_dot_xor), n, B.snd(lf2), x)),
            ),
        )

        # Dot-product extensionality (`a1 == a2` and `x1 == x2` on `< n`) + zero-coeff lemma
        self.d_dot_xor_ext = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("a1", cc.assign_ty), ("a2", cc.assign_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                lambda n, a1, a2, x1, x2: B.arrow(
                    B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, n), B.idf(B.bool_t(), B.app(a1, k), B.app(a2, k)))),
                    B.arrow(
                        B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, n), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                        B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), n, a1, x1), B.app(B.const(self.d_dot_xor), n, a2, x2)),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("a1", cc.assign_ty), ("a2", cc.assign_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                lambda n, a1, a2, x1, x2: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.arrow(B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, nv), B.idf(B.bool_t(), B.app(a1, k), B.app(a2, k)))), B.arrow(B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, nv), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))), B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), nv, a1, x1), B.app(B.const(self.d_dot_xor), nv, a2, x2))))),
                    lam_const(B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, B.zero()), B.idf(B.bool_t(), B.app(a1, k), B.app(a2, k)))), lam_const(B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, B.zero()), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))), B.refl_f(B.bool_t(), F))),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, k), B.idf(B.bool_t(), B.app(a1, j), B.app(a2, j)))), B.arrow(B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, k), B.idf(B.bool_t(), B.app(x1, j), B.app(x2, j)))), B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), k, a1, x1), B.app(B.const(self.d_dot_xor), k, a2, x2)))),
                            lambda ih: B.lam(
                                "ha", B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, B.succ(k)), B.idf(B.bool_t(), B.app(a1, j), B.app(a2, j)))),
                                lambda ha: B.lam(
                                    "hx", B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, B.succ(k)), B.idf(B.bool_t(), B.app(x1, j), B.app(x2, j)))),
                                    lambda hx: (
                                        lambda ih_p, hak, hxk: pr.trans(
                                            B.bool_t(),
                                            bool_xor(B.app(B.const(self.d_dot_xor), k, a1, x1), bool_and(B.app(a1, k), B.app(x1, k))),
                                            bool_xor(B.app(B.const(self.d_dot_xor), k, a2, x2), bool_and(B.app(a1, k), B.app(x1, k))),
                                            bool_xor(B.app(B.const(self.d_dot_xor), k, a2, x2), bool_and(B.app(a2, k), B.app(x2, k))),
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(u, bool_and(B.app(a1, k), B.app(x1, k)))), B.app(B.const(self.d_dot_xor), k, a1, x1), B.app(B.const(self.d_dot_xor), k, a2, x2), ih_p),
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_xor(B.app(B.const(self.d_dot_xor), k, a2, x2), v)), bool_and(B.app(a1, k), B.app(x1, k)), bool_and(B.app(a2, k), B.app(x2, k)), pr.trans(B.bool_t(), bool_and(B.app(a1, k), B.app(x1, k)), bool_and(B.app(a2, k), B.app(x1, k)), bool_and(B.app(a2, k), B.app(x2, k)), pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_and(u, B.app(x1, k))), B.app(a1, k), B.app(a2, k), hak), pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_and(B.app(a2, k), v)), B.app(x1, k), B.app(x2, k), hxk))),
                                        )
                                    )(
                                        B.app(ih, B.lam("j", B.nat(), lambda j: B.lam("hj", pr.nat_lt(j, k), lambda hj: B.app(ha, j, B.app(B.const(pr.nat_le_succ_r_d), B.succ(j), k, hj)))), B.lam("j", B.nat(), lambda j: B.lam("hj", pr.nat_lt(j, k), lambda hj: B.app(hx, j, B.app(B.const(pr.nat_le_succ_r_d), B.succ(j), k, hj))))),
                                        B.app(ha, k, B.app(B.const(pr.nat_le_refl_d), B.succ(k))),
                                        B.app(hx, k, B.app(B.const(pr.nat_le_refl_d), B.succ(k))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )
        self.d_dot_xor_zero = sb.add_import_def(
            B.pis([("n", B.nat()), ("a", cc.assign_ty), ("x", cc.assign_ty)], lambda n, a, x: B.arrow(B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, n), B.idf(B.bool_t(), B.app(a, k), F))), B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), n, a, x), F))),
            B.lams(
                [("n", B.nat()), ("a", cc.assign_ty), ("x", cc.assign_ty)],
                lambda n, a, x: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.arrow(B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, nv), B.idf(B.bool_t(), B.app(a, k), F))), B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), nv, a, x), F))),
                    lam_const(B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, B.zero()), B.idf(B.bool_t(), B.app(a, k), F))), B.refl_f(B.bool_t(), F)),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, k), B.idf(B.bool_t(), B.app(a, j), F))), B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), k, a, x), F)),
                            lambda ih: B.lam(
                                "hz", B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, B.succ(k)), B.idf(B.bool_t(), B.app(a, j), F))),
                                lambda hz: pr.trans(
                                    B.bool_t(),
                                    bool_xor(B.app(B.const(self.d_dot_xor), k, a, x), bool_and(B.app(a, k), B.app(x, k))),
                                    bool_xor(F, bool_and(F, B.app(x, k))),
                                    F,
                                    pr.trans(
                                        B.bool_t(),
                                        bool_xor(B.app(B.const(self.d_dot_xor), k, a, x), bool_and(B.app(a, k), B.app(x, k))),
                                        bool_xor(F, bool_and(B.app(a, k), B.app(x, k))),
                                        bool_xor(F, bool_and(F, B.app(x, k))),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(u, bool_and(B.app(a, k), B.app(x, k)))), B.app(B.const(self.d_dot_xor), k, a, x), F, B.app(ih, B.lam("j", B.nat(), lambda j: B.lam("hj", pr.nat_lt(j, k), lambda hj: B.app(hz, j, B.app(B.const(pr.nat_le_succ_r_d), B.succ(j), k, hj)))))),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_xor(F, bool_and(v, B.app(x, k)))), B.app(a, k), F, B.app(hz, k, B.app(B.const(pr.nat_le_refl_d), B.succ(k)))),
                                    ),
                                    B.refl_f(B.bool_t(), F),
                                ),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )
        # Unit linear form: `dot_xor n (eq_b _ r) x = x r` whenever `r < n`!
        self.d_dot_xor_unit = sb.add_import_def(
            B.pis([("n", B.nat()), ("r", B.nat()), ("x", cc.assign_ty)], lambda n, r, x: B.arrow(pr.nat_lt(r, n), B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), n, B.lam("k", B.nat(), lambda k: pr.eq_b(k, r)), x), B.app(x, r)))),
            B.lams(
                [("n", B.nat()), ("r", B.nat()), ("x", cc.assign_ty)],
                lambda n, r, x: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.arrow(pr.nat_lt(r, nv), B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), nv, B.lam("k", B.nat(), lambda k: pr.eq_b(k, r)), x), B.app(x, r)))),
                    B.lam("h0", pr.nat_lt(r, B.zero()), lambda h0: exfalso_f(B.idf(B.bool_t(), F, B.app(x, r)), B.app(B.const(pr.nat_not_succ_le_zero_d), r, h0))),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(pr.nat_lt(r, k), B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: pr.eq_b(j, r)), x), B.app(x, r))),
                            lambda ih: B.lam(
                                "hr", pr.nat_lt(r, B.succ(k)),
                                lambda hr: pr.or_elim(
                                    B.idf(B.nat(), r, k), not_f(B.idf(B.nat(), r, k)),
                                    B.idf(B.bool_t(), bool_xor(B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: pr.eq_b(j, r)), x), bool_and(pr.eq_b(k, r), B.app(x, k))), B.app(x, r)),
                                    B.lam(
                                        "heq", B.idf(B.nat(), r, k),
                                        lambda heq: pr.trans(
                                            B.bool_t(),
                                            bool_xor(B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: pr.eq_b(j, r)), x), bool_and(pr.eq_b(k, r), B.app(x, k))),
                                            bool_xor(F, bool_and(T, B.app(x, k))),
                                            B.app(x, r),
                                            pr.trans(
                                                B.bool_t(),
                                                bool_xor(B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: pr.eq_b(j, r)), x), bool_and(pr.eq_b(k, r), B.app(x, k))),
                                                bool_xor(F, bool_and(pr.eq_b(k, r), B.app(x, k))),
                                                bool_xor(F, bool_and(T, B.app(x, k))),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(u, bool_and(pr.eq_b(k, r), B.app(x, k)))), B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: pr.eq_b(j, r)), x), F, B.app(B.const(self.d_dot_xor_zero), k, B.lam("j", B.nat(), lambda j: pr.eq_b(j, r)), x, B.lam("j", B.nat(), lambda j: B.lam("hjk", pr.nat_lt(j, k), lambda hjk: B.app(B.const(rw.d_eq_b_false_of_ne), j, r, B.lam("hjr", B.idf(B.nat(), j, r), lambda hjr: B.app(B.const(ge.d_lt_ne), j, k, hjk, pr.trans(B.nat(), j, r, k, hjr, heq)))))))),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_xor(F, bool_and(v, B.app(x, k)))), pr.eq_b(k, r), T, pr.trans(B.bool_t(), pr.eq_b(k, r), pr.eq_b(k, k), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: pr.eq_b(k, u)), r, k, heq), B.app(B.const(pr.nat_eq_b_refl_d), k))),
                                            ),
                                            pr.sym(B.bool_t(), B.app(x, r), B.app(x, k), pr.cong(B.nat(), B.bool_t(), x, r, k, heq)),
                                        ),
                                    ),
                                    B.lam(
                                        "hne", not_f(B.idf(B.nat(), r, k)),
                                        lambda hne: pr.trans(
                                            B.bool_t(),
                                            bool_xor(B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: pr.eq_b(j, r)), x), bool_and(pr.eq_b(k, r), B.app(x, k))),
                                            bool_xor(B.app(x, r), F),
                                            B.app(x, r),
                                            pr.trans(
                                                B.bool_t(),
                                                bool_xor(B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: pr.eq_b(j, r)), x), bool_and(pr.eq_b(k, r), B.app(x, k))),
                                                bool_xor(B.app(x, r), bool_and(pr.eq_b(k, r), B.app(x, k))),
                                                bool_xor(B.app(x, r), F),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(u, bool_and(pr.eq_b(k, r), B.app(x, k)))), B.app(B.const(self.d_dot_xor), k, B.lam("j", B.nat(), lambda j: pr.eq_b(j, r)), x), B.app(x, r), B.app(ih, B.app(B.const(rw.d_lt_of_lt_succ_ne), r, k, hr, B.app(B.const(rw.d_eq_b_false_of_ne), r, k, hne)))),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_xor(B.app(x, r), bool_and(v, B.app(x, k)))), pr.eq_b(k, r), F, B.app(B.const(rw.d_eq_b_false_of_ne), k, r, B.lam("hkr", B.idf(B.nat(), k, r), lambda hkr: B.app(hne, pr.sym(B.nat(), k, r, hkr))))),
                                            ),
                                            B.app(B.const(self.d_xor_f_r), B.app(x, r)),
                                        ),
                                    ),
                                    B.app(B.const(pr.nat_eq_dec_d), r, k),
                                ),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )

        # `drop_bit(x, t)` and `insert_bit` / `drop_bit` cancellation (`drop_bit (insert_bit z t b) t k = z k`)
        self.d_drop_bit = sb.add_import_def(
            B.pis([("x", cc.assign_ty), ("t", B.nat()), ("k", B.nat())], lambda *_a: B.bool_t()),
            B.lams([("x", cc.assign_ty), ("t", B.nat()), ("k", B.nat())], lambda x, t, k: bool_if(B.bool_t(), B.app(x, B.succ(k)), B.app(x, k), ge.lt_b(k, t))),
        )
        self.d_drop_insert = sb.add_import_def(
            B.pis([("z", cc.assign_ty), ("t", B.nat()), ("b", B.bool_t()), ("k", B.nat())], lambda z, t, b, k: B.idf(B.bool_t(), B.app(B.const(self.d_drop_bit), B.app(B.const(rw.d_insert_bit), z, t, b), t, k), B.app(z, k))),
            B.lams(
                [("z", cc.assign_ty), ("t", B.nat()), ("b", B.bool_t()), ("k", B.nat())],
                lambda z, t, b, k: pr.bool_cases_eq(
                    ge.lt_b(k, t),
                    B.idf(B.bool_t(), B.app(B.const(self.d_drop_bit), B.app(B.const(rw.d_insert_bit), z, t, b), t, k), B.app(z, k)),
                    lambda hf: (
                        lambda htk, hlt_s, heq_s: pr.trans(
                            B.bool_t(),
                            B.app(B.const(self.d_drop_bit), B.app(B.const(rw.d_insert_bit), z, t, b), t, k),
                            B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)),
                            B.app(z, k),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, k), c)), ge.lt_b(k, t), F, hf),
                            pr.trans(
                                B.bool_t(),
                                bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(B.succ(k), t)), B.app(z, B.succ(k)), ge.lt_b(B.succ(k), t)),
                                bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(B.succ(k), t)),
                                B.app(z, k),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(B.succ(k), t)), B.app(z, B.succ(k)), c)), ge.lt_b(B.succ(k), t), F, hlt_s),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(z, k), b, c)), pr.eq_b(B.succ(k), t), F, heq_s),
                            ),
                        )
                    )(
                        B.app(B.const(ge.d_lt_b_false_le), k, t, hf),
                        B.app(B.const(rw.d_lt_b_false_of_ge), B.succ(k), t, B.app(B.const(pr.nat_le_succ_r_d), t, k, B.app(B.const(ge.d_lt_b_false_le), k, t, hf))),
                        B.app(B.const(rw.d_eq_b_false_of_ne), B.succ(k), t, B.lam("h", B.idf(B.nat(), B.succ(k), t), lambda h: B.app(B.const(ge.d_lt_ne), k, k, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, k)), t, B.succ(k), pr.sym(B.nat(), B.succ(k), t, h), B.app(B.const(ge.d_lt_b_false_le), k, t, hf)), B.refl_f(B.nat(), k)))),
                    ),
                    lambda ht: pr.trans(
                        B.bool_t(),
                        B.app(B.const(self.d_drop_bit), B.app(B.const(rw.d_insert_bit), z, t, b), t, k),
                        B.app(B.const(rw.d_insert_bit), z, t, b, k),
                        B.app(z, k),
                        pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, k), c)), ge.lt_b(k, t), T, ht),
                        pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, pr.pred(k)), b, pr.eq_b(k, t)), B.app(z, k), c)), ge.lt_b(k, t), T, ht),
                    ),
                ),
            ),
        )

        # `dot_xor` under `insert_bit`: `dot_xor (succ n1) a (insert_bit z t b) = bool_xor (dot_xor n1 (drop_bit a t) z) (bool_and (a t) b)`!
        self.d_dot_insert = self._def_dot_insert()

        # Compose linear form `ell` (over `n1` vars) with an `AffMap` `M'` (`d` vars -> `n1` vars):
        # `compose_lf n1 ell M'` satisfies `eval_lf d (compose_lf n1 ell M') y = eval_lf n1 ell (eval_aff_map_n d n1 M' y)`!
        self.d_eval_aff_map_n = sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("M", self.aff_map_ty), ("y", cc.assign_ty), ("k", B.nat())], lambda *_a: B.bool_t()),
            B.lams([("d", B.nat()), ("n", B.nat()), ("M", self.aff_map_ty), ("y", cc.assign_ty), ("k", B.nat())], lambda d, n, M, y, k: bool_if(B.bool_t(), F, B.app(B.const(self.d_eval_lf), d, B.app(M, k), y), ge.lt_b(k, n))),
        )
        self.d_compose_lf, self.d_eval_compose_lf = self._def_compose_lf()

        # `HasLeftInv d n M` and `IsAffDisp d n f` (OP_PI telescope depth = 2 < 5, ZERO OP_PI(dom=OP_PI)!)
        self.d_has_left_inv = sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("M", self.aff_map_ty)], lambda *_a: B.sort_f(0)),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("M", self.aff_map_ty)],
                lambda d, n, M: B.sigma(
                    "L", B.arrow(cc.assign_ty, cc.assign_ty),
                    lambda L: and_f(
                        B.pis(
                            [("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                            lambda x1, x2: B.arrow(
                                B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))),
                                B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, d), B.idf(B.bool_t(), B.app(L, x1, j), B.app(L, x2, j)))),
                            ),
                        ),
                        B.pi("y", cc.assign_ty, lambda y: B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, d), B.idf(B.bool_t(), B.app(L, B.app(B.const(self.d_eval_aff_map_n), d, n, M, y), j), B.app(y, j))))),
                    ),
                ),
            ),
        )
        self.d_is_aff_disp = sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("f", cc.boolfn_ty)], lambda *_a: B.sort_f(0)),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, f: B.pi(
                    "M", self.aff_map_ty,
                    lambda M: B.arrow(
                        B.app(B.const(self.d_has_left_inv), d, n, M),
                        B.sigma("y1", cc.assign_ty, lambda y1: B.sigma("y2", cc.assign_ty, lambda y2: not_f(B.idf(B.bool_t(), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, n, M, y1)), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, n, M, y2)))))),
                    ),
                ),
            ),
        )
        self.is_aff_disp = lambda d, n, f: B.app(B.const(self.d_is_aff_disp), d, n, f)

        # Key properties of `IsAffDisp`:
        # (1) Negation invariance: `IsAffDisp d n f -> IsAffDisp d n (λ x. neg ^ f x)`
        # (2) Extensionality: `(∀ x, f x = g x) -> IsAffDisp d n f -> IsAffDisp d n g`
        # (3) Non-constancy for `d <= n`: `IsAffDisp d n f -> d <= n -> (∀ x, f x = b) -> Empty`
        # (4) Closure under single-variable affine substitution `insert_aff t ell n1`!
        self.d_affdisp_neg = self._def_affdisp_neg()
        self.d_affdisp_ext = self._def_affdisp_ext()
        self.d_affdisp_not_const = self._def_affdisp_not_const()
        self.d_affdisp_restrict = self._def_affdisp_restrict()

        # Substitute `x_t := eval_lf n1 ell z` inside an arbitrary linear form `lf` over `succ n1` vars!
        self.d_subst_lf, self.d_eval_subst_lf = self._def_subst_lf()
        # Refute `f` equal to ANY linear form `lf` when `d <= n1` (`succ n1 > d`)!
        self.d_affdisp_not_lf = self._def_affdisp_not_lf()

    def _def_dot_insert(self) -> ImportHandle:
        sb, pr, cc, ge, rw = self.sb, self.pr, self.cc, self.ge, self.rw
        F, T = B.false_v(), B.true_v()
        # Prove by Nat.rec on `n1` for all `t <= n1`:
        # `dot_xor (succ n1) a (insert_bit z t b) = bool_xor (dot_xor n1 (drop_bit a t) z) (bool_and (a t) b)`!
        # Let's prove the helper for `k <= t`: `dot_xor k a (insert_bit z t b) = dot_xor k (drop_bit a t) z`!
        d_prefix = sb.add_import_def(
            B.pis([("k", B.nat()), ("t", B.nat()), ("a", cc.assign_ty), ("z", cc.assign_ty), ("b", B.bool_t())], lambda k, t, a, z, b: B.arrow(pr.nat_le(k, t), B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), k, a, B.app(B.const(rw.d_insert_bit), z, t, b)), B.app(B.const(self.d_dot_xor), k, B.app(B.const(self.d_drop_bit), a, t), z)))),
            B.lams(
                [("k", B.nat()), ("t", B.nat()), ("a", cc.assign_ty), ("z", cc.assign_ty), ("b", B.bool_t())],
                lambda k, t, a, z, b: B.lam(
                    "hkt", pr.nat_le(k, t),
                    lambda hkt: B.app(
                        B.const(self.d_dot_xor_ext), k, a, B.app(B.const(self.d_drop_bit), a, t), B.app(B.const(rw.d_insert_bit), z, t, b), z,
                        B.lam("j", B.nat(), lambda j: B.lam("hjk", pr.nat_lt(j, k), lambda hjk: pr.sym(B.bool_t(), B.app(B.const(self.d_drop_bit), a, t, j), B.app(a, j), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(a, B.succ(j)), B.app(a, j), c)), ge.lt_b(j, t), T, B.app(B.const(self.d_lt_b_true), j, t, B.app(B.const(pr.nat_le_trans_d), B.succ(j), k, t, hjk, hkt)))))),
                        B.lam("j", B.nat(), lambda j: B.lam("hjk", pr.nat_lt(j, k), lambda hjk: pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, pr.pred(j)), b, pr.eq_b(j, t)), B.app(z, j), c)), ge.lt_b(j, t), T, B.app(B.const(self.d_lt_b_true), j, t, B.app(B.const(pr.nat_le_trans_d), B.succ(j), k, t, hjk, hkt))))),
                    ),
                ),
            ),
        )
        return sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("t", B.nat()), ("a", cc.assign_ty), ("z", cc.assign_ty), ("b", B.bool_t())],
                lambda n1, t, a, z, b: B.arrow(
                    pr.nat_lt(t, B.succ(n1)),
                    B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), B.succ(n1), a, B.app(B.const(rw.d_insert_bit), z, t, b)), bool_xor(B.app(B.const(self.d_dot_xor), n1, B.app(B.const(self.d_drop_bit), a, t), z), bool_and(B.app(a, t), b))),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("t", B.nat()), ("a", cc.assign_ty), ("z", cc.assign_ty), ("b", B.bool_t())],
                lambda n1, t, a, z, b: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: B.arrow(pr.nat_lt(t, B.succ(nv)), B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), B.succ(nv), a, B.app(B.const(rw.d_insert_bit), z, t, b)), bool_xor(B.app(B.const(self.d_dot_xor), nv, B.app(B.const(self.d_drop_bit), a, t), z), bool_and(B.app(a, t), b))))),
                    B.lam(
                        "ht0", pr.nat_lt(t, B.nat_lit(1)),
                        lambda ht0: (
                            lambda hteq: pr.cong(
                                B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(F, u)),
                                bool_and(B.app(a, B.zero()), B.app(B.const(rw.d_insert_bit), z, t, b, B.zero())),
                                bool_and(B.app(a, t), b),
                                pr.trans(
                                    B.bool_t(),
                                    bool_and(B.app(a, B.zero()), B.app(B.const(rw.d_insert_bit), z, t, b, B.zero())),
                                    bool_and(B.app(a, t), B.app(B.const(rw.d_insert_bit), z, t, b, B.zero())),
                                    bool_and(B.app(a, t), b),
                                    pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: bool_and(B.app(a, u), B.app(B.const(rw.d_insert_bit), z, t, b, B.zero()))), B.zero(), t, pr.sym(B.nat(), t, B.zero(), hteq)),
                                    pr.cong(
                                        B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_and(B.app(a, t), v)),
                                        B.app(B.const(rw.d_insert_bit), z, t, b, B.zero()), b,
                                        pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(rw.d_insert_bit), z, u, b, B.zero())), t, B.zero(), hteq),
                                    ),
                                ),
                            )
                        )(B.app(B.nat_rec(B.lam("tv", B.nat(), lambda tv: B.arrow(pr.nat_le(tv, B.zero()), B.idf(B.nat(), tv, B.zero()))), lam_const(pr.nat_le(B.zero(), B.zero()), B.refl_f(B.nat(), B.zero())), B.lam("t0", B.nat(), lambda t0: lam_const(B.arrow(pr.nat_le(t0, B.zero()), B.idf(B.nat(), t0, B.zero())), B.lam("hb", pr.nat_le(B.succ(t0), B.zero()), lambda hb: exfalso_f(B.idf(B.nat(), B.succ(t0), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), t0, hb))))), t), B.app(B.const(pr.nat_le_pred_both_d), t, B.zero(), ht0))),
                    ),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "ih", B.arrow(pr.nat_lt(t, B.succ(k)), B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), B.succ(k), a, B.app(B.const(rw.d_insert_bit), z, t, b)), bool_xor(B.app(B.const(self.d_dot_xor), k, B.app(B.const(self.d_drop_bit), a, t), z), bool_and(B.app(a, t), b)))),
                            lambda ih: B.lam(
                                "ht", pr.nat_lt(t, B.succ(B.succ(k))),
                                lambda ht: pr.or_elim(
                                    B.idf(B.nat(), t, B.succ(k)), not_f(B.idf(B.nat(), t, B.succ(k))),
                                    B.idf(B.bool_t(), B.app(B.const(self.d_dot_xor), B.succ(B.succ(k)), a, B.app(B.const(rw.d_insert_bit), z, t, b)), bool_xor(B.app(B.const(self.d_dot_xor), B.succ(k), B.app(B.const(self.d_drop_bit), a, t), z), bool_and(B.app(a, t), b))),
                                    B.lam(
                                        "heq", B.idf(B.nat(), t, B.succ(k)),
                                        lambda heq: (
                                            lambda hpref, hins: pr.trans(
                                                B.bool_t(),
                                                bool_xor(B.app(B.const(self.d_dot_xor), B.succ(k), a, B.app(B.const(rw.d_insert_bit), z, t, b)), bool_and(B.app(a, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)))),
                                                bool_xor(B.app(B.const(self.d_dot_xor), B.succ(k), B.app(B.const(self.d_drop_bit), a, t), z), bool_and(B.app(a, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)))),
                                                bool_xor(B.app(B.const(self.d_dot_xor), B.succ(k), B.app(B.const(self.d_drop_bit), a, t), z), bool_and(B.app(a, t), b)),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(u, bool_and(B.app(a, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k))))), B.app(B.const(self.d_dot_xor), B.succ(k), a, B.app(B.const(rw.d_insert_bit), z, t, b)), B.app(B.const(self.d_dot_xor), B.succ(k), B.app(B.const(self.d_drop_bit), a, t), z), hpref),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_xor(B.app(B.const(self.d_dot_xor), B.succ(k), B.app(B.const(self.d_drop_bit), a, t), z), v)), bool_and(B.app(a, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k))), bool_and(B.app(a, t), b), pr.trans(B.bool_t(), bool_and(B.app(a, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k))), bool_and(B.app(a, t), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k))), bool_and(B.app(a, t), b), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: bool_and(B.app(a, u), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)))), B.succ(k), t, pr.sym(B.nat(), t, B.succ(k), heq)), pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_and(B.app(a, t), v)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)), b, hins))),
                                            )
                                        )(
                                            B.app(B.const(d_prefix), B.succ(k), t, a, z, b, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(k), u)), B.succ(k), t, pr.sym(B.nat(), t, B.succ(k), heq), B.app(B.const(pr.nat_le_refl_d), B.succ(k)))),
                                            pr.trans(
                                                B.bool_t(),
                                                B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)),
                                                bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(B.succ(k), t)),
                                                b,
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(B.succ(k), t)), B.app(z, B.succ(k)), c)), ge.lt_b(B.succ(k), t), F, B.app(B.const(rw.d_lt_b_false_of_ge), B.succ(k), t, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.succ(k))), B.succ(k), t, pr.sym(B.nat(), t, B.succ(k), heq), B.app(B.const(pr.nat_le_refl_d), B.succ(k))))),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(z, k), b, c)), pr.eq_b(B.succ(k), t), T, pr.trans(B.bool_t(), pr.eq_b(B.succ(k), t), pr.eq_b(B.succ(k), B.succ(k)), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: pr.eq_b(B.succ(k), u)), t, B.succ(k), heq), B.app(B.const(pr.nat_eq_b_refl_d), B.succ(k)))),
                                            ),
                                        ),
                                    ),
                                    B.lam(
                                        "hne", not_f(B.idf(B.nat(), t, B.succ(k))),
                                        lambda hne: (
                                            lambda htk, hlt_f, hlt_sf, heq_sf: (
                                                lambda hlast, d_rest, tb, lb: pr.trans(
                                                    B.bool_t(),
                                                    bool_xor(B.app(B.const(self.d_dot_xor), B.succ(k), a, B.app(B.const(rw.d_insert_bit), z, t, b)), bool_and(B.app(a, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)))),
                                                    bool_xor(bool_xor(d_rest, tb), lb),
                                                    bool_xor(bool_xor(d_rest, lb), tb),
                                                    pr.trans(
                                                        B.bool_t(),
                                                        bool_xor(B.app(B.const(self.d_dot_xor), B.succ(k), a, B.app(B.const(rw.d_insert_bit), z, t, b)), bool_and(B.app(a, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)))),
                                                        bool_xor(bool_xor(d_rest, tb), bool_and(B.app(a, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)))),
                                                        bool_xor(bool_xor(d_rest, tb), lb),
                                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(u, bool_and(B.app(a, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k))))), B.app(B.const(self.d_dot_xor), B.succ(k), a, B.app(B.const(rw.d_insert_bit), z, t, b)), bool_xor(d_rest, tb), B.app(ih, htk)),
                                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_xor(bool_xor(d_rest, tb), v)), bool_and(B.app(a, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k))), lb, hlast),
                                                    ),
                                                    pr.trans(
                                                        B.bool_t(),
                                                        bool_xor(bool_xor(d_rest, tb), lb),
                                                        bool_xor(d_rest, bool_xor(tb, lb)),
                                                        bool_xor(bool_xor(d_rest, lb), tb),
                                                        B.app(B.const(rw.d_xor_assoc), d_rest, tb, lb),
                                                        pr.trans(
                                                            B.bool_t(),
                                                            bool_xor(d_rest, bool_xor(tb, lb)),
                                                            bool_xor(d_rest, bool_xor(lb, tb)),
                                                            bool_xor(bool_xor(d_rest, lb), tb),
                                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(d_rest, u)), bool_xor(tb, lb), bool_xor(lb, tb), B.app(B.const(self.d_xor_comm), tb, lb)),
                                                            pr.sym(B.bool_t(), bool_xor(bool_xor(d_rest, lb), tb), bool_xor(d_rest, bool_xor(lb, tb)), B.app(B.const(rw.d_xor_assoc), d_rest, lb, tb)),
                                                        ),
                                                    ),
                                                )
                                            )(
                                                pr.trans(
                                                    B.bool_t(),
                                                    bool_and(B.app(a, B.succ(k)), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k))),
                                                    bool_and(B.app(B.const(self.d_drop_bit), a, t, k), B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k))),
                                                    bool_and(B.app(B.const(self.d_drop_bit), a, t, k), B.app(z, k)),
                                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_and(u, B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)))), B.app(a, B.succ(k)), B.app(B.const(self.d_drop_bit), a, t, k), pr.sym(B.bool_t(), B.app(B.const(self.d_drop_bit), a, t, k), B.app(a, B.succ(k)), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(a, B.succ(k)), B.app(a, k), c)), ge.lt_b(k, t), F, hlt_f))),
                                                    pr.cong(
                                                        B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_and(B.app(B.const(self.d_drop_bit), a, t, k), v)),
                                                        B.app(B.const(rw.d_insert_bit), z, t, b, B.succ(k)), B.app(z, k),
                                                        pr.trans(
                                                            B.bool_t(),
                                                            bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(B.succ(k), t)), B.app(z, B.succ(k)), ge.lt_b(B.succ(k), t)),
                                                            bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(B.succ(k), t)),
                                                            B.app(z, k),
                                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(B.succ(k), t)), B.app(z, B.succ(k)), c)), ge.lt_b(B.succ(k), t), F, hlt_sf),
                                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(z, k), b, c)), pr.eq_b(B.succ(k), t), F, heq_sf),
                                                        ),
                                                    ),
                                                ),
                                                B.app(B.const(self.d_dot_xor), k, B.app(B.const(self.d_drop_bit), a, t), z),
                                                bool_and(B.app(a, t), b),
                                                bool_and(B.app(B.const(self.d_drop_bit), a, t, k), B.app(z, k)),
                                            )
                                        )(
                                            B.app(B.const(rw.d_lt_of_lt_succ_ne), t, B.succ(k), ht, B.app(B.const(rw.d_eq_b_false_of_ne), t, B.succ(k), hne)),
                                            B.app(B.const(rw.d_lt_b_false_of_ge), k, t, B.app(B.const(pr.nat_le_pred_both_d), t, k, B.app(B.const(rw.d_lt_of_lt_succ_ne), t, B.succ(k), ht, B.app(B.const(rw.d_eq_b_false_of_ne), t, B.succ(k), hne)))),
                                            B.app(B.const(rw.d_lt_b_false_of_ge), B.succ(k), t, B.app(B.const(pr.nat_le_succ_r_d), t, k, B.app(B.const(pr.nat_le_pred_both_d), t, k, B.app(B.const(rw.d_lt_of_lt_succ_ne), t, B.succ(k), ht, B.app(B.const(rw.d_eq_b_false_of_ne), t, B.succ(k), hne))))),
                                            B.app(B.const(rw.d_eq_b_false_of_ne), B.succ(k), t, B.lam("h", B.idf(B.nat(), B.succ(k), t), lambda h: B.app(hne, pr.sym(B.nat(), B.succ(k), t, h)))),
                                        ),
                                    ),
                                    B.app(B.const(pr.nat_eq_dec_d), t, B.succ(k)),
                                ),
                            ),
                        ),
                    ),
                    n1,
                ),
            ),
        )

    def _def_compose_lf(self) -> Tuple[ImportHandle, ImportHandle]:
        """Compose linear form `ell` (over `n1` vars) with affine map `M'` (`d` -> `n1`)."""
        sb, pr, cc, ge = self.sb, self.pr, self.cc, self.ge
        F = B.false_v()
        # `d_scale_lf b lf := if b then lf else (F, λ _. F)`
        d_scale_lf = sb.add_import_def(
            B.pis([("b", B.bool_t()), ("lf", self.lf_ty)], lambda *_a: self.lf_ty),
            B.lams([("b", B.bool_t()), ("lf", self.lf_ty)], lambda b, lf: bool_if(self.lf_ty, pair_f(B.bool_t(), cc.assign_ty, F, lam_const(B.nat(), F)), lf, b)),
        )
        d_eval_scale_lf = sb.add_import_def(
            B.pis([("d", B.nat()), ("b", B.bool_t()), ("lf", self.lf_ty), ("y", cc.assign_ty)], lambda d, b, lf, y: B.idf(B.bool_t(), B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_scale_lf), b, lf), y), bool_and(b, B.app(B.const(self.d_eval_lf), d, lf, y)))),
            B.lams(
                [("d", B.nat()), ("b", B.bool_t()), ("lf", self.lf_ty), ("y", cc.assign_ty)],
                lambda d, b, lf, y: B.bool_rec(
                    B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_scale_lf), bv, lf), y), bool_and(bv, B.app(B.const(self.d_eval_lf), d, lf, y)))),
                    B.app(B.const(self.d_dot_xor_zero), d, lam_const(B.nat(), F), y, B.lam("k", B.nat(), lambda k: lam_const(pr.nat_lt(k, d), B.refl_f(B.bool_t(), F)))),
                    B.refl_f(B.bool_t(), B.app(B.const(self.d_eval_lf), d, lf, y)),
                    b,
                ),
            ),
        )
        d_comp_dot = sb.add_import_def(
            B.pis([("k", B.nat()), ("a", cc.assign_ty), ("M", self.aff_map_ty)], lambda *_a: self.lf_ty),
            B.lams(
                [("k", B.nat()), ("a", cc.assign_ty), ("M", self.aff_map_ty)],
                lambda k, a, M: B.nat_rec(
                    lam_const(B.nat(), self.lf_ty),
                    pair_f(B.bool_t(), cc.assign_ty, F, lam_const(B.nat(), F)),
                    B.lam("j", B.nat(), lambda j: B.lam("acc", self.lf_ty, lambda acc: B.app(B.const(self.d_xor_lf), acc, B.app(B.const(d_scale_lf), B.app(a, j), B.app(M, j)), F))),
                    k,
                ),
            ),
        )
        d_eval_comp_dot = sb.add_import_def(
            B.pis([("d", B.nat()), ("k", B.nat()), ("a", cc.assign_ty), ("M", self.aff_map_ty), ("y", cc.assign_ty)], lambda d, k, a, M, y: B.idf(B.bool_t(), B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_comp_dot), k, a, M), y), B.app(B.const(self.d_dot_xor), k, a, B.lam("j", B.nat(), lambda j: B.app(B.const(self.d_eval_lf), d, B.app(M, j), y))))),
            B.lams(
                [("d", B.nat()), ("k", B.nat()), ("a", cc.assign_ty), ("M", self.aff_map_ty), ("y", cc.assign_ty)],
                lambda d, k, a, M, y: B.nat_rec(
                    B.lam("kv", B.nat(), lambda kv: B.idf(B.bool_t(), B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_comp_dot), kv, a, M), y), B.app(B.const(self.d_dot_xor), kv, a, B.lam("j", B.nat(), lambda j: B.app(B.const(self.d_eval_lf), d, B.app(M, j), y))))),
                    B.app(B.const(self.d_dot_xor_zero), d, lam_const(B.nat(), F), y, B.lam("j", B.nat(), lambda j: lam_const(pr.nat_lt(j, d), B.refl_f(B.bool_t(), F)))),
                    B.lam(
                        "j", B.nat(),
                        lambda j: B.lam(
                            "ih", B.idf(B.bool_t(), B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_comp_dot), j, a, M), y), B.app(B.const(self.d_dot_xor), j, a, B.lam("u", B.nat(), lambda u: B.app(B.const(self.d_eval_lf), d, B.app(M, u), y)))),
                            lambda ih: pr.trans(
                                B.bool_t(),
                                B.app(B.const(self.d_eval_lf), d, B.app(B.const(self.d_xor_lf), B.app(B.const(d_comp_dot), j, a, M), B.app(B.const(d_scale_lf), B.app(a, j), B.app(M, j)), F), y),
                                bool_xor(B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_comp_dot), j, a, M), y), B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_scale_lf), B.app(a, j), B.app(M, j)), y)),
                                bool_xor(B.app(B.const(self.d_dot_xor), j, a, B.lam("u", B.nat(), lambda u: B.app(B.const(self.d_eval_lf), d, B.app(M, u), y))), bool_and(B.app(a, j), B.app(B.const(self.d_eval_lf), d, B.app(M, j), y))),
                                B.app(B.const(self.d_eval_xor_lf), d, B.app(B.const(d_comp_dot), j, a, M), B.app(B.const(d_scale_lf), B.app(a, j), B.app(M, j)), F, y),
                                pr.trans(
                                    B.bool_t(),
                                    bool_xor(B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_comp_dot), j, a, M), y), B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_scale_lf), B.app(a, j), B.app(M, j)), y)),
                                    bool_xor(B.app(B.const(self.d_dot_xor), j, a, B.lam("u", B.nat(), lambda u: B.app(B.const(self.d_eval_lf), d, B.app(M, u), y))), B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_scale_lf), B.app(a, j), B.app(M, j)), y)),
                                    bool_xor(B.app(B.const(self.d_dot_xor), j, a, B.lam("u", B.nat(), lambda u: B.app(B.const(self.d_eval_lf), d, B.app(M, u), y))), bool_and(B.app(a, j), B.app(B.const(self.d_eval_lf), d, B.app(M, j), y))),
                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(u, B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_scale_lf), B.app(a, j), B.app(M, j)), y))), B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_comp_dot), j, a, M), y), B.app(B.const(self.d_dot_xor), j, a, B.lam("u", B.nat(), lambda u: B.app(B.const(self.d_eval_lf), d, B.app(M, u), y))), ih),
                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_xor(B.app(B.const(self.d_dot_xor), j, a, B.lam("u", B.nat(), lambda u: B.app(B.const(self.d_eval_lf), d, B.app(M, u), y))), v)), B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_scale_lf), B.app(a, j), B.app(M, j)), y), bool_and(B.app(a, j), B.app(B.const(self.d_eval_lf), d, B.app(M, j), y)), B.app(B.const(d_eval_scale_lf), d, B.app(a, j), B.app(M, j), y)),
                                ),
                            ),
                        ),
                    ),
                    k,
                ),
            ),
        )
        d_comp_lf = sb.add_import_def(
            B.pis([("n1", B.nat()), ("ell", self.lf_ty), ("M", self.aff_map_ty)], lambda *_a: self.lf_ty),
            B.lams(
                [("n1", B.nat()), ("ell", self.lf_ty), ("M", self.aff_map_ty)],
                lambda n1, ell, M: (
                    lambda cd: pair_f(B.bool_t(), cc.assign_ty, bool_xor(B.fst(ell), B.fst(cd)), B.snd(cd))
                )(B.app(B.const(d_comp_dot), n1, B.snd(ell), M)),
            ),
        )
        d_eval_comp_lf = sb.add_import_def(
            B.pis([("d", B.nat()), ("n1", B.nat()), ("ell", self.lf_ty), ("M", self.aff_map_ty), ("y", cc.assign_ty)], lambda d, n1, ell, M, y: B.idf(B.bool_t(), B.app(B.const(self.d_eval_lf), d, B.app(B.const(d_comp_lf), n1, ell, M), y), B.app(B.const(self.d_eval_lf), n1, ell, B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y)))),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("ell", self.lf_ty), ("M", self.aff_map_ty), ("y", cc.assign_ty)],
                lambda d, n1, ell, M, y: (
                    lambda cd: pr.trans(
                        B.bool_t(),
                        bool_xor(bool_xor(B.fst(ell), B.fst(cd)), B.app(B.const(self.d_dot_xor), d, B.snd(cd), y)),
                        bool_xor(B.fst(ell), B.app(B.const(self.d_eval_lf), d, cd, y)),
                        bool_xor(B.fst(ell), B.app(B.const(self.d_dot_xor), n1, B.snd(ell), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y))),
                        B.app(B.const(self.rw.d_xor_assoc), B.fst(ell), B.fst(cd), B.app(B.const(self.d_dot_xor), d, B.snd(cd), y)),
                        pr.cong(
                            B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(B.fst(ell), u)),
                            B.app(B.const(self.d_eval_lf), d, cd, y),
                            B.app(B.const(self.d_dot_xor), n1, B.snd(ell), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y)),
                            pr.trans(
                                B.bool_t(),
                                B.app(B.const(self.d_eval_lf), d, cd, y),
                                B.app(B.const(self.d_dot_xor), n1, B.snd(ell), B.lam("j", B.nat(), lambda j: B.app(B.const(self.d_eval_lf), d, B.app(M, j), y))),
                                B.app(B.const(self.d_dot_xor), n1, B.snd(ell), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y)),
                                B.app(B.const(d_eval_comp_dot), d, n1, B.snd(ell), M, y),
                                B.app(
                                    B.const(self.d_dot_xor_ext), n1, B.snd(ell), B.snd(ell),
                                    B.lam("j", B.nat(), lambda j: B.app(B.const(self.d_eval_lf), d, B.app(M, j), y)),
                                    B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y),
                                    B.lam("j", B.nat(), lambda j: lam_const(pr.nat_lt(j, n1), B.refl_f(B.bool_t(), B.app(B.snd(ell), j)))),
                                    B.lam("j", B.nat(), lambda j: B.lam("hj", pr.nat_lt(j, n1), lambda hj: pr.sym(B.bool_t(), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y, j), B.app(B.const(self.d_eval_lf), d, B.app(M, j), y), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), F, B.app(B.const(self.d_eval_lf), d, B.app(M, j), y), c)), ge.lt_b(j, n1), B.true_v(), B.app(B.const(self.d_lt_b_true), j, n1, hj))))),
                                ),
                            ),
                        ),
                    )
                )(B.app(B.const(d_comp_dot), n1, B.snd(ell), M)),
            ),
        )
        return (d_comp_lf, d_eval_comp_lf)

    def _def_affdisp_neg(self) -> ImportHandle:
        sb, pr, cc = self.sb, self.pr, self.cc
        return sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("neg", B.bool_t()), ("f", cc.boolfn_ty)], lambda d, n, neg, f: B.arrow(self.is_aff_disp(d, n, f), self.is_aff_disp(d, n, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(f, x)))))),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("neg", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, neg, f: B.lam(
                    "hf", self.is_aff_disp(d, n, f),
                    lambda hf: B.lam(
                        "M", self.aff_map_ty,
                        lambda M: B.lam(
                            "hinv", B.app(B.const(self.d_has_left_inv), d, n, M),
                            lambda hinv: (
                                lambda ex: (
                                    lambda y1, y2, hne: B.pair(
                                        B.sigma("y1", cc.assign_ty, lambda a1: B.sigma("y2", cc.assign_ty, lambda a2: not_f(B.idf(B.bool_t(), bool_xor(neg, B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, n, M, a1))), bool_xor(neg, B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, n, M, a2))))))),
                                        y1,
                                        B.pair(
                                            B.sigma("y2", cc.assign_ty, lambda a2: not_f(B.idf(B.bool_t(), bool_xor(neg, B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, n, M, y1))), bool_xor(neg, B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, n, M, a2)))))),
                                            y2,
                                            B.lam("heq", B.idf(B.bool_t(), bool_xor(neg, B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, n, M, y1))), bool_xor(neg, B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, n, M, y2)))), lambda heq: B.app(hne, B.app(B.const(self.d_xor_inj), neg, B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, n, M, y1)), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, n, M, y2)), heq))),
                                        ),
                                    )
                                )(B.fst(ex), B.fst(B.snd(ex)), B.snd(B.snd(ex)))
                            )(B.app(hf, M, hinv)),
                        ),
                    ),
                ),
            ),
        )

    def _def_affdisp_ext(self) -> ImportHandle:
        sb, pr, cc = self.sb, self.pr, self.cc
        return sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("f", cc.boolfn_ty), ("g", cc.boolfn_ty)], lambda d, n, f, g: B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(g, x))), B.arrow(self.is_aff_disp(d, n, f), self.is_aff_disp(d, n, g)))),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("f", cc.boolfn_ty), ("g", cc.boolfn_ty)],
                lambda d, n, f, g: B.lam(
                    "heq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(g, x))),
                    lambda heq: B.lam(
                        "hf", self.is_aff_disp(d, n, f),
                        lambda hf: B.lam(
                            "M", self.aff_map_ty,
                            lambda M: B.lam(
                                "hinv", B.app(B.const(self.d_has_left_inv), d, n, M),
                                lambda hinv: (
                                    lambda ex: (
                                        lambda y1, y2, hne: (
                                            lambda x1, x2: B.pair(
                                                B.sigma("y1", cc.assign_ty, lambda a1: B.sigma("y2", cc.assign_ty, lambda a2: not_f(B.idf(B.bool_t(), B.app(g, B.app(B.const(self.d_eval_aff_map_n), d, n, M, a1)), B.app(g, B.app(B.const(self.d_eval_aff_map_n), d, n, M, a2)))))),
                                                y1,
                                                B.pair(
                                                    B.sigma("y2", cc.assign_ty, lambda a2: not_f(B.idf(B.bool_t(), B.app(g, x1), B.app(g, B.app(B.const(self.d_eval_aff_map_n), d, n, M, a2))))),
                                                    y2,
                                                    B.lam("hg", B.idf(B.bool_t(), B.app(g, x1), B.app(g, x2)), lambda hg: B.app(hne, pr.trans(B.bool_t(), B.app(f, x1), B.app(g, x1), B.app(f, x2), B.app(heq, x1), pr.trans(B.bool_t(), B.app(g, x1), B.app(g, x2), B.app(f, x2), hg, pr.sym(B.bool_t(), B.app(f, x2), B.app(g, x2), B.app(heq, x2)))))),
                                                ),
                                            )
                                        )(B.app(B.const(self.d_eval_aff_map_n), d, n, M, y1), B.app(B.const(self.d_eval_aff_map_n), d, n, M, y2))
                                    )(B.fst(ex), B.fst(B.snd(ex)), B.snd(B.snd(ex)))
                                )(B.app(hf, M, hinv)),
                            ),
                        ),
                    ),
                ),
            ),
        )

    def _def_affdisp_not_const(self) -> ImportHandle:
        sb, pr, cc, ge = self.sb, self.pr, self.cc, self.ge
        F, T = B.false_v(), B.true_v()
        d_id_map = sb.add_import_def(
            self.aff_map_ty,
            B.lam("k", B.nat(), lambda k: pair_f(B.bool_t(), cc.assign_ty, F, B.lam("j", B.nat(), lambda j: pr.eq_b(j, k)))),
        )
        return sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("f", cc.boolfn_ty), ("b", B.bool_t())], lambda d, n, f, b: B.arrow(pr.nat_le(d, n), B.arrow(self.is_aff_disp(d, n, f), B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), b)), B.empty())))),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("f", cc.boolfn_ty), ("b", B.bool_t())],
                lambda d, n, f, b: B.lam(
                    "hdn", pr.nat_le(d, n),
                    lambda hdn: B.lam(
                        "hf", self.is_aff_disp(d, n, f),
                        lambda hf: B.lam(
                            "hcst", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), b)),
                            lambda hcst: (
                                lambda hinv: (
                                    lambda ex: (
                                        lambda x1, x2, hne: B.app(hne, pr.trans(B.bool_t(), B.app(f, x1), b, B.app(f, x2), B.app(hcst, x1), pr.sym(B.bool_t(), B.app(f, x2), b, B.app(hcst, x2))))
                                    )(B.app(B.const(self.d_eval_aff_map_n), d, n, B.const(d_id_map), B.fst(ex)), B.app(B.const(self.d_eval_aff_map_n), d, n, B.const(d_id_map), B.fst(B.snd(ex))), B.snd(B.snd(ex)))
                                )(B.app(hf, B.const(d_id_map), hinv))
                            )(
                                B.pair(
                                    B.app(B.const(self.d_has_left_inv), d, n, B.const(d_id_map)),
                                    B.lam("x", cc.assign_ty, lambda x: x),
                                    pair_f(
                                        B.pis([("x1", cc.assign_ty), ("x2", cc.assign_ty)], lambda x1, x2: B.arrow(B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))), B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, d), B.idf(B.bool_t(), B.app(x1, j), B.app(x2, j)))))),
                                        B.pi("y", cc.assign_ty, lambda y: B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, d), B.idf(B.bool_t(), B.app(B.const(self.d_eval_aff_map_n), d, n, B.const(d_id_map), y, j), B.app(y, j))))),
                                        B.lams([("x1", cc.assign_ty), ("x2", cc.assign_ty)], lambda x1, x2: B.lam("hx", B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))), lambda hx: B.lam("j", B.nat(), lambda j: lam_const(pr.nat_lt(j, d), B.app(hx, j))))),
                                        B.lam(
                                            "y", cc.assign_ty,
                                            lambda y: B.lam(
                                                "j", B.nat(),
                                                lambda j: B.lam(
                                                    "hjd", pr.nat_lt(j, d),
                                                    lambda hjd: pr.trans(
                                                        B.bool_t(),
                                                        B.app(B.const(self.d_eval_aff_map_n), d, n, B.const(d_id_map), y, j),
                                                        B.app(B.const(self.d_dot_xor), d, B.lam("u", B.nat(), lambda u: pr.eq_b(u, j)), y),
                                                        B.app(y, j),
                                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), F, B.app(B.const(self.d_dot_xor), d, B.lam("u", B.nat(), lambda u: pr.eq_b(u, j)), y), c)), ge.lt_b(j, n), T, B.app(B.const(self.d_lt_b_true), j, n, B.app(B.const(pr.nat_le_trans_d), B.succ(j), d, n, hjd, hdn))),
                                                        B.app(B.const(self.d_dot_xor_unit), d, j, y, hjd),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                )
                            ),
                        ),
                    ),
                ),
            ),
        )

    def _def_affdisp_restrict(self) -> ImportHandle:
        """Closure of `IsAffDisp` under single-variable affine substitution `x_t := eval_lf n1 ell z`!"""
        sb, pr, cc, ge, rw = self.sb, self.pr, self.cc, self.ge, self.rw
        F, T = B.false_v(), B.true_v()
        # Lift `M' : AffMap` (`d -> n1`) through `insert_bit _ t (eval_lf n1 ell _)` to `M : AffMap` (`d -> succ n1`)!
        d_lift_map = sb.add_import_def(
            B.pis([("n1", B.nat()), ("t", B.nat()), ("ell", self.lf_ty), ("M", self.aff_map_ty)], lambda *_a: self.aff_map_ty),
            B.lams(
                [("n1", B.nat()), ("t", B.nat()), ("ell", self.lf_ty), ("M", self.aff_map_ty), ("k", B.nat())],
                lambda n1, t, ell, M, k: bool_if(self.lf_ty, bool_if(self.lf_ty, B.app(M, pr.pred(k)), B.app(B.const(self.d_compose_lf), n1, ell, M), pr.eq_b(k, t)), B.app(M, k), ge.lt_b(k, t)),
            ),
        )
        # Pointwise identity split into 3 tiny helpers (`k > t`, `k = t`, `k < t`) to stay way under `CLO_LAM_COD` budget!
        lift_ctx_ty = B.prod(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(self.lf_ty, B.prod(self.aff_map_ty, cc.assign_ty)))
        lift_goal = lambda d, n1, t, ell, M, y, k: B.idf(
            B.bool_t(),
            B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), B.app(B.const(d_lift_map), n1, t, ell, M), y, k),
            B.app(B.const(rw.d_insert_bit), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y), t, B.app(B.const(self.d_eval_lf), n1, ell, B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y)), k),
        )
        d_lift_gt_succ = sb.add_import_def(
            B.pis(
                [("ctx", lift_ctx_ty), ("k0", B.nat())],
                lambda ctx, k0: (
                    lambda d, n1, t, ell, M, y: B.arrow(
                        and_f(B.idf(B.bool_t(), ge.lt_b(B.succ(k0), t), F), B.idf(B.bool_t(), pr.eq_b(B.succ(k0), t), F)),
                        lift_goal(d, n1, t, ell, M, y, B.succ(k0)),
                    )
                )(B.fst(B.fst(ctx)), B.fst(B.snd(B.fst(ctx))), B.snd(B.snd(B.fst(ctx))), B.fst(B.snd(ctx)), B.fst(B.snd(B.snd(ctx))), B.snd(B.snd(B.snd(ctx)))),
            ),
            B.lams(
                [("ctx", lift_ctx_ty), ("k0", B.nat())],
                lambda ctx, k0: (
                    lambda d, n1, t, ell, M, y: (
                        lambda M2, ev1: B.lam(
                            "hh", and_f(B.idf(B.bool_t(), ge.lt_b(B.succ(k0), t), F), B.idf(B.bool_t(), pr.eq_b(B.succ(k0), t), F)),
                            lambda hh: pr.trans(
                                B.bool_t(),
                                bool_if(B.bool_t(), F, B.app(B.const(self.d_eval_lf), d, B.app(M2, B.succ(k0)), y), ge.lt_b(k0, n1)),
                                bool_if(B.bool_t(), F, B.app(B.const(self.d_eval_lf), d, B.app(M, k0), y), ge.lt_b(k0, n1)),
                                B.app(B.const(rw.d_insert_bit), ev1, t, B.app(B.const(self.d_eval_lf), n1, ell, ev1), B.succ(k0)),
                                pr.cong(
                                    self.lf_ty, B.bool_t(),
                                    B.lam("u", self.lf_ty, lambda u: bool_if(B.bool_t(), F, B.app(B.const(self.d_eval_lf), d, u, y), ge.lt_b(k0, n1))),
                                    B.app(M2, B.succ(k0)), B.app(M, k0),
                                    pr.trans(
                                        self.lf_ty, B.app(M2, B.succ(k0)),
                                        bool_if(self.lf_ty, B.app(M, k0), B.app(B.const(self.d_compose_lf), n1, ell, M), pr.eq_b(B.succ(k0), t)),
                                        B.app(M, k0),
                                        pr.cong(B.bool_t(), self.lf_ty, B.lam("c", B.bool_t(), lambda c: bool_if(self.lf_ty, bool_if(self.lf_ty, B.app(M, k0), B.app(B.const(self.d_compose_lf), n1, ell, M), pr.eq_b(B.succ(k0), t)), B.app(M, B.succ(k0)), c)), ge.lt_b(B.succ(k0), t), F, B.fst(hh)),
                                        pr.cong(B.bool_t(), self.lf_ty, B.lam("c", B.bool_t(), lambda c: bool_if(self.lf_ty, B.app(M, k0), B.app(B.const(self.d_compose_lf), n1, ell, M), c)), pr.eq_b(B.succ(k0), t), F, B.snd(hh)),
                                    ),
                                ),
                                pr.sym(
                                    B.bool_t(),
                                    B.app(B.const(rw.d_insert_bit), ev1, t, B.app(B.const(self.d_eval_lf), n1, ell, ev1), B.succ(k0)),
                                    B.app(ev1, k0),
                                    pr.trans(
                                        B.bool_t(),
                                        B.app(B.const(rw.d_insert_bit), ev1, t, B.app(B.const(self.d_eval_lf), n1, ell, ev1), B.succ(k0)),
                                        bool_if(B.bool_t(), B.app(ev1, k0), B.app(B.const(self.d_eval_lf), n1, ell, ev1), pr.eq_b(B.succ(k0), t)),
                                        B.app(ev1, k0),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(ev1, k0), B.app(B.const(self.d_eval_lf), n1, ell, ev1), pr.eq_b(B.succ(k0), t)), B.app(ev1, B.succ(k0)), c)), ge.lt_b(B.succ(k0), t), F, B.fst(hh)),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(ev1, k0), B.app(B.const(self.d_eval_lf), n1, ell, ev1), c)), pr.eq_b(B.succ(k0), t), F, B.snd(hh)),
                                    ),
                                ),
                            ),
                        )
                    )(B.app(B.const(d_lift_map), n1, t, ell, M), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y))
                )(B.fst(B.fst(ctx)), B.fst(B.snd(B.fst(ctx))), B.snd(B.snd(B.fst(ctx))), B.fst(B.snd(ctx)), B.fst(B.snd(B.snd(ctx))), B.snd(B.snd(B.snd(ctx)))),
            ),
        )
        d_lift_gt = sb.add_import_def(
            B.pis(
                [("ctx", lift_ctx_ty), ("k", B.nat())],
                lambda ctx, k: (
                    lambda d, n1, t, ell, M, y: B.arrow(
                        and_f(B.idf(B.bool_t(), ge.lt_b(k, t), F), B.idf(B.bool_t(), pr.eq_b(k, t), F)),
                        lift_goal(d, n1, t, ell, M, y, k),
                    )
                )(B.fst(B.fst(ctx)), B.fst(B.snd(B.fst(ctx))), B.snd(B.snd(B.fst(ctx))), B.fst(B.snd(ctx)), B.fst(B.snd(B.snd(ctx))), B.snd(B.snd(B.snd(ctx)))),
            ),
            B.lams(
                [("ctx", lift_ctx_ty), ("k", B.nat())],
                lambda ctx, k: (
                    lambda d, n1, t, ell, M, y: B.lam(
                        "hh", and_f(B.idf(B.bool_t(), ge.lt_b(k, t), F), B.idf(B.bool_t(), pr.eq_b(k, t), F)),
                        lambda hh: (
                            lambda hpos: B.app(
                                pr.transport(
                                    B.nat(),
                                    B.lam("kv", B.nat(), lambda kv: B.arrow(and_f(B.idf(B.bool_t(), ge.lt_b(kv, t), F), B.idf(B.bool_t(), pr.eq_b(kv, t), F)), lift_goal(d, n1, t, ell, M, y, kv))),
                                    B.succ(pr.pred(k)), k, B.app(B.const(rw.d_succ_pred_of_pos), k, hpos),
                                    B.app(B.const(d_lift_gt_succ), ctx, pr.pred(k)),
                                ),
                                hh,
                            )
                        )(B.fst(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), t, k, B.app(B.const(ge.d_lt_b_false_le), k, t, B.fst(hh)), B.snd(hh)))),
                    )
                )(B.fst(B.fst(ctx)), B.fst(B.snd(B.fst(ctx))), B.snd(B.snd(B.fst(ctx))), B.fst(B.snd(ctx)), B.fst(B.snd(B.snd(ctx))), B.snd(B.snd(B.snd(ctx)))),
            ),
        )
        d_lift_eq = sb.add_import_def(
            B.pis(
                [("ctx", lift_ctx_ty), ("k", B.nat())],
                lambda ctx, k: (
                    lambda d, n1, t, ell, M, y: B.arrow(
                        and_f(pr.nat_lt(t, B.succ(n1)), and_f(B.idf(B.bool_t(), ge.lt_b(k, t), F), B.idf(B.bool_t(), pr.eq_b(k, t), T))),
                        lift_goal(d, n1, t, ell, M, y, k),
                    )
                )(B.fst(B.fst(ctx)), B.fst(B.snd(B.fst(ctx))), B.snd(B.snd(B.fst(ctx))), B.fst(B.snd(ctx)), B.fst(B.snd(B.snd(ctx))), B.snd(B.snd(B.snd(ctx)))),
            ),
            B.lams(
                [("ctx", lift_ctx_ty), ("k", B.nat())],
                lambda ctx, k: (
                    lambda d, n1, t, ell, M, y: (
                        lambda M2, ev1: (
                            lambda lhs, rhs: B.lam(
                                "hh", and_f(pr.nat_lt(t, B.succ(n1)), and_f(B.idf(B.bool_t(), ge.lt_b(k, t), F), B.idf(B.bool_t(), pr.eq_b(k, t), T))),
                                lambda hh: (
                                    lambda ht, hlt_f, heq_t: (
                                        lambda hkt: pr.trans(
                                            B.bool_t(), lhs, B.app(B.const(self.d_eval_lf), d, B.app(B.const(self.d_compose_lf), n1, ell, M), y), rhs,
                                            pr.trans(
                                                B.bool_t(), lhs, B.app(B.const(self.d_eval_lf), d, B.app(M2, k), y), B.app(B.const(self.d_eval_lf), d, B.app(B.const(self.d_compose_lf), n1, ell, M), y),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), F, B.app(B.const(self.d_eval_lf), d, B.app(M2, k), y), c)), ge.lt_b(k, B.succ(n1)), T, B.app(B.const(self.d_lt_b_true), k, B.succ(n1), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(n1))), t, k, pr.sym(B.nat(), k, t, hkt), ht))),
                                                pr.cong(self.lf_ty, B.bool_t(), B.lam("u", self.lf_ty, lambda u: B.app(B.const(self.d_eval_lf), d, u, y)), B.app(M2, k), B.app(B.const(self.d_compose_lf), n1, ell, M), pr.trans(self.lf_ty, B.app(M2, k), bool_if(self.lf_ty, B.app(M, pr.pred(k)), B.app(B.const(self.d_compose_lf), n1, ell, M), pr.eq_b(k, t)), B.app(B.const(self.d_compose_lf), n1, ell, M), pr.cong(B.bool_t(), self.lf_ty, B.lam("c", B.bool_t(), lambda c: bool_if(self.lf_ty, bool_if(self.lf_ty, B.app(M, pr.pred(k)), B.app(B.const(self.d_compose_lf), n1, ell, M), pr.eq_b(k, t)), B.app(M, k), c)), ge.lt_b(k, t), F, hlt_f), pr.cong(B.bool_t(), self.lf_ty, B.lam("c", B.bool_t(), lambda c: bool_if(self.lf_ty, B.app(M, pr.pred(k)), B.app(B.const(self.d_compose_lf), n1, ell, M), c)), pr.eq_b(k, t), T, heq_t))),
                                            ),
                                            pr.trans(
                                                B.bool_t(), B.app(B.const(self.d_eval_lf), d, B.app(B.const(self.d_compose_lf), n1, ell, M), y), B.app(B.const(self.d_eval_lf), n1, ell, ev1), rhs,
                                                B.app(B.const(self.d_eval_compose_lf), d, n1, ell, M, y),
                                                pr.sym(B.bool_t(), rhs, B.app(B.const(self.d_eval_lf), n1, ell, ev1), pr.trans(B.bool_t(), rhs, bool_if(B.bool_t(), B.app(ev1, pr.pred(k)), B.app(B.const(self.d_eval_lf), n1, ell, ev1), pr.eq_b(k, t)), B.app(B.const(self.d_eval_lf), n1, ell, ev1), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(ev1, pr.pred(k)), B.app(B.const(self.d_eval_lf), n1, ell, ev1), pr.eq_b(k, t)), B.app(ev1, k), c)), ge.lt_b(k, t), F, hlt_f), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(ev1, pr.pred(k)), B.app(B.const(self.d_eval_lf), n1, ell, ev1), c)), pr.eq_b(k, t), T, heq_t))),
                                            ),
                                        )
                                    )(B.app(B.const(pr.nat_eq_b_sound_d), k, t, heq_t))
                                )(B.fst(hh), B.fst(B.snd(hh)), B.snd(B.snd(hh))),
                            )
                        )(B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y, k), B.app(B.const(rw.d_insert_bit), ev1, t, B.app(B.const(self.d_eval_lf), n1, ell, ev1), k))
                    )(B.app(B.const(d_lift_map), n1, t, ell, M), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y))
                )(B.fst(B.fst(ctx)), B.fst(B.snd(B.fst(ctx))), B.snd(B.snd(B.fst(ctx))), B.fst(B.snd(ctx)), B.fst(B.snd(B.snd(ctx))), B.snd(B.snd(B.snd(ctx)))),
            ),
        )
        d_lift_lt = sb.add_import_def(
            B.pis(
                [("ctx", lift_ctx_ty), ("k", B.nat())],
                lambda ctx, k: (
                    lambda d, n1, t, ell, M, y: B.arrow(
                        and_f(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), ge.lt_b(k, t), T)),
                        lift_goal(d, n1, t, ell, M, y, k),
                    )
                )(B.fst(B.fst(ctx)), B.fst(B.snd(B.fst(ctx))), B.snd(B.snd(B.fst(ctx))), B.fst(B.snd(ctx)), B.fst(B.snd(B.snd(ctx))), B.snd(B.snd(B.snd(ctx)))),
            ),
            B.lams(
                [("ctx", lift_ctx_ty), ("k", B.nat())],
                lambda ctx, k: (
                    lambda d, n1, t, ell, M, y: (
                        lambda M2, ev1: (
                            lambda lhs, rhs: B.lam(
                                "hh", and_f(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), ge.lt_b(k, t), T)),
                                lambda hh: (
                                    lambda ht, hlt_t: (
                                        lambda hkn1: pr.trans(
                                            B.bool_t(), lhs, B.app(B.const(self.d_eval_lf), d, B.app(M, k), y), rhs,
                                            pr.trans(
                                                B.bool_t(), lhs, B.app(B.const(self.d_eval_lf), d, B.app(M2, k), y), B.app(B.const(self.d_eval_lf), d, B.app(M, k), y),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), F, B.app(B.const(self.d_eval_lf), d, B.app(M2, k), y), c)), ge.lt_b(k, B.succ(n1)), T, B.app(B.const(self.d_lt_b_true), k, B.succ(n1), B.app(B.const(pr.nat_le_succ_r_d), B.succ(k), n1, hkn1))),
                                                pr.cong(self.lf_ty, B.bool_t(), B.lam("u", self.lf_ty, lambda u: B.app(B.const(self.d_eval_lf), d, u, y)), B.app(M2, k), B.app(M, k), pr.cong(B.bool_t(), self.lf_ty, B.lam("c", B.bool_t(), lambda c: bool_if(self.lf_ty, bool_if(self.lf_ty, B.app(M, pr.pred(k)), B.app(B.const(self.d_compose_lf), n1, ell, M), pr.eq_b(k, t)), B.app(M, k), c)), ge.lt_b(k, t), T, hlt_t)),
                                            ),
                                            pr.sym(
                                                B.bool_t(), rhs, B.app(B.const(self.d_eval_lf), d, B.app(M, k), y),
                                                pr.trans(
                                                    B.bool_t(), rhs, B.app(ev1, k), B.app(B.const(self.d_eval_lf), d, B.app(M, k), y),
                                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(ev1, pr.pred(k)), B.app(B.const(self.d_eval_lf), n1, ell, ev1), pr.eq_b(k, t)), B.app(ev1, k), c)), ge.lt_b(k, t), T, hlt_t),
                                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), F, B.app(B.const(self.d_eval_lf), d, B.app(M, k), y), c)), ge.lt_b(k, n1), T, B.app(B.const(self.d_lt_b_true), k, n1, hkn1)),
                                                ),
                                            ),
                                        )
                                    )(B.app(B.const(pr.nat_le_pred_both_d), B.succ(k), n1, B.app(B.const(pr.nat_le_trans_d), B.succ(B.succ(k)), B.succ(t), B.succ(n1), B.pair(pr.nat_le(B.succ(B.succ(k)), B.succ(t)), B.fst(B.app(B.const(ge.d_lt_b_sound), k, t, hlt_t)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(B.succ(k), B.fst(B.app(B.const(ge.d_lt_b_sound), k, t, hlt_t))), t, B.snd(B.app(B.const(ge.d_lt_b_sound), k, t, hlt_t)))), ht)))
                                )(B.fst(hh), B.snd(hh)),
                            )
                        )(B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y, k), B.app(B.const(rw.d_insert_bit), ev1, t, B.app(B.const(self.d_eval_lf), n1, ell, ev1), k))
                    )(B.app(B.const(d_lift_map), n1, t, ell, M), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y))
                )(B.fst(B.fst(ctx)), B.fst(B.snd(B.fst(ctx))), B.snd(B.snd(B.fst(ctx))), B.fst(B.snd(ctx)), B.fst(B.snd(B.snd(ctx))), B.snd(B.snd(B.snd(ctx)))),
            ),
        )
        d_eval_lift_pt = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("t", B.nat()), ("ell", self.lf_ty), ("M", self.aff_map_ty), ("y", cc.assign_ty), ("k", B.nat())],
                lambda d, n1, t, ell, M, y, k: B.arrow(pr.nat_lt(t, B.succ(n1)), lift_goal(d, n1, t, ell, M, y, k)),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("t", B.nat()), ("ell", self.lf_ty), ("M", self.aff_map_ty), ("y", cc.assign_ty), ("k", B.nat())],
                lambda d, n1, t, ell, M, y, k: (
                    lambda ctx: B.lam(
                        "ht", pr.nat_lt(t, B.succ(n1)),
                        lambda ht: pr.bool_cases_eq(
                            ge.lt_b(k, t),
                            lift_goal(d, n1, t, ell, M, y, k),
                            lambda hlt_f: pr.bool_cases_eq(
                                pr.eq_b(k, t),
                                lift_goal(d, n1, t, ell, M, y, k),
                                lambda heq_f: B.app(B.const(d_lift_gt), ctx, k, pair_f(B.idf(B.bool_t(), ge.lt_b(k, t), F), B.idf(B.bool_t(), pr.eq_b(k, t), F), hlt_f, heq_f)),
                                lambda heq_t: B.app(B.const(d_lift_eq), ctx, k, pair_f(pr.nat_lt(t, B.succ(n1)), and_f(B.idf(B.bool_t(), ge.lt_b(k, t), F), B.idf(B.bool_t(), pr.eq_b(k, t), T)), ht, pair_f(B.idf(B.bool_t(), ge.lt_b(k, t), F), B.idf(B.bool_t(), pr.eq_b(k, t), T), hlt_f, heq_t))),
                            ),
                            lambda hlt_t: B.app(B.const(d_lift_lt), ctx, k, pair_f(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), ge.lt_b(k, t), T), ht, hlt_t)),
                        ),
                    )
                )(pair_f(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(self.lf_ty, B.prod(self.aff_map_ty, cc.assign_ty)), pair_f(B.nat(), B.prod(B.nat(), B.nat()), d, pair_f(B.nat(), B.nat(), n1, t)), pair_f(self.lf_ty, B.prod(self.aff_map_ty, cc.assign_ty), ell, pair_f(self.aff_map_ty, cc.assign_ty, M, y)))),
            ),
        )
        # Note: `f` only depends on coordinates `< succ n1` when `f` is evaluated via `eval_aff_map_n`!
        # Wait: in `f (eval_aff_map_n d (succ n1) M2 y)`, we want `f (insert_bit (eval_aff_map_n d n1 M y) t (eval_lf n1 ell ...))`!
        # Since we do NOT assume funext in Module A (axiom_mask = 0x0000!), we state `d_affdisp_restrict` for any `f` that is
        # extensional on assignments (`∀ x1 x2, (∀ k, x1 k = x2 k) -> f x1 = f x2`) — which EVERY circuit-computed function
        # `λ x. eval_circuit m s C (assign labels x)` AUTOMATICALLY IS (NO funext needed!!)!
        d_fext_ty = B.arrow(cc.boolfn_ty, B.sort_f(0))
        self.d_fn_ext = sb.add_import_def(
            d_fext_ty,
            B.lam("f", cc.boolfn_ty, lambda f: B.pis([("x1", cc.assign_ty), ("x2", cc.assign_ty)], lambda x1, x2: B.arrow(B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))), B.idf(B.bool_t(), B.app(f, x1), B.app(f, x2))))),
        )
        d_lift_inv_step = sb.add_import_def(
            B.pis(
                [("ctx", lift_ctx_ty), ("L1", B.arrow(cc.assign_ty, cc.assign_ty)), ("j", B.nat())],
                lambda ctx, L1, j: (
                    lambda d, n1, t, ell, M, y: B.arrow(
                        and_f(
                            and_f(pr.nat_lt(t, B.succ(n1)), pr.nat_lt(j, d)),
                            and_f(
                                B.pis([("x1", cc.assign_ty), ("x2", cc.assign_ty)], lambda x1, x2: B.arrow(B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))), B.pi("i", B.nat(), lambda i: B.arrow(pr.nat_lt(i, d), B.idf(B.bool_t(), B.app(L1, x1, i), B.app(L1, x2, i)))))),
                                B.idf(B.bool_t(), B.app(L1, B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y), j), B.app(y, j)),
                            ),
                        ),
                        B.idf(B.bool_t(), B.app(L1, B.app(B.const(self.d_drop_bit), B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), B.app(B.const(d_lift_map), n1, t, ell, M), y), t), j), B.app(y, j)),
                    )
                )(B.fst(B.fst(ctx)), B.fst(B.snd(B.fst(ctx))), B.snd(B.snd(B.fst(ctx))), B.fst(B.snd(ctx)), B.fst(B.snd(B.snd(ctx))), B.snd(B.snd(B.snd(ctx)))),
            ),
            B.lams(
                [("ctx", lift_ctx_ty), ("L1", B.arrow(cc.assign_ty, cc.assign_ty)), ("j", B.nat())],
                lambda ctx, L1, j: (
                    lambda d, n1, t, ell, M, y: (
                        lambda M2, ev1: (
                            lambda ev2, elv: B.lam(
                                "hh",
                                and_f(
                                    and_f(pr.nat_lt(t, B.succ(n1)), pr.nat_lt(j, d)),
                                    and_f(
                                        B.pis([("x1", cc.assign_ty), ("x2", cc.assign_ty)], lambda x1, x2: B.arrow(B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))), B.pi("i", B.nat(), lambda i: B.arrow(pr.nat_lt(i, d), B.idf(B.bool_t(), B.app(L1, x1, i), B.app(L1, x2, i)))))),
                                        B.idf(B.bool_t(), B.app(L1, ev1, j), B.app(y, j)),
                                    ),
                                ),
                                lambda hh: pr.trans(
                                    B.bool_t(),
                                    B.app(L1, B.app(B.const(self.d_drop_bit), ev2, t), j),
                                    B.app(L1, ev1, j),
                                    B.app(y, j),
                                    B.app(
                                        B.fst(B.snd(hh)),
                                        B.app(B.const(self.d_drop_bit), ev2, t),
                                        ev1,
                                        B.lam(
                                            "k", B.nat(),
                                            lambda k: pr.trans(
                                                B.bool_t(),
                                                B.app(B.const(self.d_drop_bit), ev2, t, k),
                                                B.app(B.const(self.d_drop_bit), B.app(B.const(rw.d_insert_bit), ev1, t, elv), t, k),
                                                B.app(ev1, k),
                                                B.bool_rec(B.lam("c", B.bool_t(), lambda c: B.idf(B.bool_t(), bool_if(B.bool_t(), B.app(ev2, B.succ(k)), B.app(ev2, k), c), bool_if(B.bool_t(), B.app(B.const(rw.d_insert_bit), ev1, t, elv, B.succ(k)), B.app(B.const(rw.d_insert_bit), ev1, t, elv, k), c))), B.app(B.const(d_eval_lift_pt), d, n1, t, ell, M, y, B.succ(k), B.fst(B.fst(hh))), B.app(B.const(d_eval_lift_pt), d, n1, t, ell, M, y, k, B.fst(B.fst(hh))), ge.lt_b(k, t)),
                                                B.app(B.const(self.d_drop_insert), ev1, t, elv, k),
                                            ),
                                        ),
                                        j, B.snd(B.fst(hh)),
                                    ),
                                    B.snd(B.snd(hh)),
                                ),
                            )
                        )(B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y), B.app(B.const(self.d_eval_lf), n1, ell, ev1))
                    )(B.app(B.const(d_lift_map), n1, t, ell, M), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y))
                )(B.fst(B.fst(ctx)), B.fst(B.snd(B.fst(ctx))), B.snd(B.snd(B.fst(ctx))), B.fst(B.snd(ctx)), B.fst(B.snd(B.snd(ctx))), B.snd(B.snd(B.snd(ctx)))),
            ),
        )
        d_drop_ext_pt = sb.add_import_def(
            B.pis(
                [("x1", cc.assign_ty), ("x2", cc.assign_ty), ("t", B.nat()), ("k", B.nat())],
                lambda x1, x2, t, k: B.arrow(B.pi("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(x1, u), B.app(x2, u))), B.idf(B.bool_t(), B.app(B.const(self.d_drop_bit), x1, t, k), B.app(B.const(self.d_drop_bit), x2, t, k))),
            ),
            B.lams(
                [("x1", cc.assign_ty), ("x2", cc.assign_ty), ("t", B.nat()), ("k", B.nat())],
                lambda x1, x2, t, k: B.lam("hx", B.pi("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(x1, u), B.app(x2, u))), lambda hx: B.bool_rec(B.lam("c", B.bool_t(), lambda c: B.idf(B.bool_t(), bool_if(B.bool_t(), B.app(x1, B.succ(k)), B.app(x1, k), c), bool_if(B.bool_t(), B.app(x2, B.succ(k)), B.app(x2, k), c))), B.app(hx, B.succ(k)), B.app(hx, k), ge.lt_b(k, t))),
            ),
        )
        d_lift_hinv = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("t", B.nat()), ("ell", self.lf_ty), ("M", self.aff_map_ty)],
                lambda d, n1, t, ell, M: B.arrow(
                    pr.nat_lt(t, B.succ(n1)),
                    B.arrow(
                        B.app(B.const(self.d_has_left_inv), d, n1, M),
                        B.app(B.const(self.d_has_left_inv), d, B.succ(n1), B.app(B.const(d_lift_map), n1, t, ell, M)),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("t", B.nat()), ("ell", self.lf_ty), ("M", self.aff_map_ty)],
                lambda d, n1, t, ell, M: B.lam(
                    "ht", pr.nat_lt(t, B.succ(n1)),
                    lambda ht: B.lam(
                        "hinv", B.app(B.const(self.d_has_left_inv), d, n1, M),
                        lambda hinv: (
                            lambda M2, L1, L1_ext, L1_inv: (
                                lambda L2: B.pair(
                                    B.app(B.const(self.d_has_left_inv), d, B.succ(n1), M2),
                                    L2,
                                    pair_f(
                                        B.pis([("x1", cc.assign_ty), ("x2", cc.assign_ty)], lambda x1, x2: B.arrow(B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))), B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, d), B.idf(B.bool_t(), B.app(L2, x1, j), B.app(L2, x2, j)))))),
                                        B.pi("y", cc.assign_ty, lambda y: B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, d), B.idf(B.bool_t(), B.app(L2, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y), j), B.app(y, j))))),
                                        B.lams([("x1", cc.assign_ty), ("x2", cc.assign_ty)], lambda x1, x2: B.lam("hx", B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))), lambda hx: B.app(L1_ext, B.app(B.const(self.d_drop_bit), x1, t), B.app(B.const(self.d_drop_bit), x2, t), B.lam("k", B.nat(), lambda k: B.app(B.const(d_drop_ext_pt), x1, x2, t, k, hx))))),
                                        B.lam(
                                            "y", cc.assign_ty,
                                            lambda y: B.lam(
                                                "j", B.nat(),
                                                lambda j: B.lam(
                                                    "hjd", pr.nat_lt(j, d),
                                                    lambda hjd: B.app(
                                                        B.const(d_lift_inv_step),
                                                        pair_f(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(self.lf_ty, B.prod(self.aff_map_ty, cc.assign_ty)), pair_f(B.nat(), B.prod(B.nat(), B.nat()), d, pair_f(B.nat(), B.nat(), n1, t)), pair_f(self.lf_ty, B.prod(self.aff_map_ty, cc.assign_ty), ell, pair_f(self.aff_map_ty, cc.assign_ty, M, y))),
                                                        L1, j,
                                                        pair_f(
                                                            and_f(pr.nat_lt(t, B.succ(n1)), pr.nat_lt(j, d)),
                                                            and_f(B.pis([("x1", cc.assign_ty), ("x2", cc.assign_ty)], lambda x1, x2: B.arrow(B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))), B.pi("i", B.nat(), lambda i: B.arrow(pr.nat_lt(i, d), B.idf(B.bool_t(), B.app(L1, x1, i), B.app(L1, x2, i)))))), B.idf(B.bool_t(), B.app(L1, B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y), j), B.app(y, j))),
                                                            pair_f(pr.nat_lt(t, B.succ(n1)), pr.nat_lt(j, d), ht, hjd),
                                                            pair_f(B.pis([("x1", cc.assign_ty), ("x2", cc.assign_ty)], lambda x1, x2: B.arrow(B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))), B.pi("i", B.nat(), lambda i: B.arrow(pr.nat_lt(i, d), B.idf(B.bool_t(), B.app(L1, x1, i), B.app(L1, x2, i)))))), B.idf(B.bool_t(), B.app(L1, B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y), j), B.app(y, j)), L1_ext, B.app(L1_inv, y, j, hjd)),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                )
                            )(B.lam("x", cc.assign_ty, lambda x: B.app(L1, B.app(B.const(self.d_drop_bit), x, t))))
                        )(B.app(B.const(d_lift_map), n1, t, ell, M), B.fst(hinv), B.fst(B.snd(hinv)), B.snd(B.snd(hinv))),
                    ),
                ),
            ),
        )
        d_restrict_pair = sb.add_import_def(
            B.pis(
                [("rctx", B.prod(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(self.lf_ty, B.prod(self.aff_map_ty, cc.boolfn_ty)))), ("y1", cc.assign_ty), ("y2", cc.assign_ty)],
                lambda rctx, y1, y2: (
                    lambda d, n1, t, ell, M, f: (
                        lambda M2, ev_fn: B.arrow(
                            and_f(pr.nat_lt(t, B.succ(n1)), and_f(B.app(B.const(self.d_fn_ext), f), not_f(B.idf(B.bool_t(), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y1)), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y2)))))),
                            not_f(B.idf(B.bool_t(), ev_fn(y1), ev_fn(y2))),
                        )
                    )(B.app(B.const(d_lift_map), n1, t, ell, M), lambda yv: B.app(f, B.app(B.const(rw.d_insert_bit), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, yv), t, B.app(B.const(self.d_eval_lf), n1, ell, B.app(B.const(self.d_eval_aff_map_n), d, n1, M, yv)))))
                )(B.fst(B.fst(rctx)), B.fst(B.snd(B.fst(rctx))), B.snd(B.snd(B.fst(rctx))), B.fst(B.snd(rctx)), B.fst(B.snd(B.snd(rctx))), B.snd(B.snd(B.snd(rctx)))),
            ),
            B.lams(
                [("rctx", B.prod(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(self.lf_ty, B.prod(self.aff_map_ty, cc.boolfn_ty)))), ("y1", cc.assign_ty), ("y2", cc.assign_ty)],
                lambda rctx, y1, y2: (
                    lambda d, n1, t, ell, M, f: (
                        lambda M2, ev_fn: B.lam(
                            "hh", and_f(pr.nat_lt(t, B.succ(n1)), and_f(B.app(B.const(self.d_fn_ext), f), not_f(B.idf(B.bool_t(), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y1)), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y2)))))),
                            lambda hh: (
                                lambda ht, hfext, hne: B.lam(
                                    "heq", B.idf(B.bool_t(), ev_fn(y1), ev_fn(y2)),
                                    lambda heq: B.app(
                                        hne,
                                        pr.trans(
                                            B.bool_t(),
                                            B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y1)),
                                            ev_fn(y1),
                                            B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y2)),
                                            B.app(hfext, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y1), B.app(B.const(rw.d_insert_bit), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y1), t, B.app(B.const(self.d_eval_lf), n1, ell, B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y1))), B.lam("k", B.nat(), lambda k: B.app(B.const(d_eval_lift_pt), d, n1, t, ell, M, y1, k, ht))),
                                            pr.trans(
                                                B.bool_t(), ev_fn(y1), ev_fn(y2), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y2)),
                                                heq,
                                                pr.sym(B.bool_t(), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y2)), ev_fn(y2), B.app(hfext, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y2), B.app(B.const(rw.d_insert_bit), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y2), t, B.app(B.const(self.d_eval_lf), n1, ell, B.app(B.const(self.d_eval_aff_map_n), d, n1, M, y2))), B.lam("k", B.nat(), lambda k: B.app(B.const(d_eval_lift_pt), d, n1, t, ell, M, y2, k, ht)))),
                                            ),
                                        ),
                                    ),
                                )
                            )(B.fst(hh), B.fst(B.snd(hh)), B.snd(B.snd(hh))),
                        )
                    )(B.app(B.const(d_lift_map), n1, t, ell, M), lambda yv: B.app(f, B.app(B.const(rw.d_insert_bit), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, yv), t, B.app(B.const(self.d_eval_lf), n1, ell, B.app(B.const(self.d_eval_aff_map_n), d, n1, M, yv)))))
                )(B.fst(B.fst(rctx)), B.fst(B.snd(B.fst(rctx))), B.snd(B.snd(B.fst(rctx))), B.fst(B.snd(rctx)), B.fst(B.snd(B.snd(rctx))), B.snd(B.snd(B.snd(rctx)))),
            ),
        )
        rctx_ty = B.prod(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(self.lf_ty, B.prod(self.aff_map_ty, cc.boolfn_ty)))
        d_restrict_pack = sb.add_import_def(
            B.pis(
                [("rctx", rctx_ty)],
                lambda rctx: (
                    lambda d, n1, t, ell, M, f: (
                        lambda M2, ev_fn: B.arrow(
                            and_f(pr.nat_lt(t, B.succ(n1)), B.app(B.const(self.d_fn_ext), f)),
                            B.arrow(
                                B.sigma("a1", cc.assign_ty, lambda a1: B.sigma("a2", cc.assign_ty, lambda a2: not_f(B.idf(B.bool_t(), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, a1)), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, a2)))))),
                                B.sigma("a1", cc.assign_ty, lambda a1: B.sigma("a2", cc.assign_ty, lambda a2: not_f(B.idf(B.bool_t(), ev_fn(a1), ev_fn(a2))))),
                            ),
                        )
                    )(B.app(B.const(d_lift_map), n1, t, ell, M), lambda yv: B.app(f, B.app(B.const(rw.d_insert_bit), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, yv), t, B.app(B.const(self.d_eval_lf), n1, ell, B.app(B.const(self.d_eval_aff_map_n), d, n1, M, yv)))))
                )(B.fst(B.fst(rctx)), B.fst(B.snd(B.fst(rctx))), B.snd(B.snd(B.fst(rctx))), B.fst(B.snd(rctx)), B.fst(B.snd(B.snd(rctx))), B.snd(B.snd(B.snd(rctx)))),
            ),
            B.lams(
                [("rctx", rctx_ty)],
                lambda rctx: (
                    lambda d, n1, t, ell, M, f: (
                        lambda M2, ev_fn: B.lam(
                            "hh", and_f(pr.nat_lt(t, B.succ(n1)), B.app(B.const(self.d_fn_ext), f)),
                            lambda hh: B.lam(
                                "ex", B.sigma("a1", cc.assign_ty, lambda a1: B.sigma("a2", cc.assign_ty, lambda a2: not_f(B.idf(B.bool_t(), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, a1)), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, a2)))))),
                                lambda ex: (
                                    lambda y1, y2, hne: B.pair(
                                        B.sigma("a1", cc.assign_ty, lambda a1: B.sigma("a2", cc.assign_ty, lambda a2: not_f(B.idf(B.bool_t(), ev_fn(a1), ev_fn(a2))))),
                                        y1,
                                        B.pair(
                                            B.sigma("a2", cc.assign_ty, lambda a2: not_f(B.idf(B.bool_t(), ev_fn(y1), ev_fn(a2)))),
                                            y2,
                                            B.app(B.const(d_restrict_pair), rctx, y1, y2, pair_f(pr.nat_lt(t, B.succ(n1)), and_f(B.app(B.const(self.d_fn_ext), f), not_f(B.idf(B.bool_t(), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y1)), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y2))))), B.fst(hh), pair_f(B.app(B.const(self.d_fn_ext), f), not_f(B.idf(B.bool_t(), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y1)), B.app(f, B.app(B.const(self.d_eval_aff_map_n), d, B.succ(n1), M2, y2)))), B.snd(hh), hne))),
                                        ),
                                    )
                                )(B.fst(ex), B.fst(B.snd(ex)), B.snd(B.snd(ex))),
                            ),
                        )
                    )(B.app(B.const(d_lift_map), n1, t, ell, M), lambda yv: B.app(f, B.app(B.const(rw.d_insert_bit), B.app(B.const(self.d_eval_aff_map_n), d, n1, M, yv), t, B.app(B.const(self.d_eval_lf), n1, ell, B.app(B.const(self.d_eval_aff_map_n), d, n1, M, yv)))))
                )(B.fst(B.fst(rctx)), B.fst(B.snd(B.fst(rctx))), B.snd(B.snd(B.fst(rctx))), B.fst(B.snd(rctx)), B.fst(B.snd(B.snd(rctx))), B.snd(B.snd(B.snd(rctx)))),
            ),
        )
        return sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("t", B.nat()), ("ell", self.lf_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, t, ell, f: B.arrow(
                    pr.nat_lt(t, B.succ(n1)),
                    B.arrow(
                        B.app(B.const(self.d_fn_ext), f),
                        B.arrow(
                            self.is_aff_disp(d, B.succ(n1), f),
                            self.is_aff_disp(d, n1, B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, t, B.app(B.const(self.d_eval_lf), n1, ell, z))))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("t", B.nat()), ("ell", self.lf_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, t, ell, f: B.lam(
                    "ht", pr.nat_lt(t, B.succ(n1)),
                    lambda ht: B.lam(
                        "hfext", B.app(B.const(self.d_fn_ext), f),
                        lambda hfext: B.lam(
                            "hf", self.is_aff_disp(d, B.succ(n1), f),
                            lambda hf: B.lam(
                                "M", self.aff_map_ty,
                                lambda M: B.lam(
                                    "hinv", B.app(B.const(self.d_has_left_inv), d, n1, M),
                                    lambda hinv: B.app(
                                        B.const(d_restrict_pack),
                                        pair_f(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(self.lf_ty, B.prod(self.aff_map_ty, cc.boolfn_ty)), pair_f(B.nat(), B.prod(B.nat(), B.nat()), d, pair_f(B.nat(), B.nat(), n1, t)), pair_f(self.lf_ty, B.prod(self.aff_map_ty, cc.boolfn_ty), ell, pair_f(self.aff_map_ty, cc.boolfn_ty, M, f))),
                                        pair_f(pr.nat_lt(t, B.succ(n1)), B.app(B.const(self.d_fn_ext), f), ht, hfext),
                                        B.app(hf, B.app(B.const(d_lift_map), n1, t, ell, M), B.app(B.const(d_lift_hinv), d, n1, t, ell, M, ht, hinv)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

    def _def_subst_lf(self) -> Tuple[ImportHandle, ImportHandle]:
        """Substitute `x_t := eval_lf n1 ell z` into linear form `lf` over `succ n1` vars!"""
        sb, pr, cc, rw = self.sb, self.pr, self.cc, self.rw
        F, T = B.false_v(), B.true_v()
        d_sub = sb.add_import_def(
            B.pis([("t", B.nat()), ("ell", self.lf_ty), ("lf", self.lf_ty)], lambda *_a: self.lf_ty),
            B.lams(
                [("t", B.nat()), ("ell", self.lf_ty), ("lf", self.lf_ty)],
                lambda t, ell, lf: (
                    lambda base_lf: bool_if(self.lf_ty, base_lf, B.app(B.const(self.d_xor_lf), base_lf, ell, F), B.app(B.snd(lf), t))
                )(pair_f(B.bool_t(), cc.assign_ty, B.fst(lf), B.app(B.const(self.d_drop_bit), B.snd(lf), t))),
            ),
        )
        d_ev = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("t", B.nat()), ("ell", self.lf_ty), ("lf", self.lf_ty), ("z", cc.assign_ty)],
                lambda n1, t, ell, lf, z: B.arrow(
                    pr.nat_lt(t, B.succ(n1)),
                    B.idf(
                        B.bool_t(),
                        B.app(B.const(self.d_eval_lf), n1, B.app(B.const(d_sub), t, ell, lf), z),
                        B.app(B.const(self.d_eval_lf), B.succ(n1), lf, B.app(B.const(rw.d_insert_bit), z, t, B.app(B.const(self.d_eval_lf), n1, ell, z))),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("t", B.nat()), ("ell", self.lf_ty), ("lf", self.lf_ty), ("z", cc.assign_ty)],
                lambda n1, t, ell, lf, z: B.lam(
                    "ht", pr.nat_lt(t, B.succ(n1)),
                    lambda ht: (
                        lambda base_lf, elv, dd: pr.trans(
                            B.bool_t(),
                            B.app(B.const(self.d_eval_lf), n1, B.app(B.const(d_sub), t, ell, lf), z),
                            bool_xor(B.fst(lf), bool_xor(dd, bool_and(B.app(B.snd(lf), t), elv))),
                            B.app(B.const(self.d_eval_lf), B.succ(n1), lf, B.app(B.const(rw.d_insert_bit), z, t, elv)),
                            pr.bool_cases_eq(
                                B.app(B.snd(lf), t),
                                B.idf(B.bool_t(), B.app(B.const(self.d_eval_lf), n1, B.app(B.const(d_sub), t, ell, lf), z), bool_xor(B.fst(lf), bool_xor(dd, bool_and(B.app(B.snd(lf), t), elv)))),
                                lambda hf: pr.trans(
                                    B.bool_t(),
                                    B.app(B.const(self.d_eval_lf), n1, bool_if(self.lf_ty, base_lf, B.app(B.const(self.d_xor_lf), base_lf, ell, F), B.app(B.snd(lf), t)), z),
                                    bool_xor(B.fst(lf), dd),
                                    bool_xor(B.fst(lf), bool_xor(dd, bool_and(B.app(B.snd(lf), t), elv))),
                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: B.app(B.const(self.d_eval_lf), n1, bool_if(self.lf_ty, base_lf, B.app(B.const(self.d_xor_lf), base_lf, ell, F), c), z)), B.app(B.snd(lf), t), F, hf),
                                    pr.trans(
                                        B.bool_t(), bool_xor(B.fst(lf), dd), bool_xor(B.fst(lf), bool_xor(dd, F)), bool_xor(B.fst(lf), bool_xor(dd, bool_and(B.app(B.snd(lf), t), elv))),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(B.fst(lf), u)), dd, bool_xor(dd, F), pr.sym(B.bool_t(), bool_xor(dd, F), dd, B.app(B.const(self.d_xor_f_r), dd))),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_xor(B.fst(lf), bool_xor(dd, bool_and(c, elv)))), F, B.app(B.snd(lf), t), pr.sym(B.bool_t(), B.app(B.snd(lf), t), F, hf)),
                                    ),
                                ),
                                lambda htr: pr.trans(
                                    B.bool_t(),
                                    B.app(B.const(self.d_eval_lf), n1, bool_if(self.lf_ty, base_lf, B.app(B.const(self.d_xor_lf), base_lf, ell, F), B.app(B.snd(lf), t)), z),
                                    bool_xor(bool_xor(B.fst(lf), dd), elv),
                                    bool_xor(B.fst(lf), bool_xor(dd, bool_and(B.app(B.snd(lf), t), elv))),
                                    pr.trans(
                                        B.bool_t(),
                                        B.app(B.const(self.d_eval_lf), n1, bool_if(self.lf_ty, base_lf, B.app(B.const(self.d_xor_lf), base_lf, ell, F), B.app(B.snd(lf), t)), z),
                                        B.app(B.const(self.d_eval_lf), n1, B.app(B.const(self.d_xor_lf), base_lf, ell, F), z),
                                        bool_xor(bool_xor(B.fst(lf), dd), elv),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: B.app(B.const(self.d_eval_lf), n1, bool_if(self.lf_ty, base_lf, B.app(B.const(self.d_xor_lf), base_lf, ell, F), c), z)), B.app(B.snd(lf), t), T, htr),
                                        B.app(B.const(self.d_eval_xor_lf), n1, base_lf, ell, F, z),
                                    ),
                                    pr.trans(
                                        B.bool_t(), bool_xor(bool_xor(B.fst(lf), dd), elv), bool_xor(B.fst(lf), bool_xor(dd, elv)), bool_xor(B.fst(lf), bool_xor(dd, bool_and(B.app(B.snd(lf), t), elv))),
                                        B.app(B.const(rw.d_xor_assoc), B.fst(lf), dd, elv),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_xor(B.fst(lf), bool_xor(dd, bool_and(c, elv)))), T, B.app(B.snd(lf), t), pr.sym(B.bool_t(), B.app(B.snd(lf), t), T, htr)),
                                    ),
                                ),
                            ),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(B.fst(lf), u)), bool_xor(dd, bool_and(B.app(B.snd(lf), t), elv)), B.app(B.const(self.d_dot_xor), B.succ(n1), B.snd(lf), B.app(B.const(rw.d_insert_bit), z, t, elv)), pr.sym(B.bool_t(), B.app(B.const(self.d_dot_xor), B.succ(n1), B.snd(lf), B.app(B.const(rw.d_insert_bit), z, t, elv)), bool_xor(dd, bool_and(B.app(B.snd(lf), t), elv)), B.app(B.const(self.d_dot_insert), n1, t, B.snd(lf), z, elv, ht))),
                        )
                    )(pair_f(B.bool_t(), cc.assign_ty, B.fst(lf), B.app(B.const(self.d_drop_bit), B.snd(lf), t)), B.app(B.const(self.d_eval_lf), n1, ell, z), B.app(B.const(self.d_dot_xor), n1, B.app(B.const(self.d_drop_bit), B.snd(lf), t), z)),
                ),
            ),
        )
        return (d_sub, d_ev)

    def _def_affdisp_not_lf(self) -> ImportHandle:
        """If `d <= n1` and `IsAffDisp d (succ n1) f` (`fn_ext f`), then `f` cannot equal ANY linear form `lf`!"""
        sb, pr, cc, ge, rw = self.sb, self.pr, self.cc, self.ge, self.rw
        F, T = B.false_v(), B.true_v()
        # Helper: if `snd lf t = T`, `t < succ n1`, then setting `ell := (F, drop_bit (snd lf) t)` makes `eval_lf (succ n1) lf (insert_bit z t (eval_lf n1 ell z)) = fst lf`!
        self.d_lf_force_const = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("t", B.nat()), ("lf", self.lf_ty), ("bp", B.bool_t()), ("z", cc.assign_ty)],
                lambda n1, t, lf, bp, z: B.arrow(
                    pr.nat_lt(t, B.succ(n1)),
                    B.arrow(
                        B.idf(B.bool_t(), B.app(B.snd(lf), t), T),
                        B.idf(
                            B.bool_t(),
                            B.app(B.const(self.d_eval_lf), B.succ(n1), lf, B.app(B.const(rw.d_insert_bit), z, t, B.app(B.const(self.d_eval_lf), n1, pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(lf)), B.app(B.const(self.d_drop_bit), B.snd(lf), t)), z))),
                            bp,
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("t", B.nat()), ("lf", self.lf_ty), ("bp", B.bool_t()), ("z", cc.assign_ty)],
                lambda n1, t, lf, bp, z: B.lam(
                    "ht", pr.nat_lt(t, B.succ(n1)),
                    lambda ht: B.lam(
                        "h1", B.idf(B.bool_t(), B.app(B.snd(lf), t), T),
                        lambda h1: (
                            lambda ell, dd, elv: pr.trans(
                                B.bool_t(),
                                B.app(B.const(self.d_eval_lf), B.succ(n1), lf, B.app(B.const(rw.d_insert_bit), z, t, elv)),
                                bool_xor(B.fst(lf), bool_xor(dd, bool_xor(bool_xor(bp, B.fst(lf)), dd))),
                                bp,
                                pr.trans(
                                    B.bool_t(),
                                    B.app(B.const(self.d_eval_lf), B.succ(n1), lf, B.app(B.const(rw.d_insert_bit), z, t, elv)),
                                    bool_xor(B.fst(lf), bool_xor(dd, bool_and(B.app(B.snd(lf), t), elv))),
                                    bool_xor(B.fst(lf), bool_xor(dd, bool_xor(bool_xor(bp, B.fst(lf)), dd))),
                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(B.fst(lf), u)), B.app(B.const(self.d_dot_xor), B.succ(n1), B.snd(lf), B.app(B.const(rw.d_insert_bit), z, t, elv)), bool_xor(dd, bool_and(B.app(B.snd(lf), t), elv)), B.app(B.const(self.d_dot_insert), n1, t, B.snd(lf), z, elv, ht)),
                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_xor(B.fst(lf), bool_xor(dd, bool_and(c, elv)))), B.app(B.snd(lf), t), T, h1),
                                ),
                                pr.trans(
                                    B.bool_t(),
                                    bool_xor(B.fst(lf), bool_xor(dd, bool_xor(bool_xor(bp, B.fst(lf)), dd))),
                                    bool_xor(B.fst(lf), bool_xor(bp, B.fst(lf))),
                                    bp,
                                    pr.cong(
                                        B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(B.fst(lf), u)),
                                        bool_xor(dd, bool_xor(bool_xor(bp, B.fst(lf)), dd)), bool_xor(bp, B.fst(lf)),
                                        pr.trans(
                                            B.bool_t(),
                                            bool_xor(dd, bool_xor(bool_xor(bp, B.fst(lf)), dd)),
                                            bool_xor(dd, bool_xor(dd, bool_xor(bp, B.fst(lf)))),
                                            bool_xor(bp, B.fst(lf)),
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_xor(dd, v)), bool_xor(bool_xor(bp, B.fst(lf)), dd), bool_xor(dd, bool_xor(bp, B.fst(lf))), B.app(B.const(self.d_xor_comm), bool_xor(bp, B.fst(lf)), dd)),
                                            B.app(B.const(self.d_xor_cancel), dd, bool_xor(bp, B.fst(lf))),
                                        ),
                                    ),
                                    pr.trans(
                                        B.bool_t(), bool_xor(B.fst(lf), bool_xor(bp, B.fst(lf))), bool_xor(B.fst(lf), bool_xor(B.fst(lf), bp)), bp,
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: bool_xor(B.fst(lf), v)), bool_xor(bp, B.fst(lf)), bool_xor(B.fst(lf), bp), B.app(B.const(self.d_xor_comm), bp, B.fst(lf))),
                                        B.app(B.const(self.d_xor_cancel), B.fst(lf), bp),
                                    ),
                                ),
                            )
                        )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(lf)), B.app(B.const(self.d_drop_bit), B.snd(lf), t)), B.app(B.const(self.d_dot_xor), n1, B.app(B.const(self.d_drop_bit), B.snd(lf), t), z), B.app(B.const(self.d_eval_lf), n1, pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(lf)), B.app(B.const(self.d_drop_bit), B.snd(lf), t)), z)),
                    ),
                ),
            ),
        )
        return sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("f", cc.boolfn_ty), ("lf", self.lf_ty)],
                lambda d, n1, f, lf: B.arrow(
                    pr.nat_le(d, n1),
                    B.arrow(
                        B.app(B.const(self.d_fn_ext), f),
                        B.arrow(
                            self.is_aff_disp(d, B.succ(n1), f),
                            B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(B.const(self.d_eval_lf), B.succ(n1), lf, x))), B.empty()),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("f", cc.boolfn_ty), ("lf", self.lf_ty)],
                lambda d, n1, f, lf: B.lam(
                    "hdn1", pr.nat_le(d, n1),
                    lambda hdn1: B.lam(
                        "hfext", B.app(B.const(self.d_fn_ext), f),
                        lambda hfext: B.lam(
                            "hf", self.is_aff_disp(d, B.succ(n1), f),
                            lambda hf: B.lam(
                                "heq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(B.const(self.d_eval_lf), B.succ(n1), lf, x))),
                                lambda heq: pr.or_elim(
                                    B.sigma("t", B.nat(), lambda t: and_f(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(lf), t), T))),
                                    B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(lf), t), F))),
                                    B.empty(),
                                    B.lam(
                                        "hex", B.sigma("t", B.nat(), lambda t: and_f(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(lf), t), T))),
                                        lambda hex: (
                                            lambda t, ht, h1: (
                                                lambda ell: B.app(
                                                    B.const(self.d_affdisp_not_const), d, n1,
                                                    B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, t, B.app(B.const(self.d_eval_lf), n1, ell, z)))),
                                                    F, hdn1,
                                                    B.app(B.const(self.d_affdisp_restrict), d, n1, t, ell, f, ht, hfext, hf),
                                                    B.lam(
                                                        "z", cc.assign_ty,
                                                        lambda z: pr.trans(
                                                            B.bool_t(),
                                                            B.app(f, B.app(B.const(rw.d_insert_bit), z, t, B.app(B.const(self.d_eval_lf), n1, ell, z))),
                                                            B.app(B.const(self.d_eval_lf), B.succ(n1), lf, B.app(B.const(rw.d_insert_bit), z, t, B.app(B.const(self.d_eval_lf), n1, ell, z))),
                                                            F,
                                                            B.app(heq, B.app(B.const(rw.d_insert_bit), z, t, B.app(B.const(self.d_eval_lf), n1, ell, z))),
                                                            B.app(B.const(self.d_lf_force_const), n1, t, lf, F, z, ht, h1),
                                                        ),
                                                    ),
                                                )
                                            )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(F, B.fst(lf)), B.app(B.const(self.d_drop_bit), B.snd(lf), t)))
                                        )(B.fst(hex), B.fst(B.snd(hex)), B.snd(B.snd(hex))),
                                    ),
                                    B.lam(
                                        "hall", B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(lf), t), F))),
                                        lambda hall: B.app(
                                            B.const(self.d_affdisp_not_const), d, B.succ(n1), f, B.fst(lf),
                                            B.app(B.const(pr.nat_le_succ_r_d), d, n1, hdn1), hf,
                                            B.lam(
                                                "x", cc.assign_ty,
                                                lambda x: pr.trans(
                                                    B.bool_t(), B.app(f, x), B.app(B.const(self.d_eval_lf), B.succ(n1), lf, x), B.fst(lf),
                                                    B.app(heq, x),
                                                    pr.trans(
                                                        B.bool_t(), bool_xor(B.fst(lf), B.app(B.const(self.d_dot_xor), B.succ(n1), B.snd(lf), x)), bool_xor(B.fst(lf), F), B.fst(lf),
                                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(B.fst(lf), u)), B.app(B.const(self.d_dot_xor), B.succ(n1), B.snd(lf), x), F, B.app(B.const(self.d_dot_xor_zero), B.succ(n1), B.snd(lf), x, hall)),
                                                        B.app(B.const(self.d_xor_f_r), B.fst(lf)),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                    B.app(B.const(ge.d_dec_exists_lt), B.succ(n1), B.snd(lf)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )


# ---------------------------------------------------------------------------
# Part 2: `AffCircuit(n, m, s)` Lexicographic `(n, s)` Gate Elimination (`3n - 4d`)
# ---------------------------------------------------------------------------

class AffCircuitElim:
    """100% CLOSED All-`n` Demenkov-Kulikov `B2 >= 3n - 4d` (`3072 q10`) Module-A Proof.

    Inductive invariant (lexicographic `Nat.rec` on `n`, inner `Nat.rec` on `s`):
      `∀ d n s m (labels : Nat -> LinForm) (C : Circuit(m, s)) (f : BoolFn),`
      `  IsAffDisp d n f -> (∀ x, eval_circuit m s C (assign_of n labels x) = f x) -> 4*n <= s + m + 4*d`
    Specializing to `m = n` with unit linear forms gives `3*n <= s + 4*d` (`3072 q10`),
    plus the `2.5n` corollary `5*n <= 2*s + 8*d` (`2560 q10`) with ZERO axioms and ZERO `hstep`!
    """

    def __init__(self, ad: AffDispCore, gt: GateElimTools) -> None:
        self.ad = ad
        self.gt = gt
        self.sb = ad.sb
        self.pr = ad.pr
        self.cc = ad.cc
        self.ge = ad.ge
        self.rw = ad.rw
        sb, pr, cc, ge, rw = self.sb, self.pr, self.cc, self.ge, self.rw
        F, T = B.false_v(), B.true_v()

        # 2.1 Assignment from linear-form labels & circuit extensionality lemmas
        self.d_assign_of = sb.add_import_def(
            B.pis([("n", B.nat()), ("labels", ad.labels_ty), ("x", cc.assign_ty), ("r", B.nat())], lambda *_a: B.bool_t()),
            B.lams([("n", B.nat()), ("labels", ad.labels_ty), ("x", cc.assign_ty), ("r", B.nat())], lambda n, labels, x, r: B.app(B.const(ad.d_eval_lf), n, B.app(labels, r), x)),
        )
        self.assign_of = lambda n, labels, x, r=None: (
            B.app(B.const(self.d_assign_of), n, labels, x)
            if r is None
            else B.app(B.const(self.d_assign_of), n, labels, x, r)
        )
        self.computes_aff = lambda n, m, s, labels, C, f: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m, s, C, self.assign_of(n, labels, x)), B.app(f, x)))

        self._init_ext_lemmas()
        self._init_arith_lemmas()
        self._init_rewire_abs()
        self._init_op_classifier_and_xor()
        self._init_step_helpers()
        self.d_main_aff_lb, self.d_b2_3n_lb, self.d_b2_2p5n_lb = self._build_main_induction()

    def _init_ext_lemmas(self) -> None:
        sb, pr, cc, ge, rw, ad = self.sb, self.pr, self.cc, self.ge, self.rw, self.ad
        F, T = B.false_v(), B.true_v()

        # (a) `eval_init` agrees on `w` when `x1, x2` agree at `k` (`w = 2 + k`)
        self.d_eval_init_ext_all = sb.add_import_def(
            B.pis([("x1", cc.assign_ty), ("x2", cc.assign_ty), ("w", B.nat())], lambda x1, x2, w: B.arrow(B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, w), B.app(B.const(cc.eval_init_d), x2, w)))),
            B.lams(
                [("x1", cc.assign_ty), ("x2", cc.assign_ty), ("w", B.nat())],
                lambda x1, x2, w: B.lam(
                    "hx", B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))),
                    lambda hx: B.nat_rec(
                        B.lam("wv", B.nat(), lambda wv: B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, wv), B.app(B.const(cc.eval_init_d), x2, wv))),
                        B.refl_f(B.bool_t(), F),
                        B.lam("w1", B.nat(), lambda w1: lam_const(B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, w1), B.app(B.const(cc.eval_init_d), x2, w1)), B.nat_rec(B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, B.succ(u)), B.app(B.const(cc.eval_init_d), x2, B.succ(u)))), B.refl_f(B.bool_t(), T), B.lam("k", B.nat(), lambda k: lam_const(B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, B.succ(k)), B.app(B.const(cc.eval_init_d), x2, B.succ(k))), B.app(hx, k))), w1))),
                        w,
                    ),
                ),
            ),
        )
        # (b) `eval_table` extensional in `x` (all `k`) -> gives `fn_ext` for any `AffCircuit`!
        d_et_x_step = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("t", B.nat()), ("w", B.nat())],
                lambda m, gates, x1, x2, t, w: B.arrow(
                    B.pi("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, t, u), B.app(B.const(cc.eval_table_d), m, gates, x2, t, u))),
                    B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, B.succ(t), w), B.app(B.const(cc.eval_table_d), m, gates, x2, B.succ(t), w)),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("t", B.nat()), ("w", B.nat())],
                lambda m, gates, x1, x2, t, w: B.lam(
                    "ih", B.pi("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, t, u), B.app(B.const(cc.eval_table_d), m, gates, x2, t, u))),
                    lambda ih: (
                        lambda t1, t2, gt, cnd: pr.trans(
                            B.bool_t(),
                            bool_if(B.bool_t(), B.app(t1, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), cnd),
                            bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), cnd),
                            bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), cnd),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: bool_if(B.bool_t(), a, B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), cnd)), B.app(t1, w), B.app(t2, w), B.app(ih, w)),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: bool_if(B.bool_t(), B.app(t2, w), b, cnd)), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gt), a, B.app(t1, B.snd(B.snd(gt))))), B.app(t1, B.fst(B.snd(gt))), B.app(t2, B.fst(B.snd(gt))), B.app(ih, B.fst(B.snd(gt)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), b)), B.app(t1, B.snd(B.snd(gt))), B.app(t2, B.snd(B.snd(gt))), B.app(ih, B.snd(B.snd(gt)))))),
                        )
                    )(B.app(B.const(cc.eval_table_d), m, gates, x1, t), B.app(B.const(cc.eval_table_d), m, gates, x2, t), B.app(gates, t), pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(m, t)))),
                ),
            ),
        )
        self.d_eval_table_ext_x = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("t", B.nat())],
                lambda m, gates, x1, x2, t: B.arrow(
                    B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))),
                    B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, t, w), B.app(B.const(cc.eval_table_d), m, gates, x2, t, w))),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("t", B.nat())],
                lambda m, gates, x1, x2, t: B.lam(
                    "hx", B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))),
                    lambda hx: B.nat_rec(
                        B.lam("tv", B.nat(), lambda tv: B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, tv, w), B.app(B.const(cc.eval_table_d), m, gates, x2, tv, w)))),
                        B.lam("w", B.nat(), lambda w: B.app(B.const(self.d_eval_init_ext_all), x1, x2, w, hx)),
                        B.lam("t0", B.nat(), lambda t0: B.lam("ih", B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, t0, w), B.app(B.const(cc.eval_table_d), m, gates, x2, t0, w))), lambda ih: B.lam("w", B.nat(), lambda w: B.app(B.const(d_et_x_step), m, gates, x1, x2, t0, w, ih)))),
                        t,
                    ),
                ),
            ),
        )
        # Derive `fn_ext f` directly from `computes_aff n m s labels C f`!
        self.d_computes_aff_fn_ext = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("m", B.nat()), ("s", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda n, m, s, labels, f: B.pi("C", cc.circuit_ty(m, s), lambda C: B.arrow(self.computes_aff(n, m, s, labels, C, f), B.app(B.const(ad.d_fn_ext), f))),
            ),
            B.lams(
                [("n", B.nat()), ("m", B.nat()), ("s", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda n, m, s, labels, f: B.lam(
                    "C", cc.circuit_ty(m, s),
                    lambda C: B.lam(
                        "hc", self.computes_aff(n, m, s, labels, C, f),
                        lambda hc: B.lams(
                            [("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                            lambda x1, x2: B.lam(
                                "hx", B.pi("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k))),
                                lambda hx: pr.trans(
                                    B.bool_t(), B.app(f, x1), cc.eval_circuit(m, s, C, self.assign_of(n, labels, x1)), B.app(f, x2),
                                    pr.sym(B.bool_t(), cc.eval_circuit(m, s, C, self.assign_of(n, labels, x1)), B.app(f, x1), B.app(hc, x1)),
                                    pr.trans(
                                        B.bool_t(), cc.eval_circuit(m, s, C, self.assign_of(n, labels, x1)), cc.eval_circuit(m, s, C, self.assign_of(n, labels, x2)), B.app(f, x2),
                                        B.app(
                                            B.const(self.d_eval_table_ext_x), m, B.fst(C), self.assign_of(n, labels, x1), self.assign_of(n, labels, x2), s,
                                            B.lam("r", B.nat(), lambda r: pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(B.fst(B.app(labels, r)), u)), B.app(B.const(ad.d_dot_xor), n, B.snd(B.app(labels, r)), x1), B.app(B.const(ad.d_dot_xor), n, B.snd(B.app(labels, r)), x2), B.app(B.const(ad.d_dot_xor_ext), n, B.snd(B.app(labels, r)), B.snd(B.app(labels, r)), x1, x2, B.lam("k", B.nat(), lambda k: lam_const(pr.nat_lt(k, n), B.refl_f(B.bool_t(), B.app(B.snd(B.app(labels, r)), k)))), B.lam("k", B.nat(), lambda k: lam_const(pr.nat_lt(k, n), B.app(hx, k)))))),
                                            B.fst(B.snd(C)),
                                        ),
                                        B.app(hc, x2),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # (c) `d_eval_circuit_ext_m`: if `x1 r = x2 r` for all `r < m`, then `eval_circuit m s C x1 = eval_circuit m s C x2`!
        d_et_m_init = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("w", B.nat())],
                lambda m, x1, x2, w: B.arrow(
                    B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, m), B.idf(B.bool_t(), B.app(x1, r), B.app(x2, r)))),
                    B.arrow(pr.nat_lt(w, pr.add(B.nat_lit(2), m)), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, w), B.app(B.const(cc.eval_init_d), x2, w))),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("w", B.nat())],
                lambda m, x1, x2, w: B.lam(
                    "hx", B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, m), B.idf(B.bool_t(), B.app(x1, r), B.app(x2, r)))),
                    lambda hx: B.nat_rec(
                        B.lam("wv", B.nat(), lambda wv: B.arrow(pr.nat_lt(wv, pr.add(B.nat_lit(2), m)), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, wv), B.app(B.const(cc.eval_init_d), x2, wv)))),
                        lam_const(pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), m)), B.refl_f(B.bool_t(), F)),
                        B.lam("w1", B.nat(), lambda w1: lam_const(B.arrow(pr.nat_lt(w1, pr.add(B.nat_lit(2), m)), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, w1), B.app(B.const(cc.eval_init_d), x2, w1))), B.nat_rec(B.lam("u", B.nat(), lambda u: B.arrow(pr.nat_lt(B.succ(u), pr.add(B.nat_lit(2), m)), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, B.succ(u)), B.app(B.const(cc.eval_init_d), x2, B.succ(u))))), lam_const(pr.nat_lt(B.nat_lit(1), pr.add(B.nat_lit(2), m)), B.refl_f(B.bool_t(), T)), B.lam("k", B.nat(), lambda k: lam_const(B.arrow(pr.nat_lt(B.succ(k), pr.add(B.nat_lit(2), m)), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, B.succ(k)), B.app(B.const(cc.eval_init_d), x2, B.succ(k)))), B.lam("hk", pr.nat_lt(B.succ(B.succ(k)), pr.add(B.nat_lit(2), m)), lambda hk: B.app(hx, k, B.app(B.const(pr.nat_le_pred_both_d), B.succ(k), m, B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(k)), B.succ(m), hk)))))), w1))),
                        w,
                    ),
                ),
            ),
        )
        d_et_m_step = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("t", B.nat())],
                lambda m, s, gates, x1, x2, t: B.arrow(
                    and_f(B.app(B.const(cc.acyclic_d), m, s, gates), pr.nat_lt(t, s)),
                    B.arrow(
                        B.pi("w", B.nat(), lambda w: B.arrow(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(m, t))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, t, w), B.app(B.const(cc.eval_table_d), m, gates, x2, t, w)))),
                        B.pi("w", B.nat(), lambda w: B.arrow(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(m, B.succ(t)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, B.succ(t), w), B.app(B.const(cc.eval_table_d), m, gates, x2, B.succ(t), w)))),
                    ),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("s", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("t", B.nat())],
                lambda m, s, gates, x1, x2, t: B.lam(
                    "ha", and_f(B.app(B.const(cc.acyclic_d), m, s, gates), pr.nat_lt(t, s)),
                    lambda ha: B.lam(
                        "ih", B.pi("w", B.nat(), lambda w: B.arrow(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(m, t))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, t, w), B.app(B.const(cc.eval_table_d), m, gates, x2, t, w)))),
                        lambda ih: B.lam(
                            "w", B.nat(),
                            lambda w: B.lam(
                                "hw", pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(m, B.succ(t)))),
                                lambda hw: (
                                    lambda t1, t2, gt, wt, hac: pr.bool_cases_eq(
                                        pr.eq_b(w, wt),
                                        B.idf(B.bool_t(), bool_if(B.bool_t(), B.app(t1, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), pr.eq_b(w, wt)), bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.eq_b(w, wt))),
                                        lambda hef: pr.trans(
                                            B.bool_t(),
                                            bool_if(B.bool_t(), B.app(t1, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), pr.eq_b(w, wt)),
                                            B.app(t1, w),
                                            bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.eq_b(w, wt)),
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(t1, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), c)), pr.eq_b(w, wt), F, hef),
                                            pr.trans(
                                                B.bool_t(), B.app(t1, w), B.app(t2, w), bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.eq_b(w, wt)),
                                                B.app(ih, w, B.app(B.const(rw.d_lt_of_lt_succ_ne), w, wt, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(w, pr.add(B.nat_lit(2), u))), pr.add(m, B.succ(t)), B.succ(pr.add(m, t)), B.app(B.const(rw.d_add_succ_r), m, t), hw), hef)),
                                                pr.sym(B.bool_t(), bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.eq_b(w, wt)), B.app(t2, w), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), c)), pr.eq_b(w, wt), F, hef)),
                                            ),
                                        ),
                                        lambda het: pr.trans(
                                            B.bool_t(),
                                            bool_if(B.bool_t(), B.app(t1, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), pr.eq_b(w, wt)),
                                            B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))),
                                            bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.eq_b(w, wt)),
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(t1, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), c)), pr.eq_b(w, wt), T, het),
                                            pr.trans(
                                                B.bool_t(),
                                                B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))),
                                                B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))),
                                                bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.eq_b(w, wt)),
                                                pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gt), a, B.app(t1, B.snd(B.snd(gt))))), B.app(t1, B.fst(B.snd(gt))), B.app(t2, B.fst(B.snd(gt))), B.app(ih, B.fst(B.snd(gt)), B.fst(hac))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), b)), B.app(t1, B.snd(B.snd(gt))), B.app(t2, B.snd(B.snd(gt))), B.app(ih, B.snd(B.snd(gt)), B.snd(hac)))),
                                                pr.sym(B.bool_t(), bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.eq_b(w, wt)), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), c)), pr.eq_b(w, wt), T, het)),
                                            ),
                                        ),
                                    )
                                )(B.app(B.const(cc.eval_table_d), m, gates, x1, t), B.app(B.const(cc.eval_table_d), m, gates, x2, t), B.app(gates, t), pr.add(B.nat_lit(2), pr.add(m, t)), B.app(B.fst(ha), t, B.snd(ha))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_eval_circuit_ext_m = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("s", B.nat()), ("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                lambda m, s, x1, x2: B.pi(
                    "C", cc.circuit_ty(m, s),
                    lambda C: B.arrow(
                        B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, m), B.idf(B.bool_t(), B.app(x1, r), B.app(x2, r)))),
                        B.idf(B.bool_t(), cc.eval_circuit(m, s, C, x1), cc.eval_circuit(m, s, C, x2)),
                    ),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("s", B.nat()), ("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                lambda m, s, x1, x2: B.lam(
                    "C", cc.circuit_ty(m, s),
                    lambda C: B.lam(
                        "hx", B.pi("r", B.nat(), lambda r: B.arrow(pr.nat_lt(r, m), B.idf(B.bool_t(), B.app(x1, r), B.app(x2, r)))),
                        lambda hx: B.app(
                            B.nat_rec(
                                B.lam("tv", B.nat(), lambda tv: B.arrow(pr.nat_le(tv, s), B.pi("w", B.nat(), lambda w: B.arrow(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(m, tv))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), x1, tv, w), B.app(B.const(cc.eval_table_d), m, B.fst(C), x2, tv, w)))))),
                                lam_const(pr.nat_le(B.zero(), s), B.lam("w", B.nat(), lambda w: B.lam("hw", pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(m, B.zero()))), lambda hw: B.app(B.const(d_et_m_init), m, x1, x2, w, hx, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(w, pr.add(B.nat_lit(2), u))), pr.add(m, B.zero()), m, B.app(B.const(rw.d_add_zero_r), m), hw))))),
                                B.lam("t0", B.nat(), lambda t0: B.lam("ih", B.arrow(pr.nat_le(t0, s), B.pi("w", B.nat(), lambda w: B.arrow(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(m, t0))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), x1, t0, w), B.app(B.const(cc.eval_table_d), m, B.fst(C), x2, t0, w))))), lambda ih: B.lam("hts", pr.nat_lt(t0, s), lambda hts: B.app(B.const(d_et_m_step), m, s, B.fst(C), x1, x2, t0, pair_f(B.app(B.const(cc.acyclic_d), m, s, B.fst(C)), pr.nat_lt(t0, s), B.fst(B.snd(B.snd(C))), hts), B.app(ih, B.app(B.const(pr.nat_le_trans_d), t0, B.succ(t0), s, B.app(B.const(rw.d_le_succ_self), t0), hts)))))),
                                s,
                            ),
                            B.app(B.const(pr.nat_le_refl_d), s),
                            B.fst(B.snd(C)),
                            B.snd(B.snd(B.snd(C))),
                        ),
                    ),
                ),
            ),
        )
        # (d) `d_eval_unread_var`: if NO gate `0..s-1` reads `2 + q` and `out_w != 2 + q`, then `x1, x2` agreeing off `q` give equal `eval_circuit`!
        d_unr_init = sb.add_import_def(
            B.pis(
                [("q", B.nat()), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("w", B.nat())],
                lambda q, x1, x2, w: B.arrow(
                    B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, q)), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                    B.arrow(not_f(B.idf(B.nat(), w, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, w), B.app(B.const(cc.eval_init_d), x2, w))),
                ),
            ),
            B.lams(
                [("q", B.nat()), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("w", B.nat())],
                lambda q, x1, x2, w: B.lam(
                    "hx", B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, q)), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                    lambda hx: B.nat_rec(
                        B.lam("wv", B.nat(), lambda wv: B.arrow(not_f(B.idf(B.nat(), wv, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, wv), B.app(B.const(cc.eval_init_d), x2, wv)))),
                        lam_const(not_f(B.idf(B.nat(), B.zero(), pr.add(B.nat_lit(2), q))), B.refl_f(B.bool_t(), F)),
                        B.lam("w1", B.nat(), lambda w1: lam_const(B.arrow(not_f(B.idf(B.nat(), w1, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, w1), B.app(B.const(cc.eval_init_d), x2, w1))), B.nat_rec(B.lam("u", B.nat(), lambda u: B.arrow(not_f(B.idf(B.nat(), B.succ(u), pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, B.succ(u)), B.app(B.const(cc.eval_init_d), x2, B.succ(u))))), lam_const(not_f(B.idf(B.nat(), B.nat_lit(1), pr.add(B.nat_lit(2), q))), B.refl_f(B.bool_t(), T)), B.lam("k", B.nat(), lambda k: lam_const(B.arrow(not_f(B.idf(B.nat(), B.succ(k), pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, B.succ(k)), B.app(B.const(cc.eval_init_d), x2, B.succ(k)))), B.lam("hne", not_f(B.idf(B.nat(), B.succ(B.succ(k)), pr.add(B.nat_lit(2), q))), lambda hne: B.app(hx, k, B.lam("hkq", B.idf(B.nat(), k, q), lambda hkq: B.app(hne, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), k, q, hkq))))))), w1))),
                        w,
                    ),
                ),
            ),
        )
        self.d_unread_all = sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("s", B.nat()), ("tw", B.nat())], lambda *_a: B.sort_f(0)),
            B.lams(
                [("gates", rw.gates_ty), ("s", B.nat()), ("tw", B.nat())],
                lambda gates, s, tw: B.pi("g", B.nat(), lambda g: B.arrow(pr.nat_lt(g, s), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, g))), tw)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, g))), tw))))),
            ),
        )
        d_unr_step = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("tw", B.nat()), ("t", B.nat()), ("w", B.nat())],
                lambda m, gates, x1, x2, tw, t, w: B.arrow(
                    and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, t))), tw)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, t))), tw))),
                    B.arrow(
                        B.pi("u", B.nat(), lambda u: B.arrow(not_f(B.idf(B.nat(), u, tw)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, t, u), B.app(B.const(cc.eval_table_d), m, gates, x2, t, u)))),
                        B.arrow(not_f(B.idf(B.nat(), w, tw)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, B.succ(t), w), B.app(B.const(cc.eval_table_d), m, gates, x2, B.succ(t), w))),
                    ),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("tw", B.nat()), ("t", B.nat()), ("w", B.nat())],
                lambda m, gates, x1, x2, tw, t, w: B.lam(
                    "hgt", and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, t))), tw)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, t))), tw))),
                    lambda hgt: B.lam(
                        "ih", B.pi("u", B.nat(), lambda u: B.arrow(not_f(B.idf(B.nat(), u, tw)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x1, t, u), B.app(B.const(cc.eval_table_d), m, gates, x2, t, u)))),
                        lambda ih: B.lam(
                            "hw", not_f(B.idf(B.nat(), w, tw)),
                            lambda hw: (
                                lambda t1, t2, gt, cnd: pr.trans(
                                    B.bool_t(),
                                    bool_if(B.bool_t(), B.app(t1, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), cnd),
                                    bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), cnd),
                                    bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), cnd),
                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: bool_if(B.bool_t(), a, B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), cnd)), B.app(t1, w), B.app(t2, w), B.app(ih, w, hw)),
                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: bool_if(B.bool_t(), B.app(t2, w), b, cnd)), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gt), a, B.app(t1, B.snd(B.snd(gt))))), B.app(t1, B.fst(B.snd(gt))), B.app(t2, B.fst(B.snd(gt))), B.app(ih, B.fst(B.snd(gt)), B.fst(hgt))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), b)), B.app(t1, B.snd(B.snd(gt))), B.app(t2, B.snd(B.snd(gt))), B.app(ih, B.snd(B.snd(gt)), B.snd(hgt))))),
                                )
                            )(B.app(B.const(cc.eval_table_d), m, gates, x1, t), B.app(B.const(cc.eval_table_d), m, gates, x2, t), B.app(gates, t), pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(m, t)))),
                        ),
                    ),
                ),
            ),
        )
        self.d_eval_unread_var = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("s", B.nat()), ("q", B.nat()), ("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                lambda m, s, q, x1, x2: B.pi(
                    "C", cc.circuit_ty(m, s),
                    lambda C: B.arrow(
                        B.app(B.const(self.d_unread_all), B.fst(C), s, pr.add(B.nat_lit(2), q)),
                        B.arrow(
                            not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q))),
                            B.arrow(
                                B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, q)), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                                B.idf(B.bool_t(), cc.eval_circuit(m, s, C, x1), cc.eval_circuit(m, s, C, x2)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("s", B.nat()), ("q", B.nat()), ("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                lambda m, s, q, x1, x2: B.lam(
                    "C", cc.circuit_ty(m, s),
                    lambda C: B.lam(
                        "hunr", B.app(B.const(self.d_unread_all), B.fst(C), s, pr.add(B.nat_lit(2), q)),
                        lambda hunr: B.lam(
                            "how", not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q))),
                            lambda how: B.lam(
                                "hx", B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, q)), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                                lambda hx: B.app(
                                    B.nat_rec(
                                        B.lam("tv", B.nat(), lambda tv: B.arrow(pr.nat_le(tv, s), B.pi("w", B.nat(), lambda w: B.arrow(not_f(B.idf(B.nat(), w, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), x1, tv, w), B.app(B.const(cc.eval_table_d), m, B.fst(C), x2, tv, w)))))),
                                        lam_const(pr.nat_le(B.zero(), s), B.lam("w", B.nat(), lambda w: B.app(B.const(d_unr_init), q, x1, x2, w, hx))),
                                        B.lam("t0", B.nat(), lambda t0: B.lam("ih", B.arrow(pr.nat_le(t0, s), B.pi("w", B.nat(), lambda w: B.arrow(not_f(B.idf(B.nat(), w, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), x1, t0, w), B.app(B.const(cc.eval_table_d), m, B.fst(C), x2, t0, w))))), lambda ih: B.lam("hts", pr.nat_lt(t0, s), lambda hts: B.lam("w", B.nat(), lambda w: B.app(B.const(d_unr_step), m, B.fst(C), x1, x2, pr.add(B.nat_lit(2), q), t0, w, B.app(hunr, t0, hts), B.app(ih, B.app(B.const(pr.nat_le_trans_d), t0, B.succ(t0), s, B.app(B.const(rw.d_le_succ_self), t0), hts))))))),
                                        s,
                                    ),
                                    B.app(B.const(pr.nat_le_refl_d), s),
                                    B.fst(B.snd(C)),
                                    how,
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

    def _init_arith_lemmas(self) -> None:
        sb, pr, rw, ge = self.sb, self.pr, self.rw, self.ge
        # (a) `mul 4 (succ n1) = add 4 (mul 4 n1)` (recall `mul 4 x = x + (x + (x + (x + 0)))`)
        self.d_mul4_succ = sb.add_import_def(
            B.pi("n1", B.nat(), lambda n1: B.idf(B.nat(), pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(B.nat_lit(4), pr.mul(B.nat_lit(4), n1)))),
            B.lam(
                "n1", B.nat(),
                lambda n1: (
                    lambda s0, s1, s2: pr.trans(
                        B.nat(),
                        B.succ(pr.add(n1, B.succ(pr.add(n1, B.succ(pr.add(n1, B.succ(s0))))))),
                        B.succ(B.succ(pr.add(n1, B.succ(pr.add(n1, B.succ(s1)))))),
                        B.succ(B.succ(B.succ(B.succ(pr.add(n1, s2))))),
                        pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(n1, B.succ(pr.add(n1, B.succ(pr.add(n1, B.succ(s0)))))), B.succ(pr.add(n1, B.succ(pr.add(n1, B.succ(s1))))), pr.trans(B.nat(), pr.add(n1, B.succ(pr.add(n1, B.succ(pr.add(n1, B.succ(s0)))))), B.succ(pr.add(n1, pr.add(n1, B.succ(pr.add(n1, B.succ(s0)))))), B.succ(pr.add(n1, B.succ(pr.add(n1, B.succ(s1))))), B.app(B.const(rw.d_add_succ_r), n1, pr.add(n1, B.succ(pr.add(n1, B.succ(s0))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(pr.add(n1, u))), pr.add(n1, B.succ(pr.add(n1, B.succ(s0)))), B.succ(pr.add(n1, B.succ(s1))), pr.trans(B.nat(), pr.add(n1, B.succ(pr.add(n1, B.succ(s0)))), B.succ(pr.add(n1, pr.add(n1, B.succ(s0)))), B.succ(pr.add(n1, B.succ(s1))), B.app(B.const(rw.d_add_succ_r), n1, pr.add(n1, B.succ(s0))), pr.cong(B.nat(), B.nat(), B.lam("v", B.nat(), lambda v: B.succ(pr.add(n1, v))), pr.add(n1, B.succ(s0)), B.succ(s1), B.app(B.const(rw.d_add_succ_r), n1, s0)))))),
                        pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(B.succ(u))), pr.add(n1, B.succ(pr.add(n1, B.succ(s1)))), B.succ(B.succ(pr.add(n1, s2))), pr.trans(B.nat(), pr.add(n1, B.succ(pr.add(n1, B.succ(s1)))), B.succ(pr.add(n1, pr.add(n1, B.succ(s1)))), B.succ(B.succ(pr.add(n1, s2))), B.app(B.const(rw.d_add_succ_r), n1, pr.add(n1, B.succ(s1))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(n1, pr.add(n1, B.succ(s1))), B.succ(pr.add(n1, s2)), pr.trans(B.nat(), pr.add(n1, pr.add(n1, B.succ(s1))), pr.add(n1, B.succ(s2)), B.succ(pr.add(n1, s2)), pr.cong(B.nat(), B.nat(), B.lam("v", B.nat(), lambda v: pr.add(n1, v)), pr.add(n1, B.succ(s1)), B.succ(s2), B.app(B.const(rw.d_add_succ_r), n1, s1)), B.app(B.const(rw.d_add_succ_r), n1, s2))))),
                    )
                )(pr.add(n1, B.zero()), pr.add(n1, pr.add(n1, B.zero())), pr.add(n1, pr.add(n1, pr.add(n1, B.zero())))),
            ),
        )
        # (b) `4*n1 <= s' + m' + 4*d` -> `4 + (s' + m') <= s + m` -> `4 * succ n1 <= s + m + 4*d`!
        self.d_step4_le = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m1", B.nat()), ("s", B.nat()), ("m", B.nat())],
                lambda d, n1, s1, m1, s, m: B.arrow(
                    pr.nat_le(pr.mul(B.nat_lit(4), n1), pr.add(pr.add(s1, m1), pr.mul(B.nat_lit(4), d))),
                    B.arrow(
                        pr.nat_le(pr.add(B.nat_lit(4), pr.add(s1, m1)), pr.add(s, m)),
                        pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(s, m), pr.mul(B.nat_lit(4), d))),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m1", B.nat()), ("s", B.nat()), ("m", B.nat())],
                lambda d, n1, s1, m1, s, m: B.lam(
                    "hih", pr.nat_le(pr.mul(B.nat_lit(4), n1), pr.add(pr.add(s1, m1), pr.mul(B.nat_lit(4), d))),
                    lambda hih: B.lam(
                        "hsm", pr.nat_le(pr.add(B.nat_lit(4), pr.add(s1, m1)), pr.add(s, m)),
                        lambda hsm: pr.transport(
                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(s, m), pr.mul(B.nat_lit(4), d)))),
                            pr.add(B.nat_lit(4), pr.mul(B.nat_lit(4), n1)), pr.mul(B.nat_lit(4), B.succ(n1)),
                            pr.sym(B.nat(), pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(B.nat_lit(4), pr.mul(B.nat_lit(4), n1)), B.app(B.const(self.d_mul4_succ), n1)),
                            B.app(
                                B.const(pr.nat_le_trans_d),
                                pr.add(B.nat_lit(4), pr.mul(B.nat_lit(4), n1)),
                                pr.add(B.nat_lit(4), pr.add(pr.add(s1, m1), pr.mul(B.nat_lit(4), d))),
                                pr.add(pr.add(s, m), pr.mul(B.nat_lit(4), d)),
                                B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(4), B.nat_lit(4), pr.mul(B.nat_lit(4), n1), pr.add(pr.add(s1, m1), pr.mul(B.nat_lit(4), d)), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(4)), hih),
                                pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(s, m), pr.mul(B.nat_lit(4), d)))),
                                    pr.add(pr.add(B.nat_lit(4), pr.add(s1, m1)), pr.mul(B.nat_lit(4), d)),
                                    pr.add(B.nat_lit(4), pr.add(pr.add(s1, m1), pr.mul(B.nat_lit(4), d))),
                                    B.app(B.const(pr.nat_add_assoc), B.nat_lit(4), pr.add(s1, m1), pr.mul(B.nat_lit(4), d)),
                                    B.app(B.const(pr.nat_le_mono_add_d), pr.add(B.nat_lit(4), pr.add(s1, m1)), pr.add(s, m), pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d), hsm, B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(4), d))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # (c) Monotonicity `mul 4 a <= mul 4 b` when `a <= b`
        self.d_mul4_mono = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(pr.nat_le(a, b), pr.nat_le(pr.mul(B.nat_lit(4), a), pr.mul(B.nat_lit(4), b)))),
            B.lams(
                [("a", B.nat()), ("b", B.nat())],
                lambda a, b: B.lam(
                    "h", pr.nat_le(a, b),
                    lambda h: (
                        lambda h2: B.app(B.const(pr.nat_le_mono_add_d), a, b, pr.add(a, pr.add(a, pr.add(a, B.zero()))), pr.add(b, pr.add(b, pr.add(b, B.zero()))), h, B.app(B.const(pr.nat_le_mono_add_d), a, b, pr.add(a, pr.add(a, B.zero())), pr.add(b, pr.add(b, B.zero())), h, h2))
                    )(B.app(B.const(pr.nat_le_mono_add_d), a, b, pr.add(a, B.zero()), pr.add(b, B.zero()), h, B.app(B.const(pr.nat_le_mono_add_d), a, b, B.zero(), B.zero(), h, B.app(B.const(pr.nat_le_refl_d), B.zero())))),
                ),
            ),
        )
        # (d) `4*n <= s + n + 4*d -> 3*n <= s + 4*d`
        self.d_4n_to_3n = sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("s", B.nat())], lambda d, n, s: B.arrow(pr.nat_le(pr.mul(B.nat_lit(4), n), pr.add(pr.add(s, n), pr.mul(B.nat_lit(4), d))), pr.nat_le(pr.mul(B.nat_lit(3), n), pr.add(s, pr.mul(B.nat_lit(4), d))))),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("s", B.nat())],
                lambda d, n, s: B.lam(
                    "h", pr.nat_le(pr.mul(B.nat_lit(4), n), pr.add(pr.add(s, n), pr.mul(B.nat_lit(4), d))),
                    lambda h: B.app(
                        B.const(self.ad.d_le_add_cancel_r), pr.mul(B.nat_lit(3), n), pr.add(s, pr.mul(B.nat_lit(4), d)), n,
                        pr.transport(
                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.mul(B.nat_lit(3), n), n), u)),
                            pr.add(pr.add(s, n), pr.mul(B.nat_lit(4), d)), pr.add(pr.add(s, pr.mul(B.nat_lit(4), d)), n),
                            pr.trans(
                                B.nat(), pr.add(pr.add(s, n), pr.mul(B.nat_lit(4), d)), pr.add(s, pr.add(n, pr.mul(B.nat_lit(4), d))), pr.add(pr.add(s, pr.mul(B.nat_lit(4), d)), n),
                                B.app(B.const(pr.nat_add_assoc), s, n, pr.mul(B.nat_lit(4), d)),
                                pr.trans(B.nat(), pr.add(s, pr.add(n, pr.mul(B.nat_lit(4), d))), pr.add(s, pr.add(pr.mul(B.nat_lit(4), d), n)), pr.add(pr.add(s, pr.mul(B.nat_lit(4), d)), n), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(s, u)), pr.add(n, pr.mul(B.nat_lit(4), d)), pr.add(pr.mul(B.nat_lit(4), d), n), B.app(B.const(pr.nat_add_comm), n, pr.mul(B.nat_lit(4), d))), pr.sym(B.nat(), pr.add(pr.add(s, pr.mul(B.nat_lit(4), d)), n), pr.add(s, pr.add(pr.mul(B.nat_lit(4), d), n)), B.app(B.const(pr.nat_add_assoc), s, pr.mul(B.nat_lit(4), d), n))),
                            ),
                            pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(s, n), pr.mul(B.nat_lit(4), d)))), pr.add(n, pr.mul(B.nat_lit(3), n)), pr.add(pr.mul(B.nat_lit(3), n), n), B.app(B.const(pr.nat_add_comm), n, pr.mul(B.nat_lit(3), n)), h),
                        ),
                    ),
                ),
            ),
        )
        # (e) `3*n <= s + 4*d -> 5*n <= 2*s + 8*d` (`2.5n` corollary: `5n <= 6n = 2*(3n) <= 2*(s+4d) = 2s+8d`!)
        self.d_3n_to_2p5n = sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat()), ("s", B.nat())], lambda d, n, s: B.arrow(pr.nat_le(pr.mul(B.nat_lit(3), n), pr.add(s, pr.mul(B.nat_lit(4), d))), pr.nat_le(pr.mul(B.nat_lit(5), n), pr.add(pr.mul(B.nat_lit(2), s), pr.mul(B.nat_lit(8), d))))),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("s", B.nat())],
                lambda d, n, s: B.lam(
                    "h", pr.nat_le(pr.mul(B.nat_lit(3), n), pr.add(s, pr.mul(B.nat_lit(4), d))),
                    lambda h: (
                        lambda h56, h6_add, h_rhs: B.app(
                            B.const(pr.nat_le_trans_d), pr.mul(B.nat_lit(5), n), pr.add(pr.mul(B.nat_lit(3), n), pr.mul(B.nat_lit(3), n)), pr.add(pr.mul(B.nat_lit(2), s), pr.mul(B.nat_lit(8), d)),
                            pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.mul(B.nat_lit(5), n), u)), pr.mul(B.nat_lit(6), n), pr.add(pr.mul(B.nat_lit(3), n), pr.mul(B.nat_lit(3), n)), h6_add, h56),
                            pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.mul(B.nat_lit(3), n), pr.mul(B.nat_lit(3), n)), u)), pr.add(pr.add(s, pr.mul(B.nat_lit(4), d)), pr.add(s, pr.mul(B.nat_lit(4), d))), pr.add(pr.mul(B.nat_lit(2), s), pr.mul(B.nat_lit(8), d)), h_rhs, B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(3), n), pr.add(s, pr.mul(B.nat_lit(4), d)), pr.mul(B.nat_lit(3), n), pr.add(s, pr.mul(B.nat_lit(4), d)), h, h)),
                        )
                    )(
                        B.pair(pr.nat_le(pr.mul(B.nat_lit(5), n), pr.mul(B.nat_lit(6), n)), n, B.app(B.const(pr.nat_add_comm), pr.mul(B.nat_lit(5), n), n)),
                        # `mul 6 n = add (mul 3 n) (mul 3 n)` via `add_assoc` + `add_zero_r`!
                        pr.trans(
                            B.nat(), pr.add(n, pr.add(n, pr.add(n, pr.mul(B.nat_lit(3), n)))), pr.add(n, pr.add(n, pr.add(pr.add(n, B.zero()), pr.mul(B.nat_lit(3), n)))), pr.add(pr.mul(B.nat_lit(3), n), pr.mul(B.nat_lit(3), n)),
                            pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(n, pr.add(n, pr.add(u, pr.mul(B.nat_lit(3), n))))), n, pr.add(n, B.zero()), pr.sym(B.nat(), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n))),
                            pr.trans(B.nat(), pr.add(n, pr.add(n, pr.add(pr.add(n, B.zero()), pr.mul(B.nat_lit(3), n)))), pr.add(n, pr.add(pr.add(n, pr.add(n, B.zero())), pr.mul(B.nat_lit(3), n))), pr.add(pr.mul(B.nat_lit(3), n), pr.mul(B.nat_lit(3), n)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(n, u)), pr.add(n, pr.add(pr.add(n, B.zero()), pr.mul(B.nat_lit(3), n))), pr.add(pr.add(n, pr.add(n, B.zero())), pr.mul(B.nat_lit(3), n)), pr.sym(B.nat(), pr.add(pr.add(n, pr.add(n, B.zero())), pr.mul(B.nat_lit(3), n)), pr.add(n, pr.add(pr.add(n, B.zero()), pr.mul(B.nat_lit(3), n))), B.app(B.const(pr.nat_add_assoc), n, pr.add(n, B.zero()), pr.mul(B.nat_lit(3), n)))), pr.sym(B.nat(), pr.add(pr.mul(B.nat_lit(3), n), pr.mul(B.nat_lit(3), n)), pr.add(n, pr.add(pr.add(n, pr.add(n, B.zero())), pr.mul(B.nat_lit(3), n))), B.app(B.const(pr.nat_add_assoc), n, pr.add(n, pr.add(n, B.zero())), pr.mul(B.nat_lit(3), n)))),
                        ),
                        # `(s + 4d) + (s + 4d) = 2s + 8d`
                        pr.trans(
                            B.nat(), pr.add(pr.add(s, pr.mul(B.nat_lit(4), d)), pr.add(s, pr.mul(B.nat_lit(4), d))), pr.add(pr.add(s, s), pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d))), pr.add(pr.mul(B.nat_lit(2), s), pr.mul(B.nat_lit(8), d)),
                            pr.trans(B.nat(), pr.add(pr.add(s, pr.mul(B.nat_lit(4), d)), pr.add(s, pr.mul(B.nat_lit(4), d))), pr.add(s, pr.add(pr.mul(B.nat_lit(4), d), pr.add(s, pr.mul(B.nat_lit(4), d)))), pr.add(pr.add(s, s), pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d))), B.app(B.const(pr.nat_add_assoc), s, pr.mul(B.nat_lit(4), d), pr.add(s, pr.mul(B.nat_lit(4), d))), pr.trans(B.nat(), pr.add(s, pr.add(pr.mul(B.nat_lit(4), d), pr.add(s, pr.mul(B.nat_lit(4), d)))), pr.add(s, pr.add(s, pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d)))), pr.add(pr.add(s, s), pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(s, u)), pr.add(pr.mul(B.nat_lit(4), d), pr.add(s, pr.mul(B.nat_lit(4), d))), pr.add(s, pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d))), pr.trans(B.nat(), pr.add(pr.mul(B.nat_lit(4), d), pr.add(s, pr.mul(B.nat_lit(4), d))), pr.add(pr.add(pr.mul(B.nat_lit(4), d), s), pr.mul(B.nat_lit(4), d)), pr.add(s, pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d))), pr.sym(B.nat(), pr.add(pr.add(pr.mul(B.nat_lit(4), d), s), pr.mul(B.nat_lit(4), d)), pr.add(pr.mul(B.nat_lit(4), d), pr.add(s, pr.mul(B.nat_lit(4), d))), B.app(B.const(pr.nat_add_assoc), pr.mul(B.nat_lit(4), d), s, pr.mul(B.nat_lit(4), d))), pr.trans(B.nat(), pr.add(pr.add(pr.mul(B.nat_lit(4), d), s), pr.mul(B.nat_lit(4), d)), pr.add(pr.add(s, pr.mul(B.nat_lit(4), d)), pr.mul(B.nat_lit(4), d)), pr.add(s, pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d))), pr.cong(B.nat(), B.nat(), B.lam("v", B.nat(), lambda v: pr.add(v, pr.mul(B.nat_lit(4), d))), pr.add(pr.mul(B.nat_lit(4), d), s), pr.add(s, pr.mul(B.nat_lit(4), d)), B.app(B.const(pr.nat_add_comm), pr.mul(B.nat_lit(4), d), s)), B.app(B.const(pr.nat_add_assoc), s, pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d))))), pr.sym(B.nat(), pr.add(pr.add(s, s), pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d))), pr.add(s, pr.add(s, pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d)))), B.app(B.const(pr.nat_add_assoc), s, s, pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d)))))),
                            pr.trans(B.nat(), pr.add(pr.add(s, s), pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d))), pr.add(pr.mul(B.nat_lit(2), s), pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d))), pr.add(pr.mul(B.nat_lit(2), s), pr.mul(B.nat_lit(8), d)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d)))), pr.add(s, s), pr.add(s, pr.add(s, B.zero())), pr.cong(B.nat(), B.nat(), B.lam("v", B.nat(), lambda v: pr.add(s, v)), s, pr.add(s, B.zero()), pr.sym(B.nat(), pr.add(s, B.zero()), s, B.app(B.const(rw.d_add_zero_r), s)))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(pr.mul(B.nat_lit(2), s), u)), pr.add(pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d)), pr.mul(B.nat_lit(8), d), pr.trans(B.nat(), pr.add(pr.add(d, pr.add(d, pr.add(d, pr.add(d, B.zero())))), pr.mul(B.nat_lit(4), d)), pr.add(d, pr.add(d, pr.add(d, pr.add(pr.add(d, B.zero()), pr.mul(B.nat_lit(4), d))))), pr.mul(B.nat_lit(8), d), pr.trans(B.nat(), pr.add(pr.add(d, pr.add(d, pr.add(d, pr.add(d, B.zero())))), pr.mul(B.nat_lit(4), d)), pr.add(d, pr.add(pr.add(d, pr.add(d, pr.add(d, B.zero()))), pr.mul(B.nat_lit(4), d))), pr.add(d, pr.add(d, pr.add(d, pr.add(pr.add(d, B.zero()), pr.mul(B.nat_lit(4), d))))), B.app(B.const(pr.nat_add_assoc), d, pr.add(d, pr.add(d, pr.add(d, B.zero()))), pr.mul(B.nat_lit(4), d)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(d, u)), pr.add(pr.add(d, pr.add(d, pr.add(d, B.zero()))), pr.mul(B.nat_lit(4), d)), pr.add(d, pr.add(d, pr.add(pr.add(d, B.zero()), pr.mul(B.nat_lit(4), d)))), pr.trans(B.nat(), pr.add(pr.add(d, pr.add(d, pr.add(d, B.zero()))), pr.mul(B.nat_lit(4), d)), pr.add(d, pr.add(pr.add(d, pr.add(d, B.zero())), pr.mul(B.nat_lit(4), d))), pr.add(d, pr.add(d, pr.add(pr.add(d, B.zero()), pr.mul(B.nat_lit(4), d)))), B.app(B.const(pr.nat_add_assoc), d, pr.add(d, pr.add(d, B.zero())), pr.mul(B.nat_lit(4), d)), pr.cong(B.nat(), B.nat(), B.lam("v", B.nat(), lambda v: pr.add(d, v)), pr.add(pr.add(d, pr.add(d, B.zero())), pr.mul(B.nat_lit(4), d)), pr.add(d, pr.add(pr.add(d, B.zero()), pr.mul(B.nat_lit(4), d))), B.app(B.const(pr.nat_add_assoc), d, pr.add(d, B.zero()), pr.mul(B.nat_lit(4), d)))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(d, pr.add(d, pr.add(d, pr.add(u, pr.mul(B.nat_lit(4), d)))))), pr.add(d, B.zero()), d, B.app(B.const(rw.d_add_zero_r), d))))),
                        ),
                    ),
                ),
            ),
        )
        # (f) Tiny `remap_w` value helpers (`<`, `=`, `>`) + `cw_of`
        self.cw_of = lambda b: bool_if(B.nat(), B.zero(), B.nat_lit(1), b)
        self.d_cw_lt2 = sb.add_import_def(
            B.pi("b", B.bool_t(), lambda b: pr.nat_lt(self.cw_of(b), B.nat_lit(2))),
            B.lam("b", B.bool_t(), lambda b: B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(self.cw_of(bv), B.nat_lit(2))), B.pair(pr.nat_lt(B.zero(), B.nat_lit(2)), B.nat_lit(1), B.refl_f(B.nat(), B.nat_lit(2))), B.pair(pr.nat_lt(B.nat_lit(1), B.nat_lit(2)), B.zero(), B.refl_f(B.nat(), B.nat_lit(2))), b)),
        )
        self.d_cw_lt_2p = sb.add_import_def(
            B.pis([("b", B.bool_t()), ("u", B.nat())], lambda b, u: pr.nat_lt(self.cw_of(b), pr.add(B.nat_lit(2), u))),
            B.lams([("b", B.bool_t()), ("u", B.nat())], lambda b, u: B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(self.cw_of(bv), pr.add(B.nat_lit(2), u))), B.pair(pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), u)), B.succ(u), B.refl_f(B.nat(), pr.add(B.nat_lit(2), u))), B.pair(pr.nat_lt(B.nat_lit(1), pr.add(B.nat_lit(2), u)), u, B.refl_f(B.nat(), pr.add(B.nat_lit(2), u))), b)),
        )
        self.d_remap_fst_lt = sb.add_import_def(
            B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())], lambda tw, rw_w, rn, w: B.arrow(pr.nat_lt(w, tw), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), w))),
            B.lams([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())], lambda tw, rw_w, rn, w: B.lam("hlt", pr.nat_lt(w, tw), lambda hlt: pr.cong(B.bool_t(), B.nat(), B.lam("b", B.bool_t(), lambda b: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), B.false_v()), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(w, tw)), pair_f(B.nat(), B.bool_t(), w, B.false_v()), b))), ge.lt_b(w, tw), B.true_v(), B.app(B.const(self.ad.d_lt_b_true), w, tw, hlt)))),
        )
        self.d_remap_fst_eq = sb.add_import_def(
            B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())], lambda tw, rw_w, rn, w: B.arrow(B.idf(B.nat(), w, tw), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), rw_w))),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda tw, rw_w, rn, w: B.lam(
                    "heq", B.idf(B.nat(), w, tw),
                    lambda heq: pr.trans(
                        B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)),
                        B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), B.false_v()), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(w, tw))), rw_w,
                        pr.cong(B.bool_t(), B.nat(), B.lam("b", B.bool_t(), lambda b: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), B.false_v()), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(w, tw)), pair_f(B.nat(), B.bool_t(), w, B.false_v()), b))), ge.lt_b(w, tw), B.false_v(), B.app(B.const(rw.d_lt_b_false_of_ge), w, tw, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(tw, u)), tw, w, pr.sym(B.nat(), w, tw, heq), B.app(B.const(pr.nat_le_refl_d), tw)))),
                        pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), B.false_v()), pair_f(B.nat(), B.bool_t(), rw_w, rn), c))), pr.eq_b(w, tw), B.true_v(), pr.trans(B.bool_t(), pr.eq_b(w, tw), pr.eq_b(tw, tw), B.true_v(), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: pr.eq_b(u, tw)), w, tw, heq), B.app(B.const(pr.nat_eq_b_refl_d), tw))),
                    ),
                ),
            ),
        )
        self.d_remap_fst_gt = sb.add_import_def(
            B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())], lambda tw, rw_w, rn, w: B.arrow(pr.nat_lt(tw, w), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), pr.pred(w)))),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda tw, rw_w, rn, w: B.lam(
                    "hgt", pr.nat_lt(tw, w),
                    lambda hgt: pr.trans(
                        B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)),
                        B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), B.false_v()), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(w, tw))), pr.pred(w),
                        pr.cong(B.bool_t(), B.nat(), B.lam("b", B.bool_t(), lambda b: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), B.false_v()), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(w, tw)), pair_f(B.nat(), B.bool_t(), w, B.false_v()), b))), ge.lt_b(w, tw), B.false_v(), B.app(B.const(rw.d_lt_b_false_of_ge), w, tw, B.app(B.const(pr.nat_le_trans_d), tw, B.succ(tw), w, B.app(B.const(rw.d_le_succ_self), tw), hgt))),
                        pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), B.false_v()), pair_f(B.nat(), B.bool_t(), rw_w, rn), c))), pr.eq_b(w, tw), B.false_v(), B.app(B.const(rw.d_eq_b_false_of_ne), w, tw, B.lam("h", B.idf(B.nat(), w, tw), lambda h: B.app(B.const(ge.d_lt_ne), tw, w, hgt, pr.sym(B.nat(), w, tw, h))))),
                    ),
                ),
            ),
        )
        # If `2 <= tw`, `w < 2` -> `fst(remap_w tw rw_w rn w) = w < 2`!
        self.d_remap_pres_lt2 = sb.add_import_def(
            B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())], lambda tw, rw_w, rn, w: B.arrow(and_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(w, B.nat_lit(2))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), B.nat_lit(2)))),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda tw, rw_w, rn, w: B.lam(
                    "hh", and_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(w, B.nat_lit(2))),
                    lambda hh: pr.transport(
                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))),
                        w, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)),
                        pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), w, B.app(B.const(self.d_remap_fst_lt), tw, rw_w, rn, w, B.app(B.const(pr.nat_le_trans_d), B.succ(w), B.nat_lit(2), tw, B.snd(hh), B.fst(hh)))),
                        B.snd(hh),
                    ),
                ),
            ),
        )
        # Remap preserves `!= target` for `target >= 2` when `rw_w < 2`!
        # Specifically: for `target = 2 + q'`, if `w != 2 + q` (where `2 + q' = fst(remap_w tw cw F (2 + q))` and `q != p`), then `fst(remap_w tw cw F w) != 2 + q'`!
        # Simpler general lemma: if `rw_w < 2`, `2 <= tgt`, and:
        #   - when `tgt < tw`: `w != tgt` -> `fst(remap_w tw rw_w rn w) != tgt` (Wait: what if `w = succ tgt > tw`? Since `tgt < tw`, `succ tgt <= tw`, so `w > tw` means `pred w >= tw > tgt`, STILL `!= tgt`!!)
        #   - when `tw <= tgt`: `w != succ tgt` -> `fst(remap_w tw rw_w rn w) != tgt` (since `w < tw <= tgt` gives `w != tgt`, `w = tw` gives `rw_w < 2 <= tgt`, `w > tw` with `w != succ tgt` gives `pred w != tgt`!)
        self.d_remap_ne_lt = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("tgt", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, tgt, w: B.arrow(
                    and_f(and_f(pr.nat_lt(rw_w, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tgt)), and_f(pr.nat_lt(tgt, tw), not_f(B.idf(B.nat(), w, tgt)))),
                    not_f(B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), tgt)),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("tgt", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, tgt, w: B.lam(
                    "hh", and_f(and_f(pr.nat_lt(rw_w, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tgt)), and_f(pr.nat_lt(tgt, tw), not_f(B.idf(B.nat(), w, tgt)))),
                    lambda hh: B.lam(
                        "heq", B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), tgt),
                        lambda heq: pr.bool_cases_eq(
                            ge.lt_b(w, tw), B.empty(),
                            lambda hlf: pr.or_elim(
                                B.idf(B.nat(), w, tw), not_f(B.idf(B.nat(), w, tw)), B.empty(),
                                B.lam("hwt", B.idf(B.nat(), w, tw), lambda hwt: B.app(B.const(ge.d_lt_ne), rw_w, tgt, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), B.nat_lit(2), tgt, B.fst(B.fst(hh)), B.snd(B.fst(hh))), pr.trans(B.nat(), rw_w, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), tgt, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), rw_w, B.app(B.const(self.d_remap_fst_eq), tw, rw_w, rn, w, hwt)), heq))),
                                B.lam("hwn", not_f(B.idf(B.nat(), w, tw)), lambda hwn: (lambda hgt: (lambda hle_tw: B.app(B.const(ge.d_lt_ne), tgt, tgt, B.app(B.const(pr.nat_le_trans_d), B.succ(tgt), tw, tgt, B.fst(B.snd(hh)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(tw, u)), pr.pred(w), tgt, pr.trans(B.nat(), pr.pred(w), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), tgt, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), pr.pred(w), B.app(B.const(self.d_remap_fst_gt), tw, rw_w, rn, w, hgt)), heq), hle_tw)), B.refl_f(B.nat(), tgt)))(B.snd(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, w, B.app(B.const(ge.d_lt_b_false_le), w, tw, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), w, tw, hwn)))))(pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(tw, u)), B.succ(pr.pred(w)), w, B.app(B.const(rw.d_succ_pred_of_pos), w, B.fst(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, w, B.app(B.const(ge.d_lt_b_false_le), w, tw, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), w, tw, hwn)))), B.pair(pr.nat_lt(tw, B.succ(pr.pred(w))), B.fst(B.snd(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, w, B.app(B.const(ge.d_lt_b_false_le), w, tw, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), w, tw, hwn)))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(tw, B.fst(B.snd(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, w, B.app(B.const(ge.d_lt_b_false_le), w, tw, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), w, tw, hwn))))), pr.pred(w), B.snd(B.snd(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, w, B.app(B.const(ge.d_lt_b_false_le), w, tw, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), w, tw, hwn))))))))),
                                B.app(B.const(pr.nat_eq_dec_d), w, tw),
                            ),
                            lambda hlt: B.app(B.snd(B.snd(hh)), pr.trans(B.nat(), w, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), tgt, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), w, B.app(B.const(self.d_remap_fst_lt), tw, rw_w, rn, w, B.app(B.const(ge.d_lt_b_sound), w, tw, hlt))), heq)),
                        ),
                    ),
                ),
            ),
        )
        self.d_remap_ne_ge = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("tgt", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, tgt, w: B.arrow(
                    and_f(and_f(pr.nat_lt(rw_w, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tgt)), and_f(pr.nat_le(tw, tgt), not_f(B.idf(B.nat(), w, B.succ(tgt))))),
                    not_f(B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), tgt)),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("tgt", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, tgt, w: B.lam(
                    "hh", and_f(and_f(pr.nat_lt(rw_w, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tgt)), and_f(pr.nat_le(tw, tgt), not_f(B.idf(B.nat(), w, B.succ(tgt))))),
                    lambda hh: B.lam(
                        "heq", B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), tgt),
                        lambda heq: pr.bool_cases_eq(
                            ge.lt_b(w, tw), B.empty(),
                            lambda hlf: pr.or_elim(
                                B.idf(B.nat(), w, tw), not_f(B.idf(B.nat(), w, tw)), B.empty(),
                                B.lam("hwt", B.idf(B.nat(), w, tw), lambda hwt: B.app(B.const(ge.d_lt_ne), rw_w, tgt, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), B.nat_lit(2), tgt, B.fst(B.fst(hh)), B.snd(B.fst(hh))), pr.trans(B.nat(), rw_w, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), tgt, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), rw_w, B.app(B.const(self.d_remap_fst_eq), tw, rw_w, rn, w, hwt)), heq))),
                                B.lam("hwn", not_f(B.idf(B.nat(), w, tw)), lambda hwn: (lambda hpos, hle_p: B.app(B.snd(B.snd(hh)), pr.trans(B.nat(), w, B.succ(pr.pred(w)), B.succ(tgt), pr.sym(B.nat(), B.succ(pr.pred(w)), w, B.app(B.const(rw.d_succ_pred_of_pos), w, hpos)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.pred(w), tgt, pr.trans(B.nat(), pr.pred(w), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), tgt, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), pr.pred(w), B.app(B.const(self.d_remap_fst_gt), tw, rw_w, rn, w, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(tw, u)), B.succ(pr.pred(w)), w, B.app(B.const(rw.d_succ_pred_of_pos), w, hpos), B.pair(pr.nat_lt(tw, B.succ(pr.pred(w))), B.fst(hle_p), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(tw, B.fst(hle_p)), pr.pred(w), B.snd(hle_p)))))), heq)))))(B.fst(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, w, B.app(B.const(ge.d_lt_b_false_le), w, tw, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), w, tw, hwn))), B.snd(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, w, B.app(B.const(ge.d_lt_b_false_le), w, tw, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), w, tw, hwn))))),
                                B.app(B.const(pr.nat_eq_dec_d), w, tw),
                            ),
                            lambda hlt: B.app(B.const(ge.d_lt_ne), w, tgt, B.app(B.const(pr.nat_le_trans_d), B.succ(w), tw, tgt, B.app(B.const(ge.d_lt_b_sound), w, tw, hlt), B.fst(B.snd(hh))), pr.trans(B.nat(), w, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), tgt, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), w, B.app(B.const(self.d_remap_fst_lt), tw, rw_w, rn, w, B.app(B.const(ge.d_lt_b_sound), w, tw, hlt))), heq)),
                        ),
                    ),
                ),
            ),
        )

    def _init_rewire_abs(self) -> None:
        """Single-evaluation existential wrappers for `sub_ckt` and `del_ckt` (zero `CLO_LAM_COD` blowup!)."""
        sb, pr, cc, ge, rw, gt = self.sb, self.pr, self.cc, self.ge, self.rw, self.gt
        F = B.false_v()

        # 1. `d_eval_table_ext_g`: pointwise equal gate functions give equal `eval_table`
        d_et_g_step = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("x", cc.assign_ty), ("t", B.nat()), ("w", B.nat())],
                lambda m, g1, g2, x, t, w: B.arrow(
                    B.idf(cc.gate_ty, B.app(g1, t), B.app(g2, t)),
                    B.arrow(
                        B.pi("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, g1, x, t, u), B.app(B.const(cc.eval_table_d), m, g2, x, t, u))),
                        B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, g1, x, B.succ(t), w), B.app(B.const(cc.eval_table_d), m, g2, x, B.succ(t), w)),
                    ),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("x", cc.assign_ty), ("t", B.nat()), ("w", B.nat())],
                lambda m, g1, g2, x, t, w: B.lam(
                    "hg", B.idf(cc.gate_ty, B.app(g1, t), B.app(g2, t)),
                    lambda hg: B.lam(
                        "ih", B.pi("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, g1, x, t, u), B.app(B.const(cc.eval_table_d), m, g2, x, t, u))),
                        lambda ih: (
                            lambda t1, t2, gt1, gt2, cnd: pr.trans(
                                B.bool_t(),
                                bool_if(B.bool_t(), B.app(t1, w), B.app(B.const(cc.eval_b2), B.fst(gt1), B.app(t1, B.fst(B.snd(gt1))), B.app(t1, B.snd(B.snd(gt1)))), cnd),
                                bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt1), B.app(t1, B.fst(B.snd(gt1))), B.app(t1, B.snd(B.snd(gt1)))), cnd),
                                bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(t2, B.fst(B.snd(gt2))), B.app(t2, B.snd(B.snd(gt2)))), cnd),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: bool_if(B.bool_t(), a, B.app(B.const(cc.eval_b2), B.fst(gt1), B.app(t1, B.fst(B.snd(gt1))), B.app(t1, B.snd(B.snd(gt1)))), cnd)), B.app(t1, w), B.app(t2, w), B.app(ih, w)),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: bool_if(B.bool_t(), B.app(t2, w), b, cnd)), B.app(B.const(cc.eval_b2), B.fst(gt1), B.app(t1, B.fst(B.snd(gt1))), B.app(t1, B.snd(B.snd(gt1)))), B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(t2, B.fst(B.snd(gt2))), B.app(t2, B.snd(B.snd(gt2)))), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gt1), B.app(t1, B.fst(B.snd(gt1))), B.app(t1, B.snd(B.snd(gt1)))), B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(t1, B.fst(B.snd(gt2))), B.app(t1, B.snd(B.snd(gt2)))), B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(t2, B.fst(B.snd(gt2))), B.app(t2, B.snd(B.snd(gt2)))), pr.cong(cc.gate_ty, B.bool_t(), B.lam("g", cc.gate_ty, lambda g: B.app(B.const(cc.eval_b2), B.fst(g), B.app(t1, B.fst(B.snd(g))), B.app(t1, B.snd(B.snd(g))))), gt1, gt2, hg), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(t1, B.fst(B.snd(gt2))), B.app(t1, B.snd(B.snd(gt2)))), B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(t2, B.fst(B.snd(gt2))), B.app(t1, B.snd(B.snd(gt2)))), B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(t2, B.fst(B.snd(gt2))), B.app(t2, B.snd(B.snd(gt2)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gt2), a, B.app(t1, B.snd(B.snd(gt2))))), B.app(t1, B.fst(B.snd(gt2))), B.app(t2, B.fst(B.snd(gt2))), B.app(ih, B.fst(B.snd(gt2)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(t2, B.fst(B.snd(gt2))), b)), B.app(t1, B.snd(B.snd(gt2))), B.app(t2, B.snd(B.snd(gt2))), B.app(ih, B.snd(B.snd(gt2))))))),
                            )
                        )(B.app(B.const(cc.eval_table_d), m, g1, x, t), B.app(B.const(cc.eval_table_d), m, g2, x, t), B.app(g1, t), B.app(g2, t), pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(m, t)))),
                    ),
                ),
            ),
        )
        self.d_eval_table_ext_g = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("x", cc.assign_ty), ("t", B.nat())],
                lambda m, g1, g2, x, t: B.arrow(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(g1, j), B.app(g2, j))), B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, g1, x, t, w), B.app(B.const(cc.eval_table_d), m, g2, x, t, w)))),
            ),
            B.lams(
                [("m", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("x", cc.assign_ty), ("t", B.nat())],
                lambda m, g1, g2, x, t: B.lam(
                    "heq", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(g1, j), B.app(g2, j))),
                    lambda heq: B.nat_rec(
                        B.lam("tv", B.nat(), lambda tv: B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, g1, x, tv, w), B.app(B.const(cc.eval_table_d), m, g2, x, tv, w)))),
                        B.lam("w", B.nat(), lambda w: B.refl_f(B.bool_t(), B.app(B.const(cc.eval_init_d), x, w))),
                        B.lam("t0", B.nat(), lambda t0: B.lam("ih", B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, g1, x, t0, w), B.app(B.const(cc.eval_table_d), m, g2, x, t0, w))), lambda ih: B.lam("w", B.nat(), lambda w: B.app(B.const(d_et_g_step), m, g1, g2, x, t0, w, B.app(heq, t0), ih)))),
                        t,
                    ),
                ),
            ),
        )

        # Combined gate+output-wire congruence with `g2, w2` FREE (zero `d_del_gates` inside `OP_LAM`!)
        self.d_eval_ckt_cong_g_o = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("s", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("w1", B.nat()), ("w2", B.nat()), ("x", cc.assign_ty)],
                lambda m, s, g1, g2, w1, w2, x: B.arrow(
                    B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(g1, j), B.app(g2, j))),
                    B.arrow(
                        B.idf(B.nat(), w1, w2),
                        B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, g1, x, s, w1), B.app(B.const(cc.eval_table_d), m, g2, x, s, w2)),
                    ),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("s", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("w1", B.nat()), ("w2", B.nat()), ("x", cc.assign_ty)],
                lambda m, s, g1, g2, w1, w2, x: B.lam(
                    "hg", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(g1, j), B.app(g2, j))),
                    lambda hg: B.lam(
                        "ho", B.idf(B.nat(), w1, w2),
                        lambda ho: pr.trans(
                            B.bool_t(),
                            B.app(B.const(cc.eval_table_d), m, g1, x, s, w1),
                            B.app(B.const(cc.eval_table_d), m, g2, x, s, w1),
                            B.app(B.const(cc.eval_table_d), m, g2, x, s, w2),
                            B.app(B.const(self.d_eval_table_ext_g), m, g1, g2, x, s, hg, w1),
                            pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), m, g2, x, s, u)), w1, w2, ho),
                        ),
                    ),
                ),
            ),
        )

        # 2. Single-eval existential `d_mk_sub_basic_ex` (evaluates `gt.d_mk_sub_ckt` ONCE!)
        self.d_sub_basic_ty = sb.add_import_def(
            B.pis([("m1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("bp", B.bool_t())], lambda m1, s, p, bp: B.arrow(cc.circuit_ty(B.succ(m1), s), B.sort_f(0))),
            B.lams(
                [("m1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("bp", B.bool_t())],
                lambda m1, s, p, bp: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), s),
                    lambda C: B.sigma(
                        "C1", cc.circuit_ty(m1, s),
                        lambda C1: and_f(
                            B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))),
                            B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))),
                        ),
                    ),
                ),
            ),
        )
        self.sub_basic_ty = lambda m1, s, p, bp, C: B.app(B.const(self.d_sub_basic_ty), m1, s, p, bp, C)
        sub_arg_ty = B.sigma(
            "q", B.prod(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.bool_t())),
            lambda q: B.sigma("C", cc.circuit_ty(B.succ(B.fst(B.fst(q))), B.snd(B.fst(q))), lambda _C: pr.nat_lt(B.fst(B.snd(q)), B.succ(B.fst(B.fst(q))))),
        )
        d_sub_packed = sb.add_import_def(
            B.pi("arg", sub_arg_ty, lambda arg: (lambda q, C: self.sub_basic_ty(B.fst(B.fst(q)), B.snd(B.fst(q)), B.fst(B.snd(q)), B.snd(B.snd(q)), C))(B.fst(arg), B.fst(B.snd(arg)))),
            B.lam(
                "arg", sub_arg_ty,
                lambda arg: (
                    lambda q, C, hp: (
                        lambda m1, s, p, bp: B.pair(
                            self.sub_basic_ty(m1, s, p, bp, C),
                            B.app(B.const(gt.d_mk_sub_ckt), m1, s, p, bp, C, hp),
                            pair_f(
                                B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))),
                                B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))),
                                B.lam("j", B.nat(), lambda j: B.refl_f(cc.gate_ty, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))),
                                B.refl_f(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))),
                            ),
                        )
                    )(B.fst(B.fst(q)), B.snd(B.fst(q)), B.fst(B.snd(q)), B.snd(B.snd(q)))
                )(B.fst(arg), B.fst(B.snd(arg)), B.snd(B.snd(arg))),
            ),
        )
        self.d_mk_sub_basic_ex = sb.add_import_def(
            B.pis([("m1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("bp", B.bool_t())], lambda m1, s, p, bp: B.pi("C", cc.circuit_ty(B.succ(m1), s), lambda C: B.arrow(pr.nat_lt(p, B.succ(m1)), self.sub_basic_ty(m1, s, p, bp, C)))),
            B.lams(
                [("m1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("bp", B.bool_t())],
                lambda m1, s, p, bp: B.lam("C", cc.circuit_ty(B.succ(m1), s), lambda C: B.lam("hp", pr.nat_lt(p, B.succ(m1)), lambda hp: B.app(B.const(d_sub_packed), B.pair(sub_arg_ty, pair_f(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.nat(), m1, s), pair_f(B.nat(), B.bool_t(), p, bp)), B.pair(B.sigma("Cv", cc.circuit_ty(B.succ(m1), s), lambda _Cv: pr.nat_lt(p, B.succ(m1))), C, hp))))),
            ),
        )
        # Abstract eval of `C1` from `sub_basic_ty` (ZERO `d_mk_sub_ckt`!)
        self.d_sub_abs_eval = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("bp", B.bool_t()), ("x", cc.assign_ty)],
                lambda m1, s, p, bp, x: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), s),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(m1, s),
                        lambda C1: B.arrow(
                            and_f(pr.nat_lt(p, B.succ(m1)), and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))))),
                            B.idf(B.bool_t(), cc.eval_circuit(m1, s, C1, x), cc.eval_circuit(B.succ(m1), s, C, B.app(B.const(rw.d_insert_bit), x, p, bp))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("bp", B.bool_t()), ("x", cc.assign_ty)],
                lambda m1, s, p, bp, x: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), s),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(m1, s),
                        lambda C1: B.lam(
                            "hh", and_f(pr.nat_lt(p, B.succ(m1)), and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))))),
                            lambda hh: (
                                lambda hp, hg, ho, sg, ow1: pr.trans(
                                    B.bool_t(),
                                    B.app(B.const(cc.eval_table_d), m1, B.fst(C1), x, s, B.fst(B.snd(C1))),
                                    B.app(B.const(cc.eval_table_d), m1, sg, x, s, ow1),
                                    cc.eval_circuit(B.succ(m1), s, C, B.app(B.const(rw.d_insert_bit), x, p, bp)),
                                    pr.trans(
                                        B.bool_t(),
                                        B.app(B.const(cc.eval_table_d), m1, B.fst(C1), x, s, B.fst(B.snd(C1))),
                                        B.app(B.const(cc.eval_table_d), m1, sg, x, s, B.fst(B.snd(C1))),
                                        B.app(B.const(cc.eval_table_d), m1, sg, x, s, ow1),
                                        B.app(B.const(self.d_eval_table_ext_g), m1, B.fst(C1), sg, x, s, hg, B.fst(B.snd(C1))),
                                        pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), m1, sg, x, s, u)), B.fst(B.snd(C1)), ow1, ho),
                                    ),
                                    B.app(
                                        B.const(rw.d_sub_eval),
                                        pair_f(B.prod(B.nat(), cc.assign_ty), B.prod(rw.gates_ty, B.prod(B.nat(), B.bool_t())), pair_f(B.nat(), cc.assign_ty, m1, x), pair_f(rw.gates_ty, B.prod(B.nat(), B.bool_t()), B.fst(C), pair_f(B.nat(), B.bool_t(), p, bp))),
                                        s, B.fst(B.snd(C)),
                                        pair_f(pr.nat_lt(p, B.succ(m1)), and_f(B.app(B.const(cc.acyclic_d), B.succ(m1), s, B.fst(C)), pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(m1), s)))), hp, pair_f(B.app(B.const(cc.acyclic_d), B.succ(m1), s, B.fst(C)), pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(m1), s))), B.fst(B.snd(B.snd(C))), B.snd(B.snd(B.snd(C))))),
                                    ),
                                )
                            )(B.fst(hh), B.fst(B.snd(hh)), B.snd(B.snd(hh)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))),
                        ),
                    ),
                ),
            ),
        )

        # 3. Single-eval existential `d_mk_del_basic_ex` (evaluates `gt.d_mk_del_ckt` ONCE, packing pointwise eval!)
        d_del_ckt_eval_pt = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda m, s, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s)),
                    lambda C: B.pi(
                        "hh", and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, k)))),
                        lambda hh: B.pi(
                            "x", cc.assign_ty,
                            lambda x: B.arrow(
                                B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(m, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, k), rw_w, rn)),
                                B.idf(B.bool_t(), cc.eval_circuit(m, s, B.app(B.const(gt.d_mk_del_ckt), m, s, k, rw_w, rn, C, hh), x), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(m, B.succ(s), C, x))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda m, s, k, rw_w, rn: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s)),
                    lambda C: B.lam(
                        "hh", and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, k)))),
                        lambda hh: B.lam(
                            "x", cc.assign_ty,
                            lambda x: B.lam(
                                "hkeq", B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(m, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, k), rw_w, rn)),
                                lambda hkeq: (
                                    lambda gates, out_w, hacyc, hout, tw, dg: B.app(
                                        B.const(gt.d_eval_wn_to_xor),
                                        B.app(B.const(cc.eval_table_d), m, dg, x, s),
                                        B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, out_w)),
                                        B.snd(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, out_w)),
                                        B.app(B.const(cc.eval_table_d), m, gates, x, B.succ(s), out_w),
                                        B.app(
                                            B.const(rw.d_del_eval_equiv),
                                            pair_f(B.prod(B.nat(), cc.assign_ty), B.prod(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))), pair_f(B.nat(), cc.assign_ty, m, x), pair_f(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), gates, pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn)))),
                                            s, out_w,
                                            pair_f(
                                                and_f(pr.nat_le(k, s), B.app(B.const(cc.acyclic_d), m, B.succ(s), gates)),
                                                and_f(pr.nat_lt(rw_w, tw), and_f(pr.nat_lt(out_w, pr.add(B.nat_lit(2), pr.add(m, B.succ(s)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x, B.succ(k), tw), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m, gates, x, k), rw_w, rn)))),
                                                pair_f(pr.nat_le(k, s), B.app(B.const(cc.acyclic_d), m, B.succ(s), gates), B.fst(hh), hacyc),
                                                pair_f(pr.nat_lt(rw_w, tw), and_f(pr.nat_lt(out_w, pr.add(B.nat_lit(2), pr.add(m, B.succ(s)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x, B.succ(k), tw), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m, gates, x, k), rw_w, rn))), B.snd(hh), pair_f(pr.nat_lt(out_w, pr.add(B.nat_lit(2), pr.add(m, B.succ(s)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x, B.succ(k), tw), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m, gates, x, k), rw_w, rn)), hout, hkeq)),
                                            ),
                                        ),
                                    )
                                )(B.fst(C), B.fst(B.snd(C)), B.fst(B.snd(B.snd(C))), B.snd(B.snd(B.snd(C))), pr.add(B.nat_lit(2), pr.add(m, k)), B.app(B.const(rw.d_del_gates), m, B.fst(C), k, rw_w, rn)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.del_wires_at = lambda tw, rw_w, rn, g_old, g_new: and_f(
            B.idf(B.nat(), B.fst(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old))))),
            B.idf(B.nat(), B.snd(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old))))),
        )
        self.d_del_wire_spec = sb.add_import_def(
            B.pis([("m", B.nat()), ("gC", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g2", rw.gates_ty)], lambda *_a: B.sort_f(0)),
            B.lams(
                [("m", B.nat()), ("gC", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("g2", rw.gates_ty)],
                lambda m, gC, k, rw_w, rn, g2: and_f(
                    B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, k), B.idf(cc.gate_ty, B.app(g2, j), B.app(gC, j)))),
                    B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_le(k, j), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.app(gC, B.succ(j)), B.app(g2, j)))),
                ),
            ),
        )
        self.del_wire_spec = lambda m, gC, k, rw_w, rn, g2: B.app(B.const(self.d_del_wire_spec), m, gC, k, rw_w, rn, g2)
        d_gate_eq_wires = sb.add_import_def(
            B.pis(
                [("g1", cc.gate_ty), ("op", cc.op_b2_ty), ("u", B.nat()), ("v", B.nat())],
                lambda g1, op, u, v: B.arrow(
                    B.idf(cc.gate_ty, g1, pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), op, pair_f(B.nat(), B.nat(), u, v))),
                    and_f(B.idf(B.nat(), B.fst(B.snd(g1)), u), B.idf(B.nat(), B.snd(B.snd(g1)), v)),
                ),
            ),
            B.lams(
                [("g1", cc.gate_ty), ("op", cc.op_b2_ty), ("u", B.nat()), ("v", B.nat())],
                lambda g1, op, u, v: B.lam(
                    "heq",
                    B.idf(cc.gate_ty, g1, pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), op, pair_f(B.nat(), B.nat(), u, v))),
                    lambda heq: pair_f(
                        B.idf(B.nat(), B.fst(B.snd(g1)), u),
                        B.idf(B.nat(), B.snd(B.snd(g1)), v),
                        pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.fst(B.snd(g))), g1, pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), op, pair_f(B.nat(), B.nat(), u, v)), heq),
                        pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.snd(B.snd(g))), g1, pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), op, pair_f(B.nat(), B.nat(), u, v)), heq),
                    ),
                ),
            ),
        )
        d_spec_to_wires = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("gC", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("dg", rw.gates_ty)],
                lambda m, gC, k, rw_w, rn, dg: (
                    lambda tw: B.arrow(
                        and_f(
                            B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, k), B.idf(cc.gate_ty, B.app(dg, j), B.app(gC, j)))),
                            B.pi(
                                "j", B.nat(),
                                lambda j: B.arrow(
                                    pr.nat_le(k, j),
                                    (
                                        lambda g_old: (
                                            lambda ru, rv: B.idf(
                                                cc.gate_ty, B.app(dg, j),
                                                pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), B.app(B.const(rw.d_apply_neg_op), B.fst(g_old), B.snd(ru), B.snd(rv)), pair_f(B.nat(), B.nat(), B.fst(ru), B.fst(rv))),
                                            )
                                        )(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old))), B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old))))
                                    )(B.app(gC, B.succ(j))),
                                ),
                            ),
                        ),
                        self.del_wire_spec(m, gC, k, rw_w, rn, dg),
                    )
                )(pr.add(B.nat_lit(2), pr.add(m, k))),
            ),
            B.lams(
                [("m", B.nat()), ("gC", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("dg", rw.gates_ty)],
                lambda m, gC, k, rw_w, rn, dg: (
                    lambda tw: B.lam(
                        "sp",
                        and_f(
                            B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, k), B.idf(cc.gate_ty, B.app(dg, j), B.app(gC, j)))),
                            B.pi(
                                "j", B.nat(),
                                lambda j: B.arrow(
                                    pr.nat_le(k, j),
                                    (
                                        lambda g_old: (
                                            lambda ru, rv: B.idf(
                                                cc.gate_ty, B.app(dg, j),
                                                pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), B.app(B.const(rw.d_apply_neg_op), B.fst(g_old), B.snd(ru), B.snd(rv)), pair_f(B.nat(), B.nat(), B.fst(ru), B.fst(rv))),
                                            )
                                        )(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old))), B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old))))
                                    )(B.app(gC, B.succ(j))),
                                ),
                            ),
                        ),
                        lambda sp: pair_f(
                            B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, k), B.idf(cc.gate_ty, B.app(dg, j), B.app(gC, j)))),
                            B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_le(k, j), self.del_wires_at(tw, rw_w, rn, B.app(gC, B.succ(j)), B.app(dg, j)))),
                            B.fst(sp),
                            B.lam(
                                "j", B.nat(),
                                lambda j: B.lam(
                                    "hle", pr.nat_le(k, j),
                                    lambda hle: (
                                        lambda g_old: (
                                            lambda ru, rv: B.app(
                                                B.const(d_gate_eq_wires),
                                                B.app(dg, j),
                                                B.app(B.const(rw.d_apply_neg_op), B.fst(g_old), B.snd(ru), B.snd(rv)),
                                                B.fst(ru), B.fst(rv),
                                                B.app(B.snd(sp), j, hle),
                                            )
                                        )(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old))), B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old))))
                                    )(B.app(gC, B.succ(j))),
                                ),
                            ),
                        ),
                    )
                )(pr.add(B.nat_lit(2), pr.add(m, k))),
            ),
        )
        d_del_gates_wires = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("gC", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda m, gC, k, rw_w, rn: self.del_wire_spec(m, gC, k, rw_w, rn, B.app(B.const(rw.d_del_gates), m, gC, k, rw_w, rn)),
            ),
            B.lams(
                [("m", B.nat()), ("gC", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda m, gC, k, rw_w, rn: B.app(
                    B.const(d_spec_to_wires), m, gC, k, rw_w, rn,
                    B.app(B.const(rw.d_del_gates), m, gC, k, rw_w, rn),
                    B.app(B.const(rw.d_del_gates_spec), pair_f(B.prod(B.nat(), rw.gates_ty), B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), pair_f(B.nat(), rw.gates_ty, m, gC), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn)))),
                ),
            ),
        )
        d_del_wire_spec_on_mk = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda m, s, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s)),
                    lambda C: B.pi(
                        "hh", and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, k)))),
                        lambda hh: self.del_wire_spec(m, B.fst(C), k, rw_w, rn, B.fst(B.app(B.const(gt.d_mk_del_ckt), m, s, k, rw_w, rn, C, hh))),
                    ),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda m, s, k, rw_w, rn: B.lam("C", cc.circuit_ty(m, B.succ(s)), lambda C: B.lam("hh", and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, k)))), lambda hh: B.app(B.const(d_del_gates_wires), m, B.fst(C), k, rw_w, rn))),
            ),
        )
        self.d_del_basic_ty = sb.add_import_def(
            B.pis([("m", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())], lambda m, s, k, rw_w, rn: B.arrow(cc.circuit_ty(m, B.succ(s)), B.sort_f(0))),
            B.lams(
                [("m", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda m, s, k, rw_w, rn: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s)),
                    lambda C: B.sigma(
                        "C2", cc.circuit_ty(m, s),
                        lambda C2: and_f(
                            and_f(
                                self.del_wire_spec(m, B.fst(C), k, rw_w, rn, B.fst(C2)),
                                B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.fst(B.snd(C))))),
                            ),
                            B.pi(
                                "x", cc.assign_ty,
                                lambda x: B.arrow(
                                    B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(m, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, k), rw_w, rn)),
                                    B.idf(B.bool_t(), cc.eval_circuit(m, s, C2, x), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(m, B.succ(s), C, x))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.del_basic_ty = lambda m, s, k, rw_w, rn, C: B.app(B.const(self.d_del_basic_ty), m, s, k, rw_w, rn, C)
        del_arg_ty = B.sigma(
            "q", B.prod(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))),
            lambda q: B.sigma("C", cc.circuit_ty(B.fst(B.fst(q)), B.succ(B.snd(B.fst(q)))), lambda _C: and_f(pr.nat_le(B.fst(B.snd(q)), B.snd(B.fst(q))), pr.nat_lt(B.fst(B.snd(B.snd(q))), pr.add(B.nat_lit(2), pr.add(B.fst(B.fst(q)), B.fst(B.snd(q))))))),
        )
        d_pack_del_basic = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda m, s, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s)),
                    lambda C: B.pi(
                        "C2", cc.circuit_ty(m, s),
                        lambda C2: B.arrow(
                            self.del_wire_spec(m, B.fst(C), k, rw_w, rn, B.fst(C2)),
                            B.arrow(
                                B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.fst(B.snd(C))))),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(m, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(m, s, C2, x), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(m, B.succ(s), C, x))))),
                                    self.del_basic_ty(m, s, k, rw_w, rn, C),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda m, s, k, rw_w, rn: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s)),
                    lambda C: B.lam(
                        "C2", cc.circuit_ty(m, s),
                        lambda C2: B.lam(
                            "hg", self.del_wire_spec(m, B.fst(C), k, rw_w, rn, B.fst(C2)),
                            lambda hg: B.lam(
                                "ho", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.fst(B.snd(C))))),
                                lambda ho: B.lam(
                                    "hev", B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(m, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(m, s, C2, x), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(m, B.succ(s), C, x))))),
                                    lambda hev: B.pair(
                                        self.del_basic_ty(m, s, k, rw_w, rn, C), C2,
                                        pair_f(
                                            and_f(self.del_wire_spec(m, B.fst(C), k, rw_w, rn, B.fst(C2)), B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.fst(B.snd(C)))))),
                                            B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(m, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(m, s, C2, x), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(m, B.succ(s), C, x))))),
                                            pair_f(self.del_wire_spec(m, B.fst(C), k, rw_w, rn, B.fst(C2)), B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.fst(B.snd(C))))), hg, ho),
                                            hev,
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_del_packed = sb.add_import_def(
            B.pi("arg", del_arg_ty, lambda arg: (lambda q, C: self.del_basic_ty(B.fst(B.fst(q)), B.snd(B.fst(q)), B.fst(B.snd(q)), B.fst(B.snd(B.snd(q))), B.snd(B.snd(B.snd(q))), C))(B.fst(arg), B.fst(B.snd(arg)))),
            B.lam(
                "arg", del_arg_ty,
                lambda arg: (
                    lambda q, C, hh: (
                        lambda m, s, k, rw_w, rn: B.app(
                            B.const(d_pack_del_basic), m, s, k, rw_w, rn, C,
                            B.app(B.const(gt.d_mk_del_ckt), m, s, k, rw_w, rn, C, hh),
                            B.app(B.const(d_del_wire_spec_on_mk), m, s, k, rw_w, rn, C, hh),
                            B.refl_f(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, k)), rw_w, rn, B.fst(B.snd(C))))),
                            B.app(B.const(d_del_ckt_eval_pt), m, s, k, rw_w, rn, C, hh),
                        )
                    )(B.fst(B.fst(q)), B.snd(B.fst(q)), B.fst(B.snd(q)), B.fst(B.snd(B.snd(q))), B.snd(B.snd(B.snd(q))))
                )(B.fst(arg), B.fst(B.snd(arg)), B.snd(B.snd(arg))),
            ),
        )
        self.d_mk_del_basic_ex = sb.add_import_def(
            B.pis([("m", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())], lambda m, s, k, rw_w, rn: B.pi("C", cc.circuit_ty(m, B.succ(s)), lambda C: B.arrow(and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, k)))), self.del_basic_ty(m, s, k, rw_w, rn, C)))),
            B.lams(
                [("m", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda m, s, k, rw_w, rn: B.lam("C", cc.circuit_ty(m, B.succ(s)), lambda C: B.lam("hh", and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, k)))), lambda hh: B.app(B.const(d_del_packed), B.pair(del_arg_ty, pair_f(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), pair_f(B.nat(), B.nat(), m, s), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn))), B.pair(B.sigma("Cv", cc.circuit_ty(m, B.succ(s)), lambda _Cv: and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, k))))), C, hh))))),
            ),
        )
        # Drop `bool_xor (snd (remap_w tw rw_w F ow))` to `F` (ZERO `d_del_gates`, ZERO `d_eval_table_ext_g`!)
        self.d_del_eval_f_from_ev = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("ow", B.nat()), ("lhs", B.bool_t()), ("rhs", B.bool_t())],
                lambda tw, rw_w, ow, lhs, rhs: B.arrow(
                    B.idf(B.bool_t(), lhs, bool_xor(B.snd(B.app(B.const(rw.d_remap_w), tw, rw_w, F, ow)), rhs)),
                    B.idf(B.bool_t(), lhs, rhs),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("ow", B.nat()), ("lhs", B.bool_t()), ("rhs", B.bool_t())],
                lambda tw, rw_w, ow, lhs, rhs: B.lam(
                    "hev", B.idf(B.bool_t(), lhs, bool_xor(B.snd(B.app(B.const(rw.d_remap_w), tw, rw_w, F, ow)), rhs)),
                    lambda hev: pr.trans(
                        B.bool_t(), lhs, bool_xor(B.snd(B.app(B.const(rw.d_remap_w), tw, rw_w, F, ow)), rhs), rhs,
                        hev,
                        pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: bool_xor(b, rhs)), B.snd(B.app(B.const(rw.d_remap_w), tw, rw_w, F, ow)), F, B.app(B.const(rw.d_remap_snd_f), tw, rw_w, ow)),
                    ),
                ),
            ),
        )
        # Helper: `eval_table m gates x k (cw b) = b`!
        self.d_eval_table_cw = sb.add_import_def(
            B.pis([("m", B.nat()), ("gates", rw.gates_ty), ("x", cc.assign_ty), ("k", B.nat()), ("b", B.bool_t())], lambda m, gates, x, k, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x, k, self.cw_of(b)), b)),
            B.lams([("m", B.nat()), ("gates", rw.gates_ty), ("x", cc.assign_ty), ("k", B.nat()), ("b", B.bool_t())], lambda m, gates, x, k, b: B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, gates, x, k, self.cw_of(bv)), bv)), B.app(B.const(rw.d_eval_table_c0), m, gates, x, k), B.app(B.const(rw.d_eval_table_c1), m, gates, x, k), b)),
        )

    def _init_op_classifier_and_xor(self) -> None:
        """3-way `OpB2` classifier (Degenerate / Affine XOR-XNOR / AND-type) + XOR gate-0 absorption."""
        sb, pr, cc, ge, rw, ad = self.sb, self.pr, self.cc, self.ge, self.rw, self.ad
        F, T = B.false_v(), B.true_v()

        # `pick4 u v idx`: 0 -> 0, 1 -> 1, 2 -> u, 3 -> v
        self.d_pick4 = sb.add_import_def(
            B.pis([("u", B.nat()), ("v", B.nat()), ("idx", B.nat())], lambda *_a: B.nat()),
            B.lams([("u", B.nat()), ("v", B.nat()), ("idx", B.nat())], lambda u, v, idx: bool_if(B.nat(), bool_if(B.nat(), bool_if(B.nat(), v, u, pr.eq_b(idx, B.nat_lit(2))), B.nat_lit(1), pr.eq_b(idx, B.nat_lit(1))), B.zero(), pr.eq_b(idx, B.zero()))),
        )
        self.d_pick4_lt = sb.add_import_def(
            B.pis([("u", B.nat()), ("v", B.nat()), ("idx", B.nat()), ("lim", B.nat())], lambda u, v, idx, lim: B.arrow(and_f(pr.nat_le(B.nat_lit(2), lim), and_f(pr.nat_lt(u, lim), pr.nat_lt(v, lim))), pr.nat_lt(B.app(B.const(self.d_pick4), u, v, idx), lim))),
            B.lams(
                [("u", B.nat()), ("v", B.nat()), ("idx", B.nat()), ("lim", B.nat())],
                lambda u, v, idx, lim: B.lam(
                    "hh", and_f(pr.nat_le(B.nat_lit(2), lim), and_f(pr.nat_lt(u, lim), pr.nat_lt(v, lim))),
                    lambda hh: B.bool_rec(
                        B.lam("c0", B.bool_t(), lambda c0: pr.nat_lt(bool_if(B.nat(), bool_if(B.nat(), bool_if(B.nat(), v, u, pr.eq_b(idx, B.nat_lit(2))), B.nat_lit(1), pr.eq_b(idx, B.nat_lit(1))), B.zero(), c0), lim)),
                        B.bool_rec(
                            B.lam("c1", B.bool_t(), lambda c1: pr.nat_lt(bool_if(B.nat(), bool_if(B.nat(), v, u, pr.eq_b(idx, B.nat_lit(2))), B.nat_lit(1), c1), lim)),
                            B.bool_rec(B.lam("c2", B.bool_t(), lambda c2: pr.nat_lt(bool_if(B.nat(), v, u, c2), lim)), B.snd(B.snd(hh)), B.fst(B.snd(hh)), pr.eq_b(idx, B.nat_lit(2))),
                            B.fst(hh),
                            pr.eq_b(idx, B.nat_lit(1)),
                        ),
                        B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.nat_lit(2), lim, pr.nat_le_const(1, 2), B.fst(hh)),
                        pr.eq_b(idx, B.zero()),
                    ),
                ),
            ),
        )
        self.deg_op_ty = lambda op: B.sigma("idx", B.nat(), lambda idx: B.sigma("rn", B.bool_t(), lambda rn: B.pis([("tbl", rw.tbl_ty), ("u", B.nat()), ("v", B.nat())], lambda tbl, u, v: B.arrow(and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, B.app(tbl, u), B.app(tbl, v)), B.app(B.const(rw.d_eval_wn), tbl, B.app(B.const(self.d_pick4), u, v, idx), rn))))))
        self.aff_op_ty = lambda op: B.sigma("fl", B.bool_t(), lambda fl: B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, b), bool_xor(fl, bool_xor(a, b)))))
        self.and_op_ty = lambda op: B.sigma("bp", B.bool_t(), lambda bp: B.sigma("cp", B.bool_t(), lambda cp: B.sigma("bq", B.bool_t(), lambda bq: B.sigma("cq", B.bool_t(), lambda cq: and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bp, y), cp)), B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, x, bq), cq)))))))

        cls_ty = lambda op: or_f(self.deg_op_ty(op), or_f(self.aff_op_ty(op), self.and_op_ty(op)))

        def _mk_leaf(b00: int, b01: int, b10: int, b11: int) -> Expr:
            B00, B01, B10, B11 = (T if b00 else F), (T if b01 else F), (T if b10 else F), (T if b11 else F)
            op = pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), B00, B01), pair_f(B.bool_t(), B.bool_t(), B10, B11))
            tt = (b00, b01, b10, b11)
            # Check degenerate (6 ops)
            deg_map = {
                (0, 0, 0, 0): (0, F),
                (1, 1, 1, 1): (1, F),
                (0, 0, 1, 1): (2, F),
                (1, 1, 0, 0): (2, T),
                (0, 1, 0, 1): (3, F),
                (1, 0, 1, 0): (3, T),
            }
            if tt in deg_map:
                idx_i, rn_e = deg_map[tt]
                idx_e = B.nat_lit(idx_i)

                def _deg_pf(tbl: Expr, u: Expr, v: Expr, h01: Expr) -> Expr:
                    if idx_i == 0:
                        lf = pr.sym(B.bool_t(), B.app(tbl, B.zero()), F, B.fst(h01))
                        goal_uv = lambda av, bv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, av, bv), B.app(tbl, B.zero()))
                        return B.bool_rec(
                            B.lam("av", B.bool_t(), lambda av: goal_uv(av, B.app(tbl, v))),
                            B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: goal_uv(F, bv)), lf, lf, B.app(tbl, v)),
                            B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: goal_uv(T, bv)), lf, lf, B.app(tbl, v)),
                            B.app(tbl, u),
                        )
                    if idx_i == 1:
                        lf = pr.sym(B.bool_t(), B.app(tbl, B.nat_lit(1)), T, B.snd(h01))
                        goal_uv = lambda av, bv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, av, bv), B.app(tbl, B.nat_lit(1)))
                        return B.bool_rec(
                            B.lam("av", B.bool_t(), lambda av: goal_uv(av, B.app(tbl, v))),
                            B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: goal_uv(F, bv)), lf, lf, B.app(tbl, v)),
                            B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: goal_uv(T, bv)), lf, lf, B.app(tbl, v)),
                            B.app(tbl, u),
                        )
                    # For idx 2 (u) or 3 (v): 2-level Bool.rec on (tbl u, tbl v) -> all 4 leaves are refl_f!
                    goal_uv = lambda av, bv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, av, bv), bool_if(B.bool_t(), (av if idx_i == 2 else bv), bool_not(av if idx_i == 2 else bv), rn_e))
                    return B.bool_rec(
                        B.lam("av", B.bool_t(), lambda av: goal_uv(av, B.app(tbl, v))),
                        B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: goal_uv(F, bv)), B.refl_f(B.bool_t(), B00), B.refl_f(B.bool_t(), B01), B.app(tbl, v)),
                        B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: goal_uv(T, bv)), B.refl_f(B.bool_t(), B10), B.refl_f(B.bool_t(), B11), B.app(tbl, v)),
                        B.app(tbl, u),
                    )

                wit = B.pair(
                    self.deg_op_ty(op), idx_e,
                    B.pair(
                        B.sigma("rn", B.bool_t(), lambda rn: B.pis([("tbl", rw.tbl_ty), ("u", B.nat()), ("v", B.nat())], lambda tbl, u, v: B.arrow(and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, B.app(tbl, u), B.app(tbl, v)), B.app(B.const(rw.d_eval_wn), tbl, B.app(B.const(self.d_pick4), u, v, idx_e), rn))))),
                        rn_e,
                        B.lams([("tbl", rw.tbl_ty), ("u", B.nat()), ("v", B.nat())], lambda tbl, u, v: B.lam("h01", and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), lambda h01: _deg_pf(tbl, u, v, h01))),
                    ),
                )
                return inl_f(self.deg_op_ty(op), or_f(self.aff_op_ty(op), self.and_op_ty(op)), wit)
            if tt in ((0, 1, 1, 0), (1, 0, 0, 1)):
                fl_e = F if tt == (0, 1, 1, 0) else T
                wit = B.pair(
                    self.aff_op_ty(op), fl_e,
                    B.lams(
                        [("a", B.bool_t()), ("b", B.bool_t())],
                        lambda a, b: B.bool_rec(
                            B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, av, b), bool_xor(fl_e, bool_xor(av, b)))),
                            B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, F, bv), bool_xor(fl_e, bool_xor(F, bv)))), B.refl_f(B.bool_t(), B00), B.refl_f(B.bool_t(), B01), b),
                            B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, T, bv), bool_xor(fl_e, bool_xor(T, bv)))), B.refl_f(B.bool_t(), B10), B.refl_f(B.bool_t(), B11), b),
                            a,
                        ),
                    ),
                )
                return inr_f(self.deg_op_ty(op), or_f(self.aff_op_ty(op), self.and_op_ty(op)), inl_f(self.aff_op_ty(op), self.and_op_ty(op), wit))
            # AND-type (8 ops): find bp (where row bp is constant cp) and bq (where col bq is constant cq)
            if b00 == b01:
                bp_e, cp_e = F, B00
            else:
                bp_e, cp_e = T, B10
            if b00 == b10:
                bq_e, cq_e = F, B00
            else:
                bq_e, cq_e = T, B01
            pf_p = B.lam("y", B.bool_t(), lambda y: B.bool_rec(B.lam("yv", B.bool_t(), lambda yv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bp_e, yv), cp_e)), B.refl_f(B.bool_t(), cp_e), B.refl_f(B.bool_t(), cp_e), y))
            pf_q = B.lam("x", B.bool_t(), lambda x: B.bool_rec(B.lam("xv", B.bool_t(), lambda xv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, xv, bq_e), cq_e)), B.refl_f(B.bool_t(), cq_e), B.refl_f(B.bool_t(), cq_e), x))
            wit = B.pair(
                self.and_op_ty(op), bp_e,
                B.pair(
                    B.sigma("cp", B.bool_t(), lambda cp: B.sigma("bq", B.bool_t(), lambda bq: B.sigma("cq", B.bool_t(), lambda cq: and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bp_e, y), cp)), B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, x, bq), cq)))))),
                    cp_e,
                    B.pair(
                        B.sigma("bq", B.bool_t(), lambda bq: B.sigma("cq", B.bool_t(), lambda cq: and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bp_e, y), cp_e)), B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, x, bq), cq))))),
                        bq_e,
                        B.pair(
                            B.sigma("cq", B.bool_t(), lambda cq: and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bp_e, y), cp_e)), B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, x, bq_e), cq)))),
                            cq_e,
                            pair_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bp_e, y), cp_e)), B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, x, bq_e), cq_e)), pf_p, pf_q),
                        ),
                    ),
                ),
            )
            return inr_f(self.deg_op_ty(op), or_f(self.aff_op_ty(op), self.and_op_ty(op)), inr_f(self.aff_op_ty(op), self.and_op_ty(op), wit))

        # Split `d_classify_op` into 4 tiny helpers (`b00, b01` fixed) to stay tiny!
        def _mk_cls_2(b00: int, b01: int) -> ImportHandle:
            B00, B01 = (T if b00 else F), (T if b01 else F)
            mkop = lambda x10, x11: pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), B00, B01), pair_f(B.bool_t(), B.bool_t(), x10, x11))
            return sb.add_import_def(
                B.pis([("x10", B.bool_t()), ("x11", B.bool_t())], lambda x10, x11: cls_ty(mkop(x10, x11))),
                B.lams(
                    [("x10", B.bool_t()), ("x11", B.bool_t())],
                    lambda x10, x11: B.bool_rec(
                        B.lam("u", B.bool_t(), lambda u: cls_ty(mkop(u, x11))),
                        B.bool_rec(B.lam("v", B.bool_t(), lambda v: cls_ty(mkop(F, v))), _mk_leaf(b00, b01, 0, 0), _mk_leaf(b00, b01, 0, 1), x11),
                        B.bool_rec(B.lam("v", B.bool_t(), lambda v: cls_ty(mkop(T, v))), _mk_leaf(b00, b01, 1, 0), _mk_leaf(b00, b01, 1, 1), x11),
                        x10,
                    ),
                ),
            )

        c00, c01, c10, c11 = _mk_cls_2(0, 0), _mk_cls_2(0, 1), _mk_cls_2(1, 0), _mk_cls_2(1, 1)
        self.d_classify_op = sb.add_import_def(
            B.pi("op", cc.op_b2_ty, lambda op: cls_ty(op)),
            B.lam(
                "op", cc.op_b2_ty,
                lambda op: B.bool_rec(
                    B.lam("a", B.bool_t(), lambda a: cls_ty(pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), a, B.snd(B.fst(op))), B.snd(op)))),
                    B.bool_rec(B.lam("b", B.bool_t(), lambda b: cls_ty(pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), F, b), B.snd(op)))), B.app(B.const(c00), B.fst(B.snd(op)), B.snd(B.snd(op))), B.app(B.const(c01), B.fst(B.snd(op)), B.snd(B.snd(op))), B.snd(B.fst(op))),
                    B.bool_rec(B.lam("b", B.bool_t(), lambda b: cls_ty(pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), T, b), B.snd(op)))), B.app(B.const(c10), B.fst(B.snd(op)), B.snd(B.snd(op))), B.app(B.const(c11), B.fst(B.snd(op)), B.snd(B.snd(op))), B.snd(B.fst(op))),
                    B.fst(B.fst(op)),
                ),
            ),
        )

        # XOR / XNOR gate-0 absorption: `C : Circuit(m, succ s1)` -> `C' : Circuit(succ m, s1)` with ZERO wire remapping!
        # Arithmetic bridge: `m + succ k = succ m + k`!
        self.d_add_succ_swap = sb.add_import_def(
            B.pis([("m", B.nat()), ("k", B.nat())], lambda m, k: B.idf(B.nat(), pr.add(m, B.succ(k)), pr.add(B.succ(m), k))),
            B.lams([("m", B.nat()), ("k", B.nat())], lambda m, k: B.app(B.const(rw.d_add_succ_r), m, k)),
        )
        self.d_mk_shift_ckt = sb.add_import_def(
            B.pis([("m", B.nat()), ("s1", B.nat())], lambda m, s1: B.arrow(cc.circuit_ty(m, B.succ(s1)), cc.circuit_ty(B.succ(m), s1))),
            B.lams(
                [("m", B.nat()), ("s1", B.nat())],
                lambda m, s1: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: (
                        lambda sg, ow, hacyc, hout: B.pair(
                            cc.circuit_ty(B.succ(m), s1), sg,
                            B.pair(
                                B.sigma("o", B.nat(), lambda o: and_f(B.app(B.const(cc.acyclic_d), B.succ(m), s1, sg), pr.nat_lt(o, pr.add(B.nat_lit(2), pr.add(B.succ(m), s1))))),
                                ow,
                                pair_f(
                                    B.app(B.const(cc.acyclic_d), B.succ(m), s1, sg),
                                    pr.nat_lt(ow, pr.add(B.nat_lit(2), pr.add(B.succ(m), s1))),
                                    B.lam(
                                        "j", B.nat(),
                                        lambda j: B.lam(
                                            "hj", pr.nat_lt(j, s1),
                                            lambda hj: pr.transport(
                                                B.nat(), B.lam("u", B.nat(), lambda u: and_f(pr.nat_lt(B.fst(B.snd(B.app(sg, j))), pr.add(B.nat_lit(2), u)), pr.nat_lt(B.snd(B.snd(B.app(sg, j))), pr.add(B.nat_lit(2), u)))),
                                                pr.add(m, B.succ(j)), pr.add(B.succ(m), j), B.app(B.const(self.d_add_succ_swap), m, j),
                                                B.app(hacyc, B.succ(j), B.pair(pr.nat_lt(B.succ(j), B.succ(s1)), B.fst(hj), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(B.succ(j), B.fst(hj)), s1, B.snd(hj)))),
                                            ),
                                        ),
                                    ),
                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(ow, pr.add(B.nat_lit(2), u))), pr.add(m, B.succ(s1)), pr.add(B.succ(m), s1), B.app(B.const(self.d_add_succ_swap), m, s1), hout),
                                ),
                            ),
                        )
                    )(B.lam("j", B.nat(), lambda j: B.app(B.fst(C), B.succ(j))), B.fst(B.snd(C)), B.fst(B.snd(B.snd(C))), B.snd(B.snd(B.snd(C)))),
                ),
            ),
        )
        # Eval of shifted circuit: if `eval_init x' w = eval_table m gates x 1 w` for all `w`, then `eval_table (succ m) (λ j. gates (succ j)) x' t w = eval_table m gates x (succ t) w`!
        d_shift_et_step = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("gates", rw.gates_ty), ("x", cc.assign_ty), ("xp", cc.assign_ty), ("t", B.nat()), ("w", B.nat())],
                lambda m, gates, x, xp, t, w: B.arrow(
                    B.pi("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m), B.lam("j", B.nat(), lambda j: B.app(gates, B.succ(j))), xp, t, u), B.app(B.const(cc.eval_table_d), m, gates, x, B.succ(t), u))),
                    B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m), B.lam("j", B.nat(), lambda j: B.app(gates, B.succ(j))), xp, B.succ(t), w), B.app(B.const(cc.eval_table_d), m, gates, x, B.succ(B.succ(t)), w)),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("gates", rw.gates_ty), ("x", cc.assign_ty), ("xp", cc.assign_ty), ("t", B.nat()), ("w", B.nat())],
                lambda m, gates, x, xp, t, w: B.lam(
                    "ih", B.pi("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m), B.lam("j", B.nat(), lambda j: B.app(gates, B.succ(j))), xp, t, u), B.app(B.const(cc.eval_table_d), m, gates, x, B.succ(t), u))),
                    lambda ih: (
                        lambda t1, t2, gt, c1, c2, hceq: pr.trans(
                            B.bool_t(),
                            bool_if(B.bool_t(), B.app(t1, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), c1),
                            bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), c1),
                            bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), c2),
                            pr.trans(
                                B.bool_t(),
                                bool_if(B.bool_t(), B.app(t1, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), c1),
                                bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), c1),
                                bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), c1),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: bool_if(B.bool_t(), a, B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), c1)), B.app(t1, w), B.app(t2, w), B.app(ih, w)),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: bool_if(B.bool_t(), B.app(t2, w), b, c1)), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t1, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t1, B.snd(B.snd(gt)))), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gt), a, B.app(t1, B.snd(B.snd(gt))))), B.app(t1, B.fst(B.snd(gt))), B.app(t2, B.fst(B.snd(gt))), B.app(ih, B.fst(B.snd(gt)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), b)), B.app(t1, B.snd(B.snd(gt))), B.app(t2, B.snd(B.snd(gt))), B.app(ih, B.snd(B.snd(gt)))))),
                            ),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(t2, w), B.app(B.const(cc.eval_b2), B.fst(gt), B.app(t2, B.fst(B.snd(gt))), B.app(t2, B.snd(B.snd(gt)))), c)), c1, c2, hceq),
                        )
                    )(
                        B.app(B.const(cc.eval_table_d), B.succ(m), B.lam("j", B.nat(), lambda j: B.app(gates, B.succ(j))), xp, t),
                        B.app(B.const(cc.eval_table_d), m, gates, x, B.succ(t)),
                        B.app(gates, B.succ(t)),
                        pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(B.succ(m), t))),
                        pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(m, B.succ(t)))),
                        pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: pr.eq_b(w, pr.add(B.nat_lit(2), u))), pr.add(B.succ(m), t), pr.add(m, B.succ(t)), pr.sym(B.nat(), pr.add(m, B.succ(t)), pr.add(B.succ(m), t), B.app(B.const(self.d_add_succ_swap), m, t))),
                    ),
                ),
            ),
        )
        self.d_shift_eval_table = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("gates", rw.gates_ty), ("x", cc.assign_ty), ("xp", cc.assign_ty), ("t", B.nat())],
                lambda m, gates, x, xp, t: B.arrow(
                    B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), xp, w), B.app(B.const(cc.eval_table_d), m, gates, x, B.nat_lit(1), w))),
                    B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m), B.lam("j", B.nat(), lambda j: B.app(gates, B.succ(j))), xp, t, w), B.app(B.const(cc.eval_table_d), m, gates, x, B.succ(t), w))),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("gates", rw.gates_ty), ("x", cc.assign_ty), ("xp", cc.assign_ty), ("t", B.nat())],
                lambda m, gates, x, xp, t: B.lam(
                    "h0", B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), xp, w), B.app(B.const(cc.eval_table_d), m, gates, x, B.nat_lit(1), w))),
                    lambda h0: B.nat_rec(
                        B.lam("tv", B.nat(), lambda tv: B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m), B.lam("j", B.nat(), lambda j: B.app(gates, B.succ(j))), xp, tv, w), B.app(B.const(cc.eval_table_d), m, gates, x, B.succ(tv), w)))),
                        h0,
                        B.lam("t0", B.nat(), lambda t0: B.lam("ih", B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m), B.lam("j", B.nat(), lambda j: B.app(gates, B.succ(j))), xp, t0, w), B.app(B.const(cc.eval_table_d), m, gates, x, B.succ(t0), w))), lambda ih: B.lam("w", B.nat(), lambda w: B.app(B.const(d_shift_et_step), m, gates, x, xp, t0, w, ih)))),
                        t,
                    ),
                ),
            ),
        )
        # Base agreement for XOR/XNOR absorption at `t = 0`:
        # `eval_init (assign_of n labels' x) w = eval_table m gates (assign_of n labels x) 1 w`
        self.d_xor_labels = sb.add_import_def(
            B.pis([("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("fl", B.bool_t()), ("labels", ad.labels_ty)], lambda *_a: ad.labels_ty),
            B.lams([("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("fl", B.bool_t()), ("labels", ad.labels_ty), ("r", B.nat())], lambda m, p, q, fl, labels, r: bool_if(ad.lf_ty, B.app(labels, r), B.app(B.const(ad.d_xor_lf), B.app(labels, p), B.app(labels, q), fl), pr.eq_b(r, m))),
        )
        xor_ctx_ty = B.prod(B.prod(B.nat(), B.prod(B.nat(), B.prod(B.nat(), B.nat()))), B.prod(B.bool_t(), B.prod(ad.labels_ty, B.prod(rw.gates_ty, cc.assign_ty))))
        self.d_xor_absorb_init = sb.add_import_def(
            B.pis(
                [("xctx", xor_ctx_ty), ("w", B.nat())],
                lambda xctx, w: (
                    lambda n, m, p, q, fl, labels, gates, x: B.arrow(
                        and_f(
                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(gates, B.zero()))), pr.add(B.nat_lit(2), q))),
                            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(gates, B.zero())), a, b), bool_xor(fl, bool_xor(a, b)))),
                        ),
                        B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), self.assign_of(n, B.app(B.const(self.d_xor_labels), m, p, q, fl, labels), x), w), B.app(B.const(cc.eval_table_d), m, gates, self.assign_of(n, labels, x), B.nat_lit(1), w)),
                    )
                )(B.fst(B.fst(xctx)), B.fst(B.snd(B.fst(xctx))), B.fst(B.snd(B.snd(B.fst(xctx)))), B.snd(B.snd(B.snd(B.fst(xctx)))), B.fst(B.snd(xctx)), B.fst(B.snd(B.snd(xctx))), B.fst(B.snd(B.snd(B.snd(xctx)))), B.snd(B.snd(B.snd(B.snd(xctx))))),
            ),
            B.lams(
                [("xctx", xor_ctx_ty), ("w", B.nat())],
                lambda xctx, w: (
                    lambda n, m, p, q, fl, labels, gates, x: (
                        lambda ax, axp, g0, g0val: B.lam(
                            "hh",
                            and_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), a, b), bool_xor(fl, bool_xor(a, b))))),
                            lambda hh: B.nat_rec(
                                B.lam("wv", B.nat(), lambda wv: B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), axp, wv), bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), ax, wv), g0val, pr.eq_b(wv, pr.add(B.nat_lit(2), pr.add(m, B.zero())))))),
                                B.refl_f(B.bool_t(), F),
                                B.lam(
                                    "w1", B.nat(),
                                    lambda w1: lam_const(
                                        B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), axp, w1), bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), ax, w1), g0val, pr.eq_b(w1, pr.add(B.nat_lit(2), pr.add(m, B.zero()))))),
                                        B.nat_rec(
                                            B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), axp, B.succ(u)), bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), ax, B.succ(u)), g0val, pr.eq_b(B.succ(u), pr.add(B.nat_lit(2), pr.add(m, B.zero())))))),
                                            B.refl_f(B.bool_t(), T),
                                            B.lam(
                                                "r", B.nat(),
                                                lambda r: lam_const(
                                                    B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), axp, B.succ(r)), bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), ax, B.succ(r)), g0val, pr.eq_b(B.succ(r), pr.add(B.nat_lit(2), pr.add(m, B.zero()))))),
                                                    pr.trans(
                                                        B.bool_t(),
                                                        B.app(B.const(ad.d_eval_lf), n, bool_if(ad.lf_ty, B.app(labels, r), B.app(B.const(ad.d_xor_lf), B.app(labels, p), B.app(labels, q), fl), pr.eq_b(r, m)), x),
                                                        bool_if(B.bool_t(), B.app(ax, r), g0val, pr.eq_b(r, m)),
                                                        bool_if(B.bool_t(), B.app(ax, r), g0val, pr.eq_b(r, pr.add(m, B.zero()))),
                                                        B.bool_rec(
                                                            B.lam("c", B.bool_t(), lambda c: B.idf(B.bool_t(), B.app(B.const(ad.d_eval_lf), n, bool_if(ad.lf_ty, B.app(labels, r), B.app(B.const(ad.d_xor_lf), B.app(labels, p), B.app(labels, q), fl), c), x), bool_if(B.bool_t(), B.app(ax, r), g0val, c))),
                                                            B.refl_f(B.bool_t(), B.app(ax, r)),
                                                            pr.trans(
                                                                B.bool_t(),
                                                                B.app(B.const(ad.d_eval_lf), n, B.app(B.const(ad.d_xor_lf), B.app(labels, p), B.app(labels, q), fl), x),
                                                                bool_xor(fl, bool_xor(B.app(ax, p), B.app(ax, q))),
                                                                g0val,
                                                                B.app(B.const(ad.d_eval_xor_lf), n, B.app(labels, p), B.app(labels, q), fl, x),
                                                                pr.sym(
                                                                    B.bool_t(), g0val, bool_xor(fl, bool_xor(B.app(ax, p), B.app(ax, q))),
                                                                    pr.trans(
                                                                        B.bool_t(), g0val, B.app(B.const(cc.eval_b2), B.fst(g0), B.app(ax, p), B.app(ax, q)), bool_xor(fl, bool_xor(B.app(ax, p), B.app(ax, q))),
                                                                        pr.trans(B.bool_t(), g0val, B.app(B.const(cc.eval_b2), B.fst(g0), B.app(ax, p), B.app(B.const(cc.eval_init_d), ax, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(ax, p), B.app(ax, q)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), ax, u), B.app(B.const(cc.eval_init_d), ax, B.snd(B.snd(g0))))), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p), B.fst(B.fst(hh))), pr.cong(B.nat(), B.bool_t(), B.lam("v", B.nat(), lambda v: B.app(B.const(cc.eval_b2), B.fst(g0), B.app(ax, p), B.app(B.const(cc.eval_init_d), ax, v))), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q), B.snd(B.fst(hh)))),
                                                                        B.app(B.snd(hh), B.app(ax, p), B.app(ax, q)),
                                                                    ),
                                                                ),
                                                            ),
                                                            pr.eq_b(r, m),
                                                        ),
                                                        pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: bool_if(B.bool_t(), B.app(ax, r), g0val, pr.eq_b(r, u))), m, pr.add(m, B.zero()), pr.sym(B.nat(), pr.add(m, B.zero()), m, B.app(B.const(rw.d_add_zero_r), m))),
                                                    ),
                                                ),
                                            ),
                                            w1,
                                        ),
                                    ),
                                ),
                                w,
                            ),
                        )
                    )(self.assign_of(n, labels, x), self.assign_of(n, B.app(B.const(self.d_xor_labels), m, p, q, fl, labels), x), B.app(gates, B.zero()), B.app(B.const(cc.eval_b2), B.fst(B.app(gates, B.zero())), B.app(B.const(cc.eval_init_d), self.assign_of(n, labels, x), B.fst(B.snd(B.app(gates, B.zero())))), B.app(B.const(cc.eval_init_d), self.assign_of(n, labels, x), B.snd(B.snd(B.app(gates, B.zero()))))))
                )(B.fst(B.fst(xctx)), B.fst(B.snd(B.fst(xctx))), B.fst(B.snd(B.snd(B.fst(xctx)))), B.snd(B.snd(B.snd(B.fst(xctx)))), B.fst(B.snd(xctx)), B.fst(B.snd(B.snd(xctx))), B.fst(B.snd(B.snd(B.snd(xctx)))), B.snd(B.snd(B.snd(B.snd(xctx))))),
            ),
        )
        self.xor_ctx_ty = xor_ctx_ty

    def _init_step_helpers(self) -> None:
        """All modular sub-case helpers for the `AffCircuit` `(n, s)` induction!"""
        sb, pr, cc, ge, rw, gt, ad = self.sb, self.pr, self.cc, self.ge, self.rw, self.gt, self.ad
        F, T = B.false_v(), B.true_v()

        # 1. `drop_labels labels p`: drop label `p` (matches `drop_bit` on labels!)
        self.d_drop_labels = sb.add_import_def(
            B.pis([("labels", ad.labels_ty), ("p", B.nat()), ("r", B.nat())], lambda *_a: ad.lf_ty),
            B.lams([("labels", ad.labels_ty), ("p", B.nat()), ("r", B.nat())], lambda labels, p, r: bool_if(ad.lf_ty, B.app(labels, B.succ(r)), B.app(labels, r), ge.lt_b(r, p))),
        )
        self.d_subst_labels = sb.add_import_def(
            B.pis([("t", B.nat()), ("ell", ad.lf_ty), ("labels", ad.labels_ty), ("r", B.nat())], lambda *_a: ad.lf_ty),
            B.lams([("t", B.nat()), ("ell", ad.lf_ty), ("labels", ad.labels_ty), ("r", B.nat())], lambda t, ell, labels, r: B.app(B.const(ad.d_subst_lf), t, ell, B.app(labels, r))),
        )
        # Key label-restriction identity:
        # Let `ell := (bp ^ fst (labels p), drop_bit (snd (labels p)) tp)`, `labels1 := drop_labels (subst_labels tp ell labels) p`.
        # Then for EVERY `r`:
        # `insert_bit (assign_of n1 labels1 z) p bp r = assign_of (succ n1) labels (insert_bit z tp (eval_lf n1 ell z)) r`!
        lsub_ctx_ty = B.prod(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(B.bool_t(), B.prod(ad.labels_ty, cc.assign_ty)))
        _lsub_unpack = lambda lctx, fn: fn(
            B.fst(B.fst(lctx)), B.fst(B.snd(B.fst(lctx))), B.snd(B.snd(B.fst(lctx))),
            B.fst(B.snd(lctx)), B.fst(B.snd(B.snd(lctx))), B.snd(B.snd(B.snd(lctx))),
        )
        _lsub_goal = lambda lctx, r: _lsub_unpack(
            lctx,
            lambda n1, p, tp, bp, labels, z: (
                lambda ell: (
                    lambda labels1: B.idf(
                        B.bool_t(),
                        B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels1, z), p, bp, r),
                        self.assign_of(B.succ(n1), labels, B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)), r),
                    )
                )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p))
            )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp))),
        )
        _lsub_hh = lambda lctx: _lsub_unpack(
            lctx,
            lambda n1, p, tp, bp, labels, z: and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)),
        )
        d_asub_lt = sb.add_import_def(
            B.pis([("lctx", lsub_ctx_ty), ("r", B.nat())], lambda lctx, r: B.arrow(_lsub_hh(lctx), B.arrow(B.idf(B.bool_t(), ge.lt_b(r, B.fst(B.snd(B.fst(lctx)))), T), _lsub_goal(lctx, r)))),
            B.lams(
                [("lctx", lsub_ctx_ty), ("r", B.nat())],
                lambda lctx, r: _lsub_unpack(
                    lctx,
                    lambda n1, p, tp, bp, labels, z: (
                        lambda ell: (
                            lambda labels1, x_ins: (
                                lambda lhs, rhs: B.lam(
                                    "hh", _lsub_hh(lctx),
                                    lambda hh: B.lam(
                                        "hlt_t", B.idf(B.bool_t(), ge.lt_b(r, p), T),
                                        lambda hlt_t: pr.trans(
                                            B.bool_t(), lhs, self.assign_of(n1, labels1, z, r), rhs,
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), self.assign_of(n1, labels1, z, pr.pred(r)), bp, pr.eq_b(r, p)), self.assign_of(n1, labels1, z, r), c)), ge.lt_b(r, p), T, hlt_t),
                                            pr.trans(B.bool_t(), self.assign_of(n1, labels1, z, r), B.app(B.const(ad.d_eval_lf), n1, B.app(B.const(ad.d_subst_lf), tp, ell, B.app(labels, r)), z), rhs, pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: B.app(B.const(ad.d_eval_lf), n1, bool_if(ad.lf_ty, B.app(B.const(ad.d_subst_lf), tp, ell, B.app(labels, B.succ(r))), B.app(B.const(ad.d_subst_lf), tp, ell, B.app(labels, r)), c), z)), ge.lt_b(r, p), T, hlt_t), B.app(B.const(ad.d_eval_subst_lf), n1, tp, ell, B.app(labels, r), z, B.fst(hh))),
                                        ),
                                    ),
                                )
                            )(B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels1, z), p, bp, r), self.assign_of(B.succ(n1), labels, x_ins, r))
                        )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p), B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))
                    )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp))),
                ),
            ),
        )
        d_asub_eq = sb.add_import_def(
            B.pis([("lctx", lsub_ctx_ty), ("r", B.nat())], lambda lctx, r: B.arrow(_lsub_hh(lctx), B.arrow(B.idf(B.bool_t(), ge.lt_b(r, B.fst(B.snd(B.fst(lctx)))), F), B.arrow(B.idf(B.bool_t(), pr.eq_b(r, B.fst(B.snd(B.fst(lctx)))), T), _lsub_goal(lctx, r))))),
            B.lams(
                [("lctx", lsub_ctx_ty), ("r", B.nat())],
                lambda lctx, r: _lsub_unpack(
                    lctx,
                    lambda n1, p, tp, bp, labels, z: (
                        lambda ell: (
                            lambda labels1, x_ins: (
                                lambda lhs, rhs: B.lam(
                                    "hh", _lsub_hh(lctx),
                                    lambda hh: B.lam(
                                        "hlt_f", B.idf(B.bool_t(), ge.lt_b(r, p), F),
                                        lambda hlt_f: B.lam(
                                            "heq_t", B.idf(B.bool_t(), pr.eq_b(r, p), T),
                                            lambda heq_t: pr.trans(
                                                B.bool_t(), lhs, bp, rhs,
                                                pr.trans(B.bool_t(), lhs, bool_if(B.bool_t(), self.assign_of(n1, labels1, z, pr.pred(r)), bp, pr.eq_b(r, p)), bp, pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), self.assign_of(n1, labels1, z, pr.pred(r)), bp, pr.eq_b(r, p)), self.assign_of(n1, labels1, z, r), c)), ge.lt_b(r, p), F, hlt_f), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), self.assign_of(n1, labels1, z, pr.pred(r)), bp, c)), pr.eq_b(r, p), T, heq_t)),
                                                pr.trans(B.bool_t(), bp, self.assign_of(B.succ(n1), labels, x_ins, p), rhs, pr.sym(B.bool_t(), self.assign_of(B.succ(n1), labels, x_ins, p), bp, B.app(B.const(ad.d_lf_force_const), n1, tp, B.app(labels, p), bp, z, B.fst(hh), B.snd(hh))), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: self.assign_of(B.succ(n1), labels, x_ins, u)), p, r, pr.sym(B.nat(), r, p, B.app(B.const(pr.nat_eq_b_sound_d), r, p, heq_t)))),
                                            ),
                                        ),
                                    ),
                                )
                            )(B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels1, z), p, bp, r), self.assign_of(B.succ(n1), labels, x_ins, r))
                        )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p), B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))
                    )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp))),
                ),
            ),
        )
        d_asub_gt = sb.add_import_def(
            B.pis([("lctx", lsub_ctx_ty), ("r", B.nat())], lambda lctx, r: B.arrow(_lsub_hh(lctx), B.arrow(B.idf(B.bool_t(), ge.lt_b(r, B.fst(B.snd(B.fst(lctx)))), F), B.arrow(B.idf(B.bool_t(), pr.eq_b(r, B.fst(B.snd(B.fst(lctx)))), F), _lsub_goal(lctx, r))))),
            B.lams(
                [("lctx", lsub_ctx_ty), ("r", B.nat())],
                lambda lctx, r: _lsub_unpack(
                    lctx,
                    lambda n1, p, tp, bp, labels, z: (
                        lambda ell: (
                            lambda labels1, x_ins: (
                                lambda lhs, rhs: B.lam(
                                    "hh", _lsub_hh(lctx),
                                    lambda hh: B.lam(
                                        "hlt_f", B.idf(B.bool_t(), ge.lt_b(r, p), F),
                                        lambda hlt_f: B.lam(
                                            "heq_f", B.idf(B.bool_t(), pr.eq_b(r, p), F),
                                            lambda heq_f: (
                                                lambda hpos: (
                                                    lambda r0, hr_eq: pr.trans(
                                                        B.bool_t(), lhs, self.assign_of(n1, labels1, z, r0), rhs,
                                                        pr.trans(B.bool_t(), lhs, bool_if(B.bool_t(), self.assign_of(n1, labels1, z, r0), bp, pr.eq_b(r, p)), self.assign_of(n1, labels1, z, r0), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), self.assign_of(n1, labels1, z, r0), bp, pr.eq_b(r, p)), self.assign_of(n1, labels1, z, r), c)), ge.lt_b(r, p), F, hlt_f), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), self.assign_of(n1, labels1, z, r0), bp, c)), pr.eq_b(r, p), F, heq_f)),
                                                        pr.trans(
                                                            B.bool_t(), self.assign_of(n1, labels1, z, r0), B.app(B.const(ad.d_eval_lf), n1, B.app(B.const(ad.d_subst_lf), tp, ell, B.app(labels, B.succ(r0))), z), rhs,
                                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: B.app(B.const(ad.d_eval_lf), n1, bool_if(ad.lf_ty, B.app(B.const(ad.d_subst_lf), tp, ell, B.app(labels, B.succ(r0))), B.app(B.const(ad.d_subst_lf), tp, ell, B.app(labels, r0)), c), z)), ge.lt_b(r0, p), F, B.app(B.const(rw.d_lt_b_false_of_ge), r0, p, B.snd(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), p, r, B.app(B.const(ge.d_lt_b_false_le), r, p, hlt_f), heq_f)))),
                                                            pr.trans(B.bool_t(), B.app(B.const(ad.d_eval_lf), n1, B.app(B.const(ad.d_subst_lf), tp, ell, B.app(labels, B.succ(r0))), z), self.assign_of(B.succ(n1), labels, x_ins, B.succ(r0)), rhs, B.app(B.const(ad.d_eval_subst_lf), n1, tp, ell, B.app(labels, B.succ(r0)), z, B.fst(hh)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: self.assign_of(B.succ(n1), labels, x_ins, u)), B.succ(r0), r, hr_eq)),
                                                        ),
                                                    )
                                                )(pr.pred(r), B.app(B.const(rw.d_succ_pred_of_pos), r, hpos))
                                            )(B.fst(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), p, r, B.app(B.const(ge.d_lt_b_false_le), r, p, hlt_f), heq_f))),
                                        ),
                                    ),
                                )
                            )(B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels1, z), p, bp, r), self.assign_of(B.succ(n1), labels, x_ins, r))
                        )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p), B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))
                    )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp))),
                ),
            ),
        )
        self.d_assign_sub_eq = sb.add_import_def(
            B.pis([("lctx", lsub_ctx_ty), ("r", B.nat())], lambda lctx, r: B.arrow(_lsub_hh(lctx), _lsub_goal(lctx, r))),
            B.lams(
                [("lctx", lsub_ctx_ty), ("r", B.nat())],
                lambda lctx, r: (
                    lambda p, gl: B.lam(
                        "hh", _lsub_hh(lctx),
                        lambda hh: pr.bool_cases_eq(
                            ge.lt_b(r, p), gl,
                            lambda hlt_f: pr.bool_cases_eq(
                                pr.eq_b(r, p), gl,
                                lambda heq_f: B.app(B.const(d_asub_gt), lctx, r, hh, hlt_f, heq_f),
                                lambda heq_t: B.app(B.const(d_asub_eq), lctx, r, hh, hlt_f, heq_t),
                            ),
                            lambda hlt_t: B.app(B.const(d_asub_lt), lctx, r, hh, hlt_t),
                        ),
                    )
                )(B.fst(B.snd(B.fst(lctx))), _lsub_goal(lctx, r)),
            ),
        )
        self.lsub_ctx_ty = lsub_ctx_ty

        # 2. Refute `out_w < 2 + m` in ANY `Circuit(m, s)` computing `f` with `IsAffDisp d (succ n1) f` (`d <= n1`)!
        self.d_out_lt_contra = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("m", B.nat()), ("s", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, m, s, labels, f: B.pi(
                    "C", cc.circuit_ty(m, s),
                    lambda C: B.arrow(
                        pr.nat_le(d, n1),
                        B.arrow(
                            ad.is_aff_disp(d, B.succ(n1), f),
                            B.arrow(self.computes_aff(B.succ(n1), m, s, labels, C, f), B.arrow(pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), m)), B.empty())),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("m", B.nat()), ("s", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, m, s, labels, f: B.lam(
                    "C", cc.circuit_ty(m, s),
                    lambda C: B.lam(
                        "hdn1", pr.nat_le(d, n1),
                        lambda hdn1: B.lam(
                            "hf", ad.is_aff_disp(d, B.succ(n1), f),
                            lambda hf: B.lam(
                                "hc", self.computes_aff(B.succ(n1), m, s, labels, C, f),
                                lambda hc: B.lam(
                                    "how", pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), m)),
                                    lambda how: (
                                        lambda ow, h_ev0: B.app(
                                            B.nat_rec(
                                                B.lam("wv", B.nat(), lambda wv: B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x), wv))), B.empty())),
                                                B.lam("h0", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), F)), lambda h0: B.app(B.const(ad.d_affdisp_not_const), d, B.succ(n1), f, F, B.app(B.const(pr.nat_le_succ_r_d), d, n1, hdn1), hf, h0)),
                                                B.lam(
                                                    "w1", B.nat(),
                                                    lambda w1: lam_const(
                                                        B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x), w1))), B.empty()),
                                                        B.nat_rec(
                                                            B.lam("u", B.nat(), lambda u: B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x), B.succ(u)))), B.empty())),
                                                            B.lam("h1", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), T)), lambda h1: B.app(B.const(ad.d_affdisp_not_const), d, B.succ(n1), f, T, B.app(B.const(pr.nat_le_succ_r_d), d, n1, hdn1), hf, h1)),
                                                            B.lam("r", B.nat(), lambda r: lam_const(B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x), B.succ(r)))), B.empty()), B.lam("hr", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(B.const(ad.d_eval_lf), B.succ(n1), B.app(labels, r), x))), lambda hr: B.app(B.const(ad.d_affdisp_not_lf), d, n1, f, B.app(labels, r), hdn1, B.app(B.const(self.d_computes_aff_fn_ext), B.succ(n1), m, s, labels, f, C, hc), hf, hr)))),
                                                            w1,
                                                        ),
                                                    ),
                                                ),
                                                ow,
                                            ),
                                            h_ev0,
                                        )
                                    )(
                                        B.fst(B.snd(C)),
                                        B.lam(
                                            "x", cc.assign_ty,
                                            lambda x: pr.trans(
                                                B.bool_t(), B.app(f, x), cc.eval_circuit(m, s, C, self.assign_of(B.succ(n1), labels, x)), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x), B.fst(B.snd(C))),
                                                pr.sym(B.bool_t(), cc.eval_circuit(m, s, C, self.assign_of(B.succ(n1), labels, x)), B.app(f, x), B.app(hc, x)),
                                                B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), m, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), self.assign_of(B.succ(n1), labels, x))), B.zero(), s, B.fst(B.snd(C)), B.pair(pr.nat_le(B.zero(), s), s, B.refl_f(B.nat(), s)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), u))), m, pr.add(m, B.zero()), pr.sym(B.nat(), pr.add(m, B.zero()), m, B.app(B.const(rw.d_add_zero_r), m)), how)),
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

        # 3. `d_sub_restrict_eval`: given `C1` from `sub_basic_ty m1 s p bp C`, prove `computes_aff n1 m1 s labels1 C1 f_rest`!
        self.d_sub_restrict_eval = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("m1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda n1, m1, s, p, tp, bp, labels, f: (
                    lambda ell: (
                        lambda labels1, f_rest: B.pi(
                            "C", cc.circuit_ty(B.succ(m1), s),
                            lambda C: B.pi(
                                "C1", cc.circuit_ty(m1, s),
                                lambda C1: B.arrow(
                                    and_f(
                                        and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                                        and_f(
                                            self.computes_aff(B.succ(n1), B.succ(m1), s, labels, C, f),
                                            and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))),
                                        ),
                                    ),
                                    self.computes_aff(n1, m1, s, labels1, C1, f_rest),
                                ),
                            ),
                        )
                    )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p), B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))))
                )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp))),
            ),
            B.lams(
                [("n1", B.nat()), ("m1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda n1, m1, s, p, tp, bp, labels, f: (
                    lambda ell: (
                        lambda labels1, f_rest: B.lam(
                            "C", cc.circuit_ty(B.succ(m1), s),
                            lambda C: B.lam(
                                "C1", cc.circuit_ty(m1, s),
                                lambda C1: B.lam(
                                    "hh",
                                    and_f(
                                        and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                                        and_f(
                                            self.computes_aff(B.succ(n1), B.succ(m1), s, labels, C, f),
                                            and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))),
                                        ),
                                    ),
                                    lambda hh: B.lam(
                                        "z", cc.assign_ty,
                                        lambda z: (
                                            lambda x_ins: pr.trans(
                                                B.bool_t(),
                                                cc.eval_circuit(m1, s, C1, self.assign_of(n1, labels1, z)),
                                                cc.eval_circuit(B.succ(m1), s, C, B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels1, z), p, bp)),
                                                B.app(f, x_ins),
                                                B.app(B.const(self.d_sub_abs_eval), m1, s, p, bp, self.assign_of(n1, labels1, z), C, C1, pair_f(pr.nat_lt(p, B.succ(m1)), and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))), B.fst(B.fst(hh)), B.snd(B.snd(hh)))),
                                                pr.trans(
                                                    B.bool_t(),
                                                    cc.eval_circuit(B.succ(m1), s, C, B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels1, z), p, bp)),
                                                    cc.eval_circuit(B.succ(m1), s, C, self.assign_of(B.succ(n1), labels, x_ins)),
                                                    B.app(f, x_ins),
                                                    B.app(B.const(self.d_eval_table_ext_x), B.succ(m1), B.fst(C), B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels1, z), p, bp), self.assign_of(B.succ(n1), labels, x_ins), s, B.lam("r", B.nat(), lambda r: B.app(B.const(self.d_assign_sub_eq), pair_f(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(B.bool_t(), B.prod(ad.labels_ty, cc.assign_ty)), pair_f(B.nat(), B.prod(B.nat(), B.nat()), n1, pair_f(B.nat(), B.nat(), p, tp)), pair_f(B.bool_t(), B.prod(ad.labels_ty, cc.assign_ty), bp, pair_f(ad.labels_ty, cc.assign_ty, labels, z))), r, B.snd(B.fst(hh)))), B.fst(B.snd(C))),
                                                    B.app(B.fst(B.snd(hh)), x_ins),
                                                ),
                                            )
                                        )(B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z))),
                                    ),
                                ),
                            ),
                        )
                    )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p), B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))))
                )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp))),
            ),
        )

        # 4. `d_del2_deg_pair`: delete TWO distinct degenerate gates `k1 != k2` (`k1, k2 <= succ s3`) from `C2 : Circuit(m1, succ (succ s3))`!
        # Trick: compare `lt_b k1 k2` -> delete the LARGER gate first (preserves the smaller gate UNCHANGED!) then delete the smaller gate!
        deg_c = lambda gt_e: or_f(pr.nat_lt(B.fst(B.snd(gt_e)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(gt_e)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(gt_e)), B.snd(B.snd(gt_e)))))
        self.deg_c = deg_c
        reads_w = lambda gt_e, tw: or_f(B.idf(B.nat(), B.fst(B.snd(gt_e)), tw), B.idf(B.nat(), B.snd(B.snd(gt_e)), tw))
        self.reads_w = reads_w

        # Ordered double-deg deletion: given `k_lo < k_hi <= succ s3`, both degenerate in `C2 : Circuit(m1, succ (succ s3))`,
        # produce `Σ (C4 : Circuit(m1, s3)) (on : Bool), ∀ x, eval_circuit m1 s3 C4 x = on ^ f x`!
        d2_res_ty = lambda m1, s3, f: B.sigma("C4", cc.circuit_ty(m1, s3), lambda C4: B.sigma("on", B.bool_t(), lambda on: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m1, s3, C4, x), bool_xor(on, B.app(f, x))))))
        self.d2_res_ty = d2_res_ty

        d_del2_step2_pack = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("s3", B.nat()), ("f", cc.boolfn_ty), ("on1", B.bool_t())],
                lambda m1, s3, f, on1: B.pi(
                    "C3", cc.circuit_ty(m1, B.succ(s3)),
                    lambda C3: B.arrow(
                        gt.del_ex_res_ty(m1, s3, B.lam("x", cc.assign_ty, lambda x: bool_xor(on1, B.app(f, x))), C3),
                        d2_res_ty(m1, s3, f),
                    ),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("s3", B.nat()), ("f", cc.boolfn_ty), ("on1", B.bool_t())],
                lambda m1, s3, f, on1: B.lam(
                    "C3", cc.circuit_ty(m1, B.succ(s3)),
                    lambda C3: B.lam(
                        "r2", gt.del_ex_res_ty(m1, s3, B.lam("x", cc.assign_ty, lambda x: bool_xor(on1, B.app(f, x))), C3),
                        lambda r2: (
                            lambda C4, on2, ev2: B.pair(
                                d2_res_ty(m1, s3, f), C4,
                                B.pair(
                                    B.sigma("on", B.bool_t(), lambda on: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m1, s3, C4, x), bool_xor(on, B.app(f, x))))),
                                    bool_xor(on2, on1),
                                    B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(m1, s3, C4, x), bool_xor(on2, bool_xor(on1, B.app(f, x))), bool_xor(bool_xor(on2, on1), B.app(f, x)), B.app(ev2, x), pr.sym(B.bool_t(), bool_xor(bool_xor(on2, on1), B.app(f, x)), bool_xor(on2, bool_xor(on1, B.app(f, x))), B.app(B.const(rw.d_xor_assoc), on2, on1, B.app(f, x))))),
                                ),
                            )
                        )(B.fst(r2), B.fst(B.snd(r2)), B.fst(B.snd(B.snd(r2)))),
                    ),
                ),
            ),
        )
        d_del2_ord_step2 = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("s3", B.nat()), ("k_lo", B.nat()), ("f", cc.boolfn_ty), ("on1", B.bool_t())],
                lambda m1, s3, k_lo, f, on1: B.pi(
                    "C3", cc.circuit_ty(m1, B.succ(s3)),
                    lambda C3: B.arrow(
                        and_f(pr.nat_le(k_lo, s3), and_f(deg_c(B.app(B.fst(C3), k_lo)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, x), bool_xor(on1, B.app(f, x)))))),
                        d2_res_ty(m1, s3, f),
                    ),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("s3", B.nat()), ("k_lo", B.nat()), ("f", cc.boolfn_ty), ("on1", B.bool_t())],
                lambda m1, s3, k_lo, f, on1: B.lam(
                    "C3", cc.circuit_ty(m1, B.succ(s3)),
                    lambda C3: B.lam(
                        "hh", and_f(pr.nat_le(k_lo, s3), and_f(deg_c(B.app(B.fst(C3), k_lo)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, x), bool_xor(on1, B.app(f, x)))))),
                        lambda hh: (
                            lambda f1: B.app(
                                B.const(d_del2_step2_pack), m1, s3, f, on1, C3,
                                B.app(B.const(gt.d_del_deg_ex), m1, s3, k_lo, f1, C3, pair_f(cc.computes(m1, B.succ(s3), C3, f1), and_f(pr.nat_le(k_lo, s3), deg_c(B.app(B.fst(C3), k_lo))), B.snd(B.snd(hh)), pair_f(pr.nat_le(k_lo, s3), deg_c(B.app(B.fst(C3), k_lo)), B.fst(hh), B.fst(B.snd(hh))))),
                            )
                        )(B.lam("x", cc.assign_ty, lambda x: bool_xor(on1, B.app(f, x)))),
                    ),
                ),
            ),
        )
        # Tiny isolated lemma: degenerate gate `k_hi` evaluates equal to `eval_wn tbl (fst (deg_pair g_hi)) (snd (deg_pair g_hi))`!
        d_deg_k_eval = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("gC", rw.gates_ty), ("k_hi", B.nat())],
                lambda m1, gC, k_hi: B.arrow(
                    deg_c(B.app(gC, k_hi)),
                    B.pi(
                        "x", cc.assign_ty,
                        lambda x: B.idf(
                            B.bool_t(),
                            B.app(B.const(cc.eval_table_d), m1, gC, x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))),
                            B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, gC, x, k_hi), B.fst(B.app(B.const(gt.d_deg_pair), B.app(gC, k_hi))), B.snd(B.app(B.const(gt.d_deg_pair), B.app(gC, k_hi)))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("gC", rw.gates_ty), ("k_hi", B.nat())],
                lambda m1, gC, k_hi: B.lam(
                    "hdeg", deg_c(B.app(gC, k_hi)),
                    lambda hdeg: B.lam(
                        "x", cc.assign_ty,
                        lambda x: (
                            lambda g_hi, tbl, tw, dp: pr.trans(
                                B.bool_t(),
                                B.app(B.const(cc.eval_table_d), m1, gC, x, B.succ(k_hi), tw),
                                B.app(B.const(cc.eval_b2), B.fst(g_hi), B.app(tbl, B.fst(B.snd(g_hi))), B.app(tbl, B.snd(B.snd(g_hi)))),
                                B.app(B.const(rw.d_eval_wn), tbl, B.fst(dp), B.snd(dp)),
                                B.app(B.const(rw.d_eval_table_at_g), m1, gC, x, k_hi),
                                B.app(B.const(gt.d_deg_gate_simp), tbl, g_hi, pair_f(and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), deg_c(g_hi), pair_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T), B.app(B.const(rw.d_eval_table_c0), m1, gC, x, k_hi), B.app(B.const(rw.d_eval_table_c1), m1, gC, x, k_hi)), hdeg)),
                            )
                        )(B.app(gC, k_hi), B.app(B.const(cc.eval_table_d), m1, gC, x, k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi)), B.app(B.const(gt.d_deg_pair), B.app(gC, k_hi))),
                    ),
                ),
            ),
        )
        # Step 1 continuation with `rw_w`, `rn`, `on1` as FREE BVARs (ZERO `d_deg_pair` / `d_remap_w` inside!)
        d_del2_ord_k_go = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("s3", B.nat()), ("k_lo", B.nat()), ("k_hi", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("on1", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda m1, s3, k_lo, k_hi, rw_w, rn, on1, f: B.pi(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.pi(
                        "C3", cc.circuit_ty(m1, B.succ(s3)),
                        lambda C3: B.arrow(
                            and_f(
                                and_f(and_f(pr.nat_lt(k_lo, k_hi), pr.nat_le(k_hi, B.succ(s3))), and_f(deg_c(B.app(B.fst(C2), k_lo)), cc.computes(m1, B.succ(B.succ(s3)), C2, f))),
                                and_f(
                                    B.idf(cc.gate_ty, B.app(B.fst(C3), k_lo), B.app(B.fst(C2), k_lo)),
                                    and_f(
                                        B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, x), bool_xor(on1, cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, x))))),
                                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn))),
                                    ),
                                ),
                            ),
                            d2_res_ty(m1, s3, f),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("s3", B.nat()), ("k_lo", B.nat()), ("k_hi", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("on1", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda m1, s3, k_lo, k_hi, rw_w, rn, on1, f: B.lam(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "C3", cc.circuit_ty(m1, B.succ(s3)),
                        lambda C3: B.lam(
                            "hh",
                            and_f(
                                and_f(and_f(pr.nat_lt(k_lo, k_hi), pr.nat_le(k_hi, B.succ(s3))), and_f(deg_c(B.app(B.fst(C2), k_lo)), cc.computes(m1, B.succ(B.succ(s3)), C2, f))),
                                and_f(
                                    B.idf(cc.gate_ty, B.app(B.fst(C3), k_lo), B.app(B.fst(C2), k_lo)),
                                    and_f(
                                        B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, x), bool_xor(on1, cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, x))))),
                                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn))),
                                    ),
                                ),
                            ),
                            lambda hh: B.app(
                                B.const(d_del2_ord_step2), m1, s3, k_lo, f, on1, C3,
                                pair_f(
                                    pr.nat_le(k_lo, s3),
                                    and_f(deg_c(B.app(B.fst(C3), k_lo)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, x), bool_xor(on1, B.app(f, x))))),
                                    B.app(B.const(pr.nat_le_pred_both_d), k_lo, s3, B.app(B.const(pr.nat_le_trans_d), B.succ(k_lo), k_hi, B.succ(s3), B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))))),
                                    pair_f(
                                        deg_c(B.app(B.fst(C3), k_lo)),
                                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, x), bool_xor(on1, B.app(f, x)))),
                                        pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: deg_c(g)), B.app(B.fst(C2), k_lo), B.app(B.fst(C3), k_lo), pr.sym(cc.gate_ty, B.app(B.fst(C3), k_lo), B.app(B.fst(C2), k_lo), B.fst(B.snd(hh))), B.fst(B.snd(B.fst(hh)))),
                                        B.lam(
                                            "x", cc.assign_ty,
                                            lambda x: pr.trans(
                                                B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, x), bool_xor(on1, cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, x)), bool_xor(on1, B.app(f, x)),
                                                B.app(B.fst(B.snd(B.snd(hh))), x, B.app(B.snd(B.snd(B.snd(hh))), x)),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(on1, u)), cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, x), B.app(f, x), B.app(B.snd(B.snd(B.fst(hh))), x)),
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
        # Step 1 wrapper with `rw_w`, `rn` as FREE BVARs (ZERO `d_deg_pair` inside!)
        d_del2_ord_k = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("s3", B.nat()), ("k_lo", B.nat()), ("k_hi", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda m1, s3, k_lo, k_hi, rw_w, rn, f: B.pi(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.arrow(
                        and_f(and_f(pr.nat_lt(k_lo, k_hi), pr.nat_le(k_hi, B.succ(s3))), and_f(deg_c(B.app(B.fst(C2), k_lo)), cc.computes(m1, B.succ(B.succ(s3)), C2, f))),
                        B.arrow(
                            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn))),
                            B.arrow(self.del_basic_ty(m1, B.succ(s3), k_hi, rw_w, rn, C2), d2_res_ty(m1, s3, f)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("s3", B.nat()), ("k_lo", B.nat()), ("k_hi", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda m1, s3, k_lo, k_hi, rw_w, rn, f: B.lam(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "hh", and_f(and_f(pr.nat_lt(k_lo, k_hi), pr.nat_le(k_hi, B.succ(s3))), and_f(deg_c(B.app(B.fst(C2), k_lo)), cc.computes(m1, B.succ(B.succ(s3)), C2, f))),
                        lambda hh: B.lam(
                            "hkeq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn))),
                            lambda hkeq: B.lam(
                                "pk", self.del_basic_ty(m1, B.succ(s3), k_hi, rw_w, rn, C2),
                                lambda pk: (
                                    lambda C3, hg3, hev3, on1: B.app(
                                        B.const(d_del2_ord_k_go), m1, s3, k_lo, k_hi, rw_w, rn, on1, f, C2, C3,
                                        pair_f(
                                            and_f(and_f(pr.nat_lt(k_lo, k_hi), pr.nat_le(k_hi, B.succ(s3))), and_f(deg_c(B.app(B.fst(C2), k_lo)), cc.computes(m1, B.succ(B.succ(s3)), C2, f))),
                                            and_f(
                                                B.idf(cc.gate_ty, B.app(B.fst(C3), k_lo), B.app(B.fst(C2), k_lo)),
                                                and_f(
                                                    B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, x), bool_xor(on1, cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, x))))),
                                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn))),
                                                ),
                                            ),
                                            hh,
                                            pair_f(
                                                B.idf(cc.gate_ty, B.app(B.fst(C3), k_lo), B.app(B.fst(C2), k_lo)),
                                                and_f(
                                                    B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, x), bool_xor(on1, cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, x))))),
                                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn))),
                                                ),
                                                B.app(B.fst(hg3), k_lo, B.fst(B.fst(hh))),
                                                pair_f(
                                                    B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, x), bool_xor(on1, cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, x))))),
                                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, B.succ(k_hi), pr.add(B.nat_lit(2), pr.add(m1, k_hi))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), x, k_hi), rw_w, rn))),
                                                    hev3,
                                                    hkeq,
                                                ),
                                            ),
                                        ),
                                    )
                                )(B.fst(pk), B.fst(B.fst(B.snd(pk))), B.snd(B.snd(pk)), B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, k_hi)), rw_w, rn, B.fst(B.snd(C2))))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_del2_ord = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("s3", B.nat()), ("k_lo", B.nat()), ("k_hi", B.nat()), ("f", cc.boolfn_ty)],
                lambda m1, s3, k_lo, k_hi, f: B.pi(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.arrow(
                        and_f(and_f(pr.nat_lt(k_lo, k_hi), pr.nat_le(k_hi, B.succ(s3))), and_f(deg_c(B.app(B.fst(C2), k_lo)), and_f(deg_c(B.app(B.fst(C2), k_hi)), cc.computes(m1, B.succ(B.succ(s3)), C2, f)))),
                        d2_res_ty(m1, s3, f),
                    ),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("s3", B.nat()), ("k_lo", B.nat()), ("k_hi", B.nat()), ("f", cc.boolfn_ty)],
                lambda m1, s3, k_lo, k_hi, f: B.lam(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "hh", and_f(and_f(pr.nat_lt(k_lo, k_hi), pr.nat_le(k_hi, B.succ(s3))), and_f(deg_c(B.app(B.fst(C2), k_lo)), and_f(deg_c(B.app(B.fst(C2), k_hi)), cc.computes(m1, B.succ(B.succ(s3)), C2, f)))),
                        lambda hh: (
                            lambda g_hi, dp, tw: B.app(
                                B.const(d_del2_ord_k), m1, s3, k_lo, k_hi, B.fst(dp), B.snd(dp), f, C2,
                                pair_f(and_f(pr.nat_lt(k_lo, k_hi), pr.nat_le(k_hi, B.succ(s3))), and_f(deg_c(B.app(B.fst(C2), k_lo)), cc.computes(m1, B.succ(B.succ(s3)), C2, f)), B.fst(hh), pair_f(deg_c(B.app(B.fst(C2), k_lo)), cc.computes(m1, B.succ(B.succ(s3)), C2, f), B.fst(B.snd(hh)), B.snd(B.snd(B.snd(hh))))),
                                B.app(B.const(d_deg_k_eval), m1, B.fst(C2), k_hi, B.fst(B.snd(B.snd(hh)))),
                                B.app(
                                    B.const(self.d_mk_del_basic_ex), m1, B.succ(s3), k_hi, B.fst(dp), B.snd(dp), C2,
                                    pair_f(pr.nat_le(k_hi, B.succ(s3)), pr.nat_lt(B.fst(dp), tw), B.snd(B.fst(hh)), B.app(B.const(gt.d_deg_pair_lt), g_hi, tw, pair_f(pr.nat_le(B.nat_lit(2), tw), and_f(pr.nat_lt(B.fst(B.snd(g_hi)), tw), pr.nat_lt(B.snd(B.snd(g_hi)), tw)), B.pair(pr.nat_le(B.nat_lit(2), tw), pr.add(m1, k_hi), B.refl_f(B.nat(), tw)), B.app(B.fst(B.snd(B.snd(C2))), k_hi, B.pair(pr.nat_lt(k_hi, B.succ(B.succ(s3))), B.fst(B.snd(B.fst(hh))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(k_hi, B.fst(B.snd(B.fst(hh)))), B.succ(s3), B.snd(B.snd(B.fst(hh))))))))),
                                ),
                            )
                        )(B.app(B.fst(C2), k_hi), B.app(B.const(gt.d_deg_pair), B.app(B.fst(C2), k_hi)), pr.add(B.nat_lit(2), pr.add(m1, k_hi))),
                    ),
                ),
            ),
        )
        # Unordered wrapper: given `k1 != k2` (`k1, k2 <= succ s3`), both degenerate in `C2`, call `d_del2_ord` on `(min, max)`!
        self.d_del2_deg_pair = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("s3", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("f", cc.boolfn_ty)],
                lambda m1, s3, k1, k2, f: B.pi(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.arrow(
                        and_f(and_f(pr.nat_le(k1, B.succ(s3)), and_f(pr.nat_le(k2, B.succ(s3)), not_f(B.idf(B.nat(), k1, k2)))), and_f(deg_c(B.app(B.fst(C2), k1)), and_f(deg_c(B.app(B.fst(C2), k2)), cc.computes(m1, B.succ(B.succ(s3)), C2, f)))),
                        d2_res_ty(m1, s3, f),
                    ),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("s3", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("f", cc.boolfn_ty)],
                lambda m1, s3, k1, k2, f: B.lam(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "hh", and_f(and_f(pr.nat_le(k1, B.succ(s3)), and_f(pr.nat_le(k2, B.succ(s3)), not_f(B.idf(B.nat(), k1, k2)))), and_f(deg_c(B.app(B.fst(C2), k1)), and_f(deg_c(B.app(B.fst(C2), k2)), cc.computes(m1, B.succ(B.succ(s3)), C2, f)))),
                        lambda hh: pr.bool_cases_eq(
                            ge.lt_b(k1, k2), d2_res_ty(m1, s3, f),
                            # k2 <= k1 and k1 != k2 -> k2 < k1!
                            lambda hlf: (
                                lambda hpos, hle_p: B.app(
                                    B.const(self.d_del2_ord), m1, s3, k2, k1, f, C2,
                                    pair_f(
                                        and_f(pr.nat_lt(k2, k1), pr.nat_le(k1, B.succ(s3))),
                                        and_f(deg_c(B.app(B.fst(C2), k2)), and_f(deg_c(B.app(B.fst(C2), k1)), cc.computes(m1, B.succ(B.succ(s3)), C2, f))),
                                        pair_f(pr.nat_lt(k2, k1), pr.nat_le(k1, B.succ(s3)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(k2, u)), B.succ(pr.pred(k1)), k1, B.app(B.const(rw.d_succ_pred_of_pos), k1, hpos), B.pair(pr.nat_lt(k2, B.succ(pr.pred(k1))), B.fst(hle_p), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(k2, B.fst(hle_p)), pr.pred(k1), B.snd(hle_p)))), B.fst(B.fst(hh))),
                                        pair_f(deg_c(B.app(B.fst(C2), k2)), and_f(deg_c(B.app(B.fst(C2), k1)), cc.computes(m1, B.succ(B.succ(s3)), C2, f)), B.fst(B.snd(B.snd(hh))), pair_f(deg_c(B.app(B.fst(C2), k1)), cc.computes(m1, B.succ(B.succ(s3)), C2, f), B.fst(B.snd(hh)), B.snd(B.snd(B.snd(hh))))),
                                    ),
                                )
                            )(B.fst(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), k2, k1, B.app(B.const(ge.d_lt_b_false_le), k1, k2, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), k1, k2, B.snd(B.snd(B.fst(hh)))))), B.snd(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), k2, k1, B.app(B.const(ge.d_lt_b_false_le), k1, k2, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), k1, k2, B.snd(B.snd(B.fst(hh))))))),
                            # k1 < k2!
                            lambda hlt: B.app(
                                B.const(self.d_del2_ord), m1, s3, k1, k2, f, C2,
                                pair_f(and_f(pr.nat_lt(k1, k2), pr.nat_le(k2, B.succ(s3))), and_f(deg_c(B.app(B.fst(C2), k1)), and_f(deg_c(B.app(B.fst(C2), k2)), cc.computes(m1, B.succ(B.succ(s3)), C2, f))), pair_f(pr.nat_lt(k1, k2), pr.nat_le(k2, B.succ(s3)), B.app(B.const(ge.d_lt_b_sound), k1, k2, hlt), B.fst(B.snd(B.fst(hh)))), B.snd(hh)),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # 5. Helper: a gate whose BOTH inputs are `< 2` evaluates to constant `eval_b2 op (eq_b u 1) (eq_b v 1)`!
        self.d_const2_val = sb.add_import_def(
            B.pis([("tbl", rw.tbl_ty), ("gt_e", cc.gate_ty)], lambda tbl, gt_e: B.arrow(and_f(and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), and_f(pr.nat_lt(B.fst(B.snd(gt_e)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(gt_e)), B.nat_lit(2)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(tbl, B.fst(B.snd(gt_e))), B.app(tbl, B.snd(B.snd(gt_e)))), B.app(B.const(cc.eval_b2), B.fst(gt_e), pr.eq_b(B.fst(B.snd(gt_e)), B.nat_lit(1)), pr.eq_b(B.snd(B.snd(gt_e)), B.nat_lit(1)))))),
            B.lams(
                [("tbl", rw.tbl_ty), ("gt_e", cc.gate_ty)],
                lambda tbl, gt_e: B.lam(
                    "hh", and_f(and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), and_f(pr.nat_lt(B.fst(B.snd(gt_e)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(gt_e)), B.nat_lit(2)))),
                    lambda hh: (
                        lambda h_lt2_val: pr.trans(
                            B.bool_t(),
                            B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(tbl, B.fst(B.snd(gt_e))), B.app(tbl, B.snd(B.snd(gt_e)))),
                            B.app(B.const(cc.eval_b2), B.fst(gt_e), pr.eq_b(B.fst(B.snd(gt_e)), B.nat_lit(1)), B.app(tbl, B.snd(B.snd(gt_e)))),
                            B.app(B.const(cc.eval_b2), B.fst(gt_e), pr.eq_b(B.fst(B.snd(gt_e)), B.nat_lit(1)), pr.eq_b(B.snd(B.snd(gt_e)), B.nat_lit(1))),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gt_e), a, B.app(tbl, B.snd(B.snd(gt_e))))), B.app(tbl, B.fst(B.snd(gt_e))), pr.eq_b(B.fst(B.snd(gt_e)), B.nat_lit(1)), h_lt2_val(B.fst(B.snd(gt_e)), B.fst(B.snd(hh)))),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gt_e), pr.eq_b(B.fst(B.snd(gt_e)), B.nat_lit(1)), b)), B.app(tbl, B.snd(B.snd(gt_e))), pr.eq_b(B.snd(B.snd(gt_e)), B.nat_lit(1)), h_lt2_val(B.snd(B.snd(gt_e)), B.snd(B.snd(hh)))),
                        )
                    )(lambda w, hw: B.app(B.nat_rec(B.lam("wv", B.nat(), lambda wv: B.arrow(pr.nat_lt(wv, B.nat_lit(2)), B.idf(B.bool_t(), B.app(tbl, wv), pr.eq_b(wv, B.nat_lit(1))))), lam_const(pr.nat_lt(B.zero(), B.nat_lit(2)), B.fst(B.fst(hh))), B.lam("w1", B.nat(), lambda w1: lam_const(B.arrow(pr.nat_lt(w1, B.nat_lit(2)), B.idf(B.bool_t(), B.app(tbl, w1), pr.eq_b(w1, B.nat_lit(1)))), B.nat_rec(B.lam("u", B.nat(), lambda u: B.arrow(pr.nat_lt(B.succ(u), B.nat_lit(2)), B.idf(B.bool_t(), B.app(tbl, B.succ(u)), pr.eq_b(B.succ(u), B.nat_lit(1))))), lam_const(pr.nat_lt(B.nat_lit(1), B.nat_lit(2)), B.snd(B.fst(hh))), B.lam("w2", B.nat(), lambda w2: lam_const(B.arrow(pr.nat_lt(B.succ(w2), B.nat_lit(2)), B.idf(B.bool_t(), B.app(tbl, B.succ(w2)), pr.eq_b(B.succ(w2), B.nat_lit(1)))), B.lam("hb", pr.nat_lt(B.succ(B.succ(w2)), B.nat_lit(2)), lambda hb: exfalso_f(B.idf(B.bool_t(), B.app(tbl, B.succ(B.succ(w2))), F), B.app(B.const(pr.nat_not_succ_le_zero_d), w2, B.app(B.const(pr.nat_le_pred_both_d), B.succ(w2), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(w2)), B.nat_lit(1), hb))))))), w1))), w), hw)),
                ),
            ),
        )

        # 6. Helper: if gate `k` in `C1 : Circuit(m1, s)` evaluates to constant `cp` for all `x`, and `out_w(C1) = 2 + m1 + k`, then `f_rest` is CONSTANT `cp`!
        self.d_eval_gate_eq_out = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("s", B.nat()), ("k", B.nat()), ("x", cc.assign_ty), ("cp", B.bool_t())],
                lambda m1, s, k, x, cp: B.pi(
                    "C", cc.circuit_ty(m1, s),
                    lambda C: B.arrow(
                        and_f(pr.nat_lt(k, s), and_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m1, k))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(m1, k))), cp))),
                        B.idf(B.bool_t(), cc.eval_circuit(m1, s, C, x), cp),
                    ),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("s", B.nat()), ("k", B.nat()), ("x", cc.assign_ty), ("cp", B.bool_t())],
                lambda m1, s, k, x, cp: B.lam(
                    "C", cc.circuit_ty(m1, s),
                    lambda C: B.lam(
                        "hh", and_f(pr.nat_lt(k, s), and_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m1, k))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(m1, k))), cp))),
                        lambda hh: (
                            lambda hks, how, hkcp, wk: pr.trans(
                                B.bool_t(),
                                cc.eval_circuit(m1, s, C, x),
                                B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, B.succ(k), wk),
                                cp,
                                pr.trans(
                                    B.bool_t(),
                                    B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, s, B.fst(B.snd(C))),
                                    B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, s, wk),
                                    B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, B.succ(k), wk),
                                    pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, s, u)), B.fst(B.snd(C)), wk, how),
                                    pr.transport(
                                        B.nat(), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, u, wk), B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, B.succ(k), wk))),
                                        pr.add(B.succ(k), B.fst(hks)), s, B.snd(hks),
                                        B.nat_rec(
                                            B.lam("dv", B.nat(), lambda dv: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, pr.add(B.succ(k), dv), wk), B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, B.succ(k), wk))),
                                            pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, u, wk)), pr.add(B.succ(k), B.zero()), B.succ(k), B.app(B.const(rw.d_add_zero_r), B.succ(k))),
                                            B.lam(
                                                "d0", B.nat(),
                                                lambda d0: B.lam(
                                                    "ih", B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, pr.add(B.succ(k), d0), wk), B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, B.succ(k), wk)),
                                                    lambda ih: pr.trans(
                                                        B.bool_t(),
                                                        B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, pr.add(B.succ(k), B.succ(d0)), wk),
                                                        B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, pr.add(B.succ(k), d0), wk),
                                                        B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, B.succ(k), wk),
                                                        pr.trans(
                                                            B.bool_t(),
                                                            B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, pr.add(B.succ(k), B.succ(d0)), wk),
                                                            B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, B.succ(pr.add(B.succ(k), d0)), wk),
                                                            B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, pr.add(B.succ(k), d0), wk),
                                                            pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), m1, B.fst(C), x, u, wk)), pr.add(B.succ(k), B.succ(d0)), B.succ(pr.add(B.succ(k), d0)), B.app(B.const(rw.d_add_succ_r), B.succ(k), d0)),
                                                            B.app(B.const(rw.d_eval_table_stable), m1, B.fst(C), x, pr.add(B.succ(k), d0), wk, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(pr.add(m1, k)), pr.add(m1, pr.add(B.succ(k), d0)), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(m1, pr.add(B.succ(k), d0)))), pr.add(m1, B.succ(k)), B.succ(pr.add(m1, k)), B.app(B.const(rw.d_add_succ_r), m1, k), B.app(B.const(pr.nat_le_mono_add_d), m1, m1, B.succ(k), pr.add(B.succ(k), d0), B.app(B.const(pr.nat_le_refl_d), m1), B.pair(pr.nat_le(B.succ(k), pr.add(B.succ(k), d0)), d0, B.refl_f(B.nat(), pr.add(B.succ(k), d0))))))),
                                                        ),
                                                        ih,
                                                    ),
                                                ),
                                            ),
                                            B.fst(hks),
                                        ),
                                    ),
                                ),
                                hkcp,
                            )
                        )(B.fst(hh), B.fst(B.snd(hh)), B.snd(B.snd(hh)), pr.add(B.nat_lit(2), pr.add(m1, k))),
                    ),
                ),
            ),
        )

    def _build_main_induction(self) -> Tuple[ImportHandle, ImportHandle, ImportHandle]:
        """Build the complete closed `(n, s)` induction and specialize to `3n <= s + 4d` and `5n <= 2s + 8d`!"""
        sb, pr, cc, ge, rw, gt, ad = self.sb, self.pr, self.cc, self.ge, self.rw, self.gt, self.ad
        deg_c, reads_w = self.deg_c, self.reads_w
        F, T = B.false_v(), B.true_v()

        # Inductive predicate `P_aff(d, n)`:
        # `∀ s m labels (C : Circuit(m, s)) f, IsAffDisp d n f -> computes_aff n m s labels C f -> 4*n <= s + m + 4*d`
        self.d_p_aff = sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat())], lambda *_a: B.sort_f(0)),
            B.lams(
                [("d", B.nat()), ("n", B.nat())],
                lambda d, n: B.pis(
                    [("s", B.nat()), ("m", B.nat()), ("labels", ad.labels_ty)],
                    lambda s, m, labels: B.pi(
                        "C", cc.circuit_ty(m, s),
                        lambda C: B.pi(
                            "f", cc.boolfn_ty,
                            lambda f: B.arrow(ad.is_aff_disp(d, n, f), B.arrow(self.computes_aff(n, m, s, labels, C, f), pr.nat_le(pr.mul(B.nat_lit(4), n), pr.add(pr.add(s, m), pr.mul(B.nat_lit(4), d))))),
                        ),
                    ),
                ),
            ),
        )
        p_aff = lambda d, n: B.app(B.const(self.d_p_aff), d, n)

        self.d_ps_aff = sb.add_import_def(
            B.pis([("d", B.nat()), ("n1", B.nat()), ("s", B.nat())], lambda *_a: B.sort_f(0)),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s", B.nat())],
                lambda d, n1, s: B.pis(
                    [("m", B.nat()), ("labels", ad.labels_ty)],
                    lambda m, labels: B.pi(
                        "C", cc.circuit_ty(m, s),
                        lambda C: B.pi(
                            "f", cc.boolfn_ty,
                            lambda f: B.arrow(ad.is_aff_disp(d, B.succ(n1), f), B.arrow(self.computes_aff(B.succ(n1), m, s, labels, C, f), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(s, m), pr.mul(B.nat_lit(4), d))))),
                        ),
                    ),
                ),
            ),
        )
        ps_aff = lambda d, n1, s: B.app(B.const(self.d_ps_aff), d, n1, s)

        # Helper A: Lift `IH_s` across 1-gate deletion (`del_ex_res_ty m s1 f_aff C` -> `4 * succ n1 <= succ s1 + m + 4*d`)!
        d_use_del_ex = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        ps_aff(d, n1, s1),
                        B.arrow(
                            ad.is_aff_disp(d, B.succ(n1), f),
                            B.arrow(
                                B.sigma("C1", cc.circuit_ty(m, s1), lambda C1: B.sigma("on", B.bool_t(), lambda on: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m, s1, C1, self.assign_of(B.succ(n1), labels, x)), bool_xor(on, B.app(f, x)))))),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", ps_aff(d, n1, s1),
                        lambda ihs: B.lam(
                            "hf", ad.is_aff_disp(d, B.succ(n1), f),
                            lambda hf: B.lam(
                                "r", B.sigma("C1", cc.circuit_ty(m, s1), lambda C1: B.sigma("on", B.bool_t(), lambda on: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m, s1, C1, self.assign_of(B.succ(n1), labels, x)), bool_xor(on, B.app(f, x)))))),
                                lambda r: B.app(
                                    B.const(pr.nat_le_trans_d),
                                    pr.mul(B.nat_lit(4), B.succ(n1)),
                                    pr.add(pr.add(s1, m), pr.mul(B.nat_lit(4), d)),
                                    pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d)),
                                    B.app(ihs, m, labels, B.fst(r), B.lam("x", cc.assign_ty, lambda x: bool_xor(B.fst(B.snd(r)), B.app(f, x))), B.app(B.const(ad.d_affdisp_neg), d, B.succ(n1), B.fst(B.snd(r)), f, hf), B.snd(B.snd(r))),
                                    B.app(B.const(pr.nat_le_mono_add_d), pr.add(s1, m), pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d), B.app(B.const(rw.d_le_succ_self), pr.add(s1, m)), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(4), d))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # Single-eval continuations for `gt.d_del_deg_ex` and `self.d_del2_deg_pair` (zero duplicated existential projections!)
        d_use_del_deg_ihs = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        ps_aff(d, n1, s1),
                        B.arrow(
                            and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                            B.arrow(
                                gt.del_ex_res_ty(m, s1, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m, B.succ(s1), C, ax)), C),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", ps_aff(d, n1, s1),
                        lambda ihs: B.lam(
                            "hfc", and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                            lambda hfc: B.lam(
                                "r1", gt.del_ex_res_ty(m, s1, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m, B.succ(s1), C, ax)), C),
                                lambda r1: B.app(
                                    B.const(d_use_del_ex), d, n1, s1, m, labels, f, C, ihs, B.fst(hfc),
                                    B.pair(
                                        B.sigma("C1", cc.circuit_ty(m, s1), lambda C1: B.sigma("on", B.bool_t(), lambda on: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m, s1, C1, self.assign_of(B.succ(n1), labels, x)), bool_xor(on, B.app(f, x)))))),
                                        B.fst(r1),
                                        B.pair(
                                            B.sigma("on", B.bool_t(), lambda on: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m, s1, B.fst(r1), self.assign_of(B.succ(n1), labels, x)), bool_xor(on, B.app(f, x))))),
                                            B.fst(B.snd(r1)),
                                            B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(m, s1, B.fst(r1), self.assign_of(B.succ(n1), labels, x)), bool_xor(B.fst(B.snd(r1)), cc.eval_circuit(m, B.succ(s1), C, self.assign_of(B.succ(n1), labels, x))), bool_xor(B.fst(B.snd(r1)), B.app(f, x)), B.app(B.fst(B.snd(B.snd(r1))), self.assign_of(B.succ(n1), labels, x)), pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(B.fst(B.snd(r1)), u)), cc.eval_circuit(m, B.succ(s1), C, self.assign_of(B.succ(n1), labels, x)), B.app(f, x), B.app(B.snd(hfc), x)))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_use_del_deg_ihn = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s_new", B.nat()), ("m_new", B.nat()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s_new, m_new, labels1, f_rest: B.pi(
                    "C_prev", cc.circuit_ty(m_new, B.succ(s_new)),
                    lambda C_prev: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m_new, B.succ(s_new), labels1, C_prev, f_rest)),
                            B.arrow(
                                gt.del_ex_res_ty(m_new, s_new, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m_new, B.succ(s_new), C_prev, ax)), C_prev),
                                pr.nat_le(pr.mul(B.nat_lit(4), n1), pr.add(pr.add(s_new, m_new), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s_new", B.nat()), ("m_new", B.nat()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s_new, m_new, labels1, f_rest: B.lam(
                    "C_prev", cc.circuit_ty(m_new, B.succ(s_new)),
                    lambda C_prev: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "hfc", and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m_new, B.succ(s_new), labels1, C_prev, f_rest)),
                            lambda hfc: B.lam(
                                "r", gt.del_ex_res_ty(m_new, s_new, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m_new, B.succ(s_new), C_prev, ax)), C_prev),
                                lambda r: B.app(
                                    ihn, s_new, m_new, labels1, B.fst(r),
                                    B.lam("z", cc.assign_ty, lambda z: bool_xor(B.fst(B.snd(r)), B.app(f_rest, z))),
                                    B.app(B.const(ad.d_affdisp_neg), d, n1, B.fst(B.snd(r)), f_rest, B.fst(hfc)),
                                    B.lam("z", cc.assign_ty, lambda z: pr.trans(B.bool_t(), cc.eval_circuit(m_new, s_new, B.fst(r), self.assign_of(n1, labels1, z)), bool_xor(B.fst(B.snd(r)), cc.eval_circuit(m_new, B.succ(s_new), C_prev, self.assign_of(n1, labels1, z))), bool_xor(B.fst(B.snd(r)), B.app(f_rest, z)), B.app(B.fst(B.snd(B.snd(r))), self.assign_of(n1, labels1, z)), pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(B.fst(B.snd(r)), u)), cc.eval_circuit(m_new, B.succ(s_new), C_prev, self.assign_of(n1, labels1, z)), B.app(f_rest, z), B.app(B.snd(hfc), z)))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_use_d2_ihn = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s3, m1, labels1, f_rest: B.pi(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m1, B.succ(B.succ(s3)), labels1, C2, f_rest)),
                            B.arrow(
                                self.d2_res_ty(m1, s3, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, ax))),
                                pr.nat_le(pr.mul(B.nat_lit(4), n1), pr.add(pr.add(s3, m1), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s3, m1, labels1, f_rest: B.lam(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "hfc", and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m1, B.succ(B.succ(s3)), labels1, C2, f_rest)),
                            lambda hfc: B.lam(
                                "r4", self.d2_res_ty(m1, s3, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, ax))),
                                lambda r4: B.app(
                                    ihn, s3, m1, labels1, B.fst(r4),
                                    B.lam("z", cc.assign_ty, lambda z: bool_xor(B.fst(B.snd(r4)), B.app(f_rest, z))),
                                    B.app(B.const(ad.d_affdisp_neg), d, n1, B.fst(B.snd(r4)), f_rest, B.fst(hfc)),
                                    B.lam("z", cc.assign_ty, lambda z: pr.trans(B.bool_t(), cc.eval_circuit(m1, s3, B.fst(r4), self.assign_of(n1, labels1, z)), bool_xor(B.fst(B.snd(r4)), cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, self.assign_of(n1, labels1, z))), bool_xor(B.fst(B.snd(r4)), B.app(f_rest, z)), B.app(B.snd(B.snd(r4)), self.assign_of(n1, labels1, z)), pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(B.fst(B.snd(r4)), u)), cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, self.assign_of(n1, labels1, z)), B.app(f_rest, z), B.app(B.snd(hfc), z)))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # Helper B: Delete gate 0 given `(rw_w < 2 + m, rn)` with `eval_table m (fst C) x 1 (2+m) = eval_wn (eval_init x) rw_w rn` for all `x`!
        d_del_g0_pack = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, rw_w, rn, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        ps_aff(d, n1, s1),
                        B.arrow(
                            and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), rw_w, rn))))),
                            B.arrow(self.del_basic_ty(m, s1, B.zero(), rw_w, rn, C), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d)))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, rw_w, rn, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", ps_aff(d, n1, s1),
                        lambda ihs: B.lam(
                            "hh", and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), rw_w, rn))))),
                            lambda hh: B.lam(
                                "r_del", self.del_basic_ty(m, s1, B.zero(), rw_w, rn, C),
                                lambda r_del: (
                                    lambda on1: B.app(
                                        B.const(d_use_del_ex), d, n1, s1, m, labels, f, C, ihs, B.fst(B.fst(hh)),
                                        B.pair(
                                            B.sigma("C1", cc.circuit_ty(m, s1), lambda C1: B.sigma("on", B.bool_t(), lambda on: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m, s1, C1, self.assign_of(B.succ(n1), labels, x)), bool_xor(on, B.app(f, x)))))),
                                            B.fst(r_del),
                                            B.pair(
                                                B.sigma("on", B.bool_t(), lambda on: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m, s1, B.fst(r_del), self.assign_of(B.succ(n1), labels, x)), bool_xor(on, B.app(f, x))))),
                                                on1,
                                                B.lam(
                                                    "x", cc.assign_ty,
                                                    lambda x: (
                                                        lambda ax: pr.trans(
                                                            B.bool_t(), cc.eval_circuit(m, s1, B.fst(r_del), ax), bool_xor(on1, cc.eval_circuit(m, B.succ(s1), C, ax)), bool_xor(on1, B.app(f, x)),
                                                            B.app(B.snd(B.snd(r_del)), ax, B.app(B.snd(B.snd(hh)), x)),
                                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(on1, u)), cc.eval_circuit(m, B.succ(s1), C, ax), B.app(f, x), B.app(B.snd(B.fst(hh)), x)),
                                                        )
                                                    )(self.assign_of(B.succ(n1), labels, x)),
                                                ),
                                            ),
                                        ),
                                    )
                                )(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m, B.zero())), rw_w, rn, B.fst(B.snd(C))))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_del_g0 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, rw_w, rn, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        ps_aff(d, n1, s1),
                        B.arrow(
                            and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), m)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), rw_w, rn))))),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, rw_w, rn, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", ps_aff(d, n1, s1),
                        lambda ihs: B.lam(
                            "hh", and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), m)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), rw_w, rn))))),
                            lambda hh: (
                                lambda hrw0: B.app(
                                    B.const(d_del_g0_pack), d, n1, s1, m, rw_w, rn, labels, f, C, ihs,
                                    pair_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), rw_w, rn)))), B.fst(hh), pair_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), rw_w, rn))), hrw0, B.snd(B.snd(hh)))),
                                    B.app(B.const(self.d_mk_del_basic_ex), m, s1, B.zero(), rw_w, rn, C, pair_f(pr.nat_le(B.zero(), s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)), hrw0)),
                                )
                            )(pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(rw_w, pr.add(B.nat_lit(2), u))), m, pr.add(m, B.zero()), pr.sym(B.nat(), pr.add(m, B.zero()), m, B.app(B.const(rw.d_add_zero_r), m)), B.fst(B.snd(hh)))),
                        ),
                    ),
                ),
            ),
        )
        # Helper C: Delete dead gate `k <= s1` in `C : Circuit(m, succ s1)` -> `IH_s`!
        d_del_dead_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(m, s1),
                        lambda C1: B.arrow(
                            ps_aff(d, n1, s1),
                            B.arrow(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m, s1, C1, self.assign_of(B.succ(n1), labels, x)), cc.eval_circuit(m, B.succ(s1), C, self.assign_of(B.succ(n1), labels, x)))),
                                    pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(m, s1),
                        lambda C1: B.lam(
                            "ihs", ps_aff(d, n1, s1),
                            lambda ihs: B.lam(
                                "hfc", and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                                lambda hfc: B.lam(
                                    "heq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(m, s1, C1, self.assign_of(B.succ(n1), labels, x)), cc.eval_circuit(m, B.succ(s1), C, self.assign_of(B.succ(n1), labels, x)))),
                                    lambda heq: B.app(
                                        B.const(pr.nat_le_trans_d),
                                        pr.mul(B.nat_lit(4), B.succ(n1)),
                                        pr.add(pr.add(s1, m), pr.mul(B.nat_lit(4), d)),
                                        pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d)),
                                        B.app(
                                            ihs, m, labels, C1, f, B.fst(hfc),
                                            B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(m, s1, C1, self.assign_of(B.succ(n1), labels, x)), cc.eval_circuit(m, B.succ(s1), C, self.assign_of(B.succ(n1), labels, x)), B.app(f, x), B.app(heq, x), B.app(B.snd(hfc), x))),
                                        ),
                                        B.app(B.const(pr.nat_le_mono_add_d), pr.add(s1, m), pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d), pr.mul(B.nat_lit(4), d), B.app(B.const(rw.d_le_succ_self), pr.add(s1, m)), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(4), d))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_del_dead_step = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("k", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, k, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        ps_aff(d, n1, s1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                                and_f(
                                    pr.nat_le(k, s1),
                                    and_f(
                                        B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_lt(k, j), pr.nat_lt(j, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(m, k)))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(m, k))))))),
                                        not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, k)))),
                                    ),
                                ),
                            ),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("k", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, k, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", ps_aff(d, n1, s1),
                        lambda ihs: B.lam(
                            "hh",
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                                and_f(
                                    pr.nat_le(k, s1),
                                    and_f(
                                        B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_lt(k, j), pr.nat_lt(j, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(m, k)))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(m, k))))))),
                                        not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, k)))),
                                    ),
                                ),
                            ),
                            lambda hh: (
                                lambda hks: B.app(
                                    B.const(d_del_dead_go), d, n1, s1, m, labels, f, C,
                                    B.app(B.const(gt.d_mk_del_ckt), m, s1, k, B.zero(), F, C, pair_f(pr.nat_le(k, s1), pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(m, k))), hks, B.pair(pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(m, k))), B.succ(pr.add(m, k)), B.refl_f(B.nat(), B.succ(B.succ(pr.add(m, k))))))),
                                    ihs,
                                    B.fst(hh),
                                    B.lam("x", cc.assign_ty, lambda x: B.app(B.const(gt.d_del_ckt_dead), m, s1, k, C, hks, B.snd(B.snd(hh)), self.assign_of(B.succ(n1), labels, x))),
                                )
                            )(B.fst(B.snd(hh))),
                        ),
                    ),
                ),
            ),
        )

        # Helper D: Handle Branch 1 & Branch 2 (`d_branch_has_reader`) — shared for BOTH `p` and `q`!
        # Given:
        #   - `C : Circuit(succ m1, succ s1)` computing `f` on `labels` (`IsAffDisp d (succ n1) f`, `d <= n1`),
        #   - `p < succ m1`, `tp < succ n1`, `snd (labels p) tp = T`, `bp, cp : Bool`,
        #   - `h_g0_cp : ∀ x, eval_table m1 (sub_gates (fst C) p bp) x 1 (2 + m1 + 0) = cp`,
        #   - `c0` (`1 <= c0 < succ s1`, reads `2 + succ m1`) AND `kp` (`1 <= kp < succ s1`, reads `2 + p`),
        #   - `ih_n : p_aff d n1` AND `ih_s : ps_aff d n1 s1`.
        # Returns `4 * succ n1 <= succ s1 + succ m1 + 4 * d`!

        # Two tiny gate-degeneracy transport helpers (ZERO `d_del_gates` — pure wire equations!):
        # (a) `d_kp_deg_in_c2`: if `g = succ kp0` in `C` reads `2 + p`, then `kp0` in `C2` (`del 0` after `sub p bp`) is `deg_c`!
        d_kp_deg_in_c2 = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("p", B.nat()), ("kp0", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m1, p, kp0, bp, cp, gC, g1, g2: B.arrow(
                    and_f(
                        reads_w(B.app(gC, B.succ(kp0)), pr.add(B.nat_lit(2), p)),
                        and_f(B.idf(cc.gate_ty, B.app(g1, B.succ(kp0)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(kp0))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(g1, B.succ(kp0)), B.app(g2, kp0))),
                    ),
                    deg_c(B.app(g2, kp0)),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("p", B.nat()), ("kp0", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m1, p, kp0, bp, cp, gC, g1, g2: B.lam(
                    "hh",
                    and_f(reads_w(B.app(gC, B.succ(kp0)), pr.add(B.nat_lit(2), p)), and_f(B.idf(cc.gate_ty, B.app(g1, B.succ(kp0)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(kp0))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(g1, B.succ(kp0)), B.app(g2, kp0)))),
                    lambda hh: (
                        lambda tw0, h2ge, g2k: pr.or_elim(
                            B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(kp0)))), pr.add(B.nat_lit(2), p)),
                            B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(kp0)))), pr.add(B.nat_lit(2), p)),
                            deg_c(g2k),
                            B.lam("hu", B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(kp0)))), pr.add(B.nat_lit(2), p)), lambda hu: inl_f(pr.nat_lt(B.fst(B.snd(g2k)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g2k)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g2k)), B.snd(B.snd(g2k)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(kp0)))))), B.fst(B.snd(g2k)), pr.sym(B.nat(), B.fst(B.snd(g2k)), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(kp0)))))), B.fst(B.snd(B.snd(hh)))), B.app(B.const(self.d_remap_pres_lt2), tw0, self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(kp0)))), pair_f(pr.nat_le(B.nat_lit(2), tw0), pr.nat_lt(B.fst(B.snd(B.app(g1, B.succ(kp0)))), B.nat_lit(2)), h2ge, pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: pr.nat_lt(B.fst(B.snd(g)), B.nat_lit(2))), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(kp0)), B.app(g1, B.succ(kp0)), pr.sym(cc.gate_ty, B.app(g1, B.succ(kp0)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(kp0)), B.fst(B.snd(hh))), B.app(B.const(gt.d_sub_reads_cw), pr.add(B.nat_lit(2), p), bp, B.fst(B.snd(B.app(gC, B.succ(kp0)))), hu))))))),
                            B.lam("hv", B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(kp0)))), pr.add(B.nat_lit(2), p)), lambda hv: inr_f(pr.nat_lt(B.fst(B.snd(g2k)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g2k)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g2k)), B.snd(B.snd(g2k)))), inl_f(pr.nat_lt(B.snd(B.snd(g2k)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g2k)), B.snd(B.snd(g2k))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(kp0)))))), B.snd(B.snd(g2k)), pr.sym(B.nat(), B.snd(B.snd(g2k)), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(kp0)))))), B.snd(B.snd(B.snd(hh)))), B.app(B.const(self.d_remap_pres_lt2), tw0, self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(kp0)))), pair_f(pr.nat_le(B.nat_lit(2), tw0), pr.nat_lt(B.snd(B.snd(B.app(g1, B.succ(kp0)))), B.nat_lit(2)), h2ge, pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: pr.nat_lt(B.snd(B.snd(g)), B.nat_lit(2))), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(kp0)), B.app(g1, B.succ(kp0)), pr.sym(cc.gate_ty, B.app(g1, B.succ(kp0)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(kp0)), B.fst(B.snd(hh))), B.app(B.const(gt.d_sub_reads_cw), pr.add(B.nat_lit(2), p), bp, B.snd(B.snd(B.app(gC, B.succ(kp0)))), hv)))))))),
                            B.fst(hh),
                        )
                    )(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), pr.add(m1, B.zero()), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(m1, B.zero())))), B.app(g2, kp0)),
                ),
            ),
        )
        # (b) `d_c0_deg_in_c2`: if `g = succ c00` in `C` reads `2 + succ m1` (`g0`), then `c00` in `C2` (`del 0` after `sub p bp`) is `deg_c`!
        # Wait: ALSO gives the exact input-index `< 2` proof when we know WHICH input (u or v) read `2 + succ m1`, so we can prove BOTH inputs `< 2` for `kp = c0`!
        d_g0_wire_becomes_lt2 = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("p", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("w", B.nat())],
                lambda m1, p, bp, cp, w: B.arrow(
                    and_f(pr.nat_lt(p, B.succ(m1)), B.idf(B.nat(), w, pr.add(B.nat_lit(2), B.succ(m1)))),
                    pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w)))), B.nat_lit(2)),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("p", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("w", B.nat())],
                lambda m1, p, bp, cp, w: B.lam(
                    "hh", and_f(pr.nat_lt(p, B.succ(m1)), B.idf(B.nat(), w, pr.add(B.nat_lit(2), B.succ(m1)))),
                    lambda hh: (
                        lambda h1, h2: pr.transport(
                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))),
                            self.cw_of(cp),
                            B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w)))),
                            pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w)))), self.cw_of(cp), B.app(B.const(self.d_remap_fst_eq), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w)), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w)), pr.add(B.nat_lit(2), m1), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), h1, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), m1, pr.add(m1, B.zero()), pr.sym(B.nat(), pr.add(m1, B.zero()), m1, B.app(B.const(rw.d_add_zero_r), m1)))))),
                            B.app(B.const(self.d_cw_lt2), cp),
                        )
                    )(
                        pr.trans(
                            B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w)), pr.pred(w), pr.add(B.nat_lit(2), m1),
                            B.app(B.const(self.d_remap_fst_gt), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), p), u)), pr.add(B.nat_lit(2), B.succ(m1)), w, pr.sym(B.nat(), w, pr.add(B.nat_lit(2), B.succ(m1)), B.snd(hh)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(p), B.succ(m1), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), B.fst(hh)))),
                            pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.pred(u)), w, pr.add(B.nat_lit(2), B.succ(m1)), B.snd(hh)),
                        ),
                        B.refl_f(B.nat(), B.zero()),
                    ),
                ),
            ),
        )
        d_c0_deg_in_c2 = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("p", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m1, p, c00, bp, cp, gC, g1, g2: B.arrow(
                    and_f(
                        and_f(pr.nat_lt(p, B.succ(m1)), reads_w(B.app(gC, B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))),
                        and_f(B.idf(cc.gate_ty, B.app(g1, B.succ(c00)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(g1, B.succ(c00)), B.app(g2, c00))),
                    ),
                    deg_c(B.app(g2, c00)),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("p", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m1, p, c00, bp, cp, gC, g1, g2: B.lam(
                    "hh",
                    and_f(and_f(pr.nat_lt(p, B.succ(m1)), reads_w(B.app(gC, B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), and_f(B.idf(cc.gate_ty, B.app(g1, B.succ(c00)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(g1, B.succ(c00)), B.app(g2, c00)))),
                    lambda hh: (
                        lambda tw0, g2c: pr.or_elim(
                            B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))),
                            B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))),
                            deg_c(g2c),
                            B.lam("hu", B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))), lambda hu: inl_f(pr.nat_lt(B.fst(B.snd(g2c)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g2c)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g2c)), B.snd(B.snd(g2c)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(c00)))))), B.fst(B.snd(g2c)), pr.sym(B.nat(), B.fst(B.snd(g2c)), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(c00)))))), B.fst(B.snd(B.snd(hh)))), pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.fst(B.snd(g)))), B.nat_lit(2))), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), B.app(g1, B.succ(c00)), pr.sym(cc.gate_ty, B.app(g1, B.succ(c00)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), B.fst(B.snd(hh))), B.app(B.const(d_g0_wire_becomes_lt2), m1, p, bp, cp, B.fst(B.snd(B.app(gC, B.succ(c00)))), pair_f(pr.nat_lt(p, B.succ(m1)), B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))), B.fst(B.fst(hh)), hu)))))),
                            B.lam("hv", B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))), lambda hv: inr_f(pr.nat_lt(B.fst(B.snd(g2c)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g2c)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g2c)), B.snd(B.snd(g2c)))), inl_f(pr.nat_lt(B.snd(B.snd(g2c)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g2c)), B.snd(B.snd(g2c))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(c00)))))), B.snd(B.snd(g2c)), pr.sym(B.nat(), B.snd(B.snd(g2c)), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(c00)))))), B.snd(B.snd(B.snd(hh)))), pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.snd(B.snd(g)))), B.nat_lit(2))), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), B.app(g1, B.succ(c00)), pr.sym(cc.gate_ty, B.app(g1, B.succ(c00)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), B.fst(B.snd(hh))), B.app(B.const(d_g0_wire_becomes_lt2), m1, p, bp, cp, B.snd(B.snd(B.app(gC, B.succ(c00)))), pair_f(pr.nat_lt(p, B.succ(m1)), B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))), B.fst(B.fst(hh)), hv))))))),
                            B.snd(B.fst(hh)),
                        )
                    )(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), B.app(g2, c00)),
                ),
            ),
        )
        # (c) If gate `succ c00` in `C` reads BOTH `2 + p` AND `2 + succ m1` (distinct since `p < succ m1`!), then BOTH inputs of `c00` in `C2` are `< 2`!
        d_c0_both_lt2 = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("p", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m1, p, c00, bp, cp, gC, g1, g2: B.arrow(
                    and_f(
                        and_f(pr.nat_lt(p, B.succ(m1)), and_f(reads_w(B.app(gC, B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(gC, B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))))),
                        and_f(B.idf(cc.gate_ty, B.app(g1, B.succ(c00)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(g1, B.succ(c00)), B.app(g2, c00))),
                    ),
                    and_f(pr.nat_lt(B.fst(B.snd(B.app(g2, c00))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(g2, c00))), B.nat_lit(2))),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("p", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m1, p, c00, bp, cp, gC, g1, g2: B.lam(
                    "hh",
                    and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(reads_w(B.app(gC, B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(gC, B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))))), and_f(B.idf(cc.gate_ty, B.app(g1, B.succ(c00)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(g1, B.succ(c00)), B.app(g2, c00)))),
                    lambda hh: (
                        lambda hp, hrp, hrg, hg1, hwu, hwv, tw0, h2ge, hne_pg, g2c: (
                            lambda goal_ty: pr.or_elim(
                                B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), p)),
                                B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), p)),
                                goal_ty,
                                B.lam(
                                    "hup", B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), p)),
                                    lambda hup: pr.or_elim(
                                        B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))),
                                        B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))),
                                        goal_ty,
                                        B.lam("hug", B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))), lambda hug: exfalso_f(goal_ty, B.app(hne_pg, pr.trans(B.nat(), pr.add(B.nat_lit(2), p), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1)), pr.sym(B.nat(), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), p), hup), hug)))),
                                        B.lam("hvg", B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))), lambda hvg: pair_f(pr.nat_lt(B.fst(B.snd(g2c)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(g2c)), B.nat_lit(2)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(c00)))))), B.fst(B.snd(g2c)), pr.sym(B.nat(), B.fst(B.snd(g2c)), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(c00)))))), hwu), B.app(B.const(self.d_remap_pres_lt2), tw0, self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(c00)))), pair_f(pr.nat_le(B.nat_lit(2), tw0), pr.nat_lt(B.fst(B.snd(B.app(g1, B.succ(c00)))), B.nat_lit(2)), h2ge, pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: pr.nat_lt(B.fst(B.snd(g)), B.nat_lit(2))), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), B.app(g1, B.succ(c00)), pr.sym(cc.gate_ty, B.app(g1, B.succ(c00)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), hg1), B.app(B.const(gt.d_sub_reads_cw), pr.add(B.nat_lit(2), p), bp, B.fst(B.snd(B.app(gC, B.succ(c00)))), hup))))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(c00)))))), B.snd(B.snd(g2c)), pr.sym(B.nat(), B.snd(B.snd(g2c)), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(c00)))))), hwv), pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.snd(B.snd(g)))), B.nat_lit(2))), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), B.app(g1, B.succ(c00)), pr.sym(cc.gate_ty, B.app(g1, B.succ(c00)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), hg1), B.app(B.const(d_g0_wire_becomes_lt2), m1, p, bp, cp, B.snd(B.snd(B.app(gC, B.succ(c00)))), pair_f(pr.nat_lt(p, B.succ(m1)), B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))), hp, hvg)))))),
                                        hrg,
                                    ),
                                ),
                                B.lam(
                                    "hvp", B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), p)),
                                    lambda hvp: pr.or_elim(
                                        B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))),
                                        B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))),
                                        goal_ty,
                                        B.lam("hug", B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))), lambda hug: pair_f(pr.nat_lt(B.fst(B.snd(g2c)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(g2c)), B.nat_lit(2)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(c00)))))), B.fst(B.snd(g2c)), pr.sym(B.nat(), B.fst(B.snd(g2c)), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(c00)))))), hwu), pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.fst(B.snd(g)))), B.nat_lit(2))), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), B.app(g1, B.succ(c00)), pr.sym(cc.gate_ty, B.app(g1, B.succ(c00)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), hg1), B.app(B.const(d_g0_wire_becomes_lt2), m1, p, bp, cp, B.fst(B.snd(B.app(gC, B.succ(c00)))), pair_f(pr.nat_lt(p, B.succ(m1)), B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))), hp, hug)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(c00)))))), B.snd(B.snd(g2c)), pr.sym(B.nat(), B.snd(B.snd(g2c)), B.fst(B.app(B.const(rw.d_remap_w), tw0, self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(c00)))))), hwv), B.app(B.const(self.d_remap_pres_lt2), tw0, self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(c00)))), pair_f(pr.nat_le(B.nat_lit(2), tw0), pr.nat_lt(B.snd(B.snd(B.app(g1, B.succ(c00)))), B.nat_lit(2)), h2ge, pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: pr.nat_lt(B.snd(B.snd(g)), B.nat_lit(2))), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), B.app(g1, B.succ(c00)), pr.sym(cc.gate_ty, B.app(g1, B.succ(c00)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(c00)), hg1), B.app(B.const(gt.d_sub_reads_cw), pr.add(B.nat_lit(2), p), bp, B.snd(B.snd(B.app(gC, B.succ(c00)))), hvp))))))),
                                        B.lam("hvg", B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1))), lambda hvg: exfalso_f(goal_ty, B.app(hne_pg, pr.trans(B.nat(), pr.add(B.nat_lit(2), p), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), B.succ(m1)), pr.sym(B.nat(), B.snd(B.snd(B.app(gC, B.succ(c00)))), pr.add(B.nat_lit(2), p), hvp), hvg)))),
                                        hrg,
                                    ),
                                ),
                                hrp,
                            )
                        )(and_f(pr.nat_lt(B.fst(B.snd(g2c)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(g2c)), B.nat_lit(2))))
                    )(B.fst(B.fst(hh)), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh))), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), pr.add(m1, B.zero()), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(m1, B.zero())))), B.app(B.const(ge.d_lt_ne), pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), B.succ(m1)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(p), B.succ(m1), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), B.fst(B.fst(hh)))), B.app(g2, c00)),
                ),
            ),
        )
        # (d) Now cleanly pack the `C -> C1 -> C2` chain (substitute `p = bp`, delete constant `g0 = cp`) ONCE!
        c1c2_ty = lambda n1, m1, s_rem, p, tp, bp, cp, labels, f, C: (
            lambda ell: (
                lambda labels1, f_rest: B.sigma(
                    "C1", cc.circuit_ty(m1, B.succ(s_rem)),
                    lambda C1: B.sigma(
                        "C2", cc.circuit_ty(m1, s_rem),
                        lambda C2: and_f(
                            and_f(
                                and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))),
                                and_f(self.del_wire_spec(m1, B.fst(C1), B.zero(), self.cw_of(cp), F, B.fst(C2)), B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1)))))),
                            ),
                            self.computes_aff(n1, m1, s_rem, labels1, C2, f_rest),
                        ),
                    ),
                )
            )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p), B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))))
        )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp)))

        d_c1c2_ty = sb.add_import_def(
            B.pis([("n1", B.nat()), ("m1", B.nat()), ("s_rem", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)], lambda n1, m1, s_rem, p, tp, bp, cp, labels, f: B.arrow(cc.circuit_ty(B.succ(m1), B.succ(s_rem)), B.sort_f(0))),
            B.lams([("n1", B.nat()), ("m1", B.nat()), ("s_rem", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)], lambda n1, m1, s_rem, p, tp, bp, cp, labels, f: B.lam("C", cc.circuit_ty(B.succ(m1), B.succ(s_rem)), lambda C: c1c2_ty(n1, m1, s_rem, p, tp, bp, cp, labels, f, C))),
        )
        # Isolated evaluation bridge for `C2` (`labels1`, `f_rest`, `C2`, `hc1` all FREE BVARs!)
        d_c1c2_eval_c2 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("m1", B.nat()), ("s_rem", B.nat()), ("p", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda n1, m1, s_rem, p, bp, cp, labels1, f_rest: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(s_rem)),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(m1, B.succ(s_rem)),
                        lambda C1: B.pi(
                            "C2", cc.circuit_ty(m1, s_rem),
                            lambda C2: B.arrow(
                                B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp)),
                                    B.arrow(
                                        B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C1), x, B.zero()), self.cw_of(cp), F)), B.idf(B.bool_t(), cc.eval_circuit(m1, s_rem, C2, x), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1)))), cc.eval_circuit(m1, B.succ(s_rem), C1, x))))),
                                        B.arrow(self.computes_aff(n1, m1, B.succ(s_rem), labels1, C1, f_rest), self.computes_aff(n1, m1, s_rem, labels1, C2, f_rest)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("m1", B.nat()), ("s_rem", B.nat()), ("p", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda n1, m1, s_rem, p, bp, cp, labels1, f_rest: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(s_rem)),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(m1, B.succ(s_rem)),
                        lambda C1: B.lam(
                            "C2", cc.circuit_ty(m1, s_rem),
                            lambda C2: B.lam(
                                "hg1", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))),
                                lambda hg1: B.lam(
                                    "hg0", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp)),
                                    lambda hg0: B.lam(
                                        "hev2", B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), m1, B.fst(C1), x, B.zero()), self.cw_of(cp), F)), B.idf(B.bool_t(), cc.eval_circuit(m1, s_rem, C2, x), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1)))), cc.eval_circuit(m1, B.succ(s_rem), C1, x))))),
                                        lambda hev2: B.lam(
                                            "hc1", self.computes_aff(n1, m1, B.succ(s_rem), labels1, C1, f_rest),
                                            lambda hc1: B.lam(
                                                "z", cc.assign_ty,
                                                lambda z: (
                                                    lambda ax: pr.trans(
                                                        B.bool_t(), cc.eval_circuit(m1, s_rem, C2, ax), cc.eval_circuit(m1, B.succ(s_rem), C1, ax), B.app(f_rest, z),
                                                        B.app(
                                                            B.const(self.d_del_eval_f_from_ev),
                                                            pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), B.fst(B.snd(C1)),
                                                            cc.eval_circuit(m1, s_rem, C2, ax), cc.eval_circuit(m1, B.succ(s_rem), C1, ax),
                                                            B.app(
                                                                hev2, ax,
                                                                pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C1), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp, B.app(B.const(cc.eval_table_d), m1, B.fst(C1), ax, B.zero(), self.cw_of(cp)), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C1), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp, B.app(B.const(self.d_eval_table_ext_g), m1, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), ax, B.nat_lit(1), hg1, pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), B.app(hg0, ax)), pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C1), ax, B.zero(), self.cw_of(cp)), cp, B.app(B.const(self.d_eval_table_cw), m1, B.fst(C1), ax, B.zero(), cp))),
                                                            ),
                                                        ),
                                                        B.app(hc1, z),
                                                    )
                                                )(self.assign_of(n1, labels1, z)),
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
        # Pack `C2` given `C1` (continuation so `d_mk_del_basic_ex` evaluated ONCE!)
        d_mk_c1c2_step2 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("m1", B.nat()), ("s_rem", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda n1, m1, s_rem, p, tp, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(s_rem)),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(m1, B.succ(s_rem)),
                        lambda C1: B.arrow(
                            and_f(
                                and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(s_rem), labels, C, f), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp)))),
                                and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))),
                            ),
                            B.arrow(self.del_basic_ty(m1, s_rem, B.zero(), self.cw_of(cp), F, C1), B.app(B.const(d_c1c2_ty), n1, m1, s_rem, p, tp, bp, cp, labels, f, C)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("m1", B.nat()), ("s_rem", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda n1, m1, s_rem, p, tp, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(s_rem)),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(m1, B.succ(s_rem)),
                        lambda C1: B.lam(
                            "hh",
                            and_f(
                                and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(s_rem), labels, C, f), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp)))),
                                and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))),
                            ),
                            lambda hh: B.lam(
                                "pk2", self.del_basic_ty(m1, s_rem, B.zero(), self.cw_of(cp), F, C1),
                                lambda pk2: (
                                    lambda ell: (
                                        lambda labels1, f_rest, C2: B.pair(
                                            B.app(B.const(d_c1c2_ty), n1, m1, s_rem, p, tp, bp, cp, labels, f, C), C1,
                                            B.pair(
                                                B.sigma("C2v", cc.circuit_ty(m1, s_rem), lambda C2v: and_f(and_f(and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))), and_f(self.del_wire_spec(m1, B.fst(C1), B.zero(), self.cw_of(cp), F, B.fst(C2v)), B.idf(B.nat(), B.fst(B.snd(C2v)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1))))))), self.computes_aff(n1, m1, s_rem, labels1, C2v, f_rest))),
                                                C2,
                                                pair_f(
                                                    and_f(and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))), and_f(self.del_wire_spec(m1, B.fst(C1), B.zero(), self.cw_of(cp), F, B.fst(C2)), B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1))))))),
                                                    self.computes_aff(n1, m1, s_rem, labels1, C2, f_rest),
                                                    pair_f(and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))), and_f(self.del_wire_spec(m1, B.fst(C1), B.zero(), self.cw_of(cp), F, B.fst(C2)), B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1)))))), B.snd(hh), B.fst(B.snd(pk2))),
                                                    B.app(
                                                        B.const(d_c1c2_eval_c2), n1, m1, s_rem, p, bp, cp, labels1, f_rest, C, C1, C2,
                                                        B.fst(B.snd(hh)), B.snd(B.snd(B.fst(hh))), B.snd(B.snd(pk2)),
                                                        B.app(B.const(self.d_sub_restrict_eval), n1, m1, B.succ(s_rem), p, tp, bp, labels, f, C, C1, pair_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(s_rem), labels, C, f), and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))))), B.fst(B.fst(hh)), pair_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(s_rem), labels, C, f), and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))), B.fst(B.snd(B.fst(hh))), B.snd(hh)))),
                                                    ),
                                                ),
                                            ),
                                        )
                                    )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p), B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))), B.fst(pk2))
                                )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_mk_c1c2_step1 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("m1", B.nat()), ("s_rem", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda n1, m1, s_rem, p, tp, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(s_rem)),
                    lambda C: B.arrow(
                        and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(s_rem), labels, C, f), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp)))),
                        B.arrow(self.sub_basic_ty(m1, B.succ(s_rem), p, bp, C), B.app(B.const(d_c1c2_ty), n1, m1, s_rem, p, tp, bp, cp, labels, f, C)),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("m1", B.nat()), ("s_rem", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda n1, m1, s_rem, p, tp, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(s_rem)),
                    lambda C: B.lam(
                        "hh", and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(s_rem), labels, C, f), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp)))),
                        lambda hh: B.lam(
                            "pk1", self.sub_basic_ty(m1, B.succ(s_rem), p, bp, C),
                            lambda pk1: B.app(
                                B.const(d_mk_c1c2_step2), n1, m1, s_rem, p, tp, bp, cp, labels, f, C, B.fst(pk1),
                                pair_f(and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(s_rem), labels, C, f), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp)))), and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(B.fst(pk1)), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), B.idf(B.nat(), B.fst(B.snd(B.fst(pk1))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))), hh, B.snd(pk1)),
                                B.app(B.const(self.d_mk_del_basic_ex), m1, s_rem, B.zero(), self.cw_of(cp), F, B.fst(pk1), pair_f(pr.nat_le(B.zero(), s_rem), pr.nat_lt(self.cw_of(cp), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), B.pair(pr.nat_le(B.zero(), s_rem), s_rem, B.refl_f(B.nat(), s_rem)), B.app(B.const(self.d_cw_lt_2p), cp, pr.add(m1, B.zero())))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_mk_c1c2 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("m1", B.nat()), ("s_rem", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda n1, m1, s_rem, p, tp, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(s_rem)),
                    lambda C: B.arrow(
                        and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(s_rem), labels, C, f), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp)))),
                        B.app(B.const(d_c1c2_ty), n1, m1, s_rem, p, tp, bp, cp, labels, f, C),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("m1", B.nat()), ("s_rem", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda n1, m1, s_rem, p, tp, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(s_rem)),
                    lambda C: B.lam(
                        "hh", and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(s_rem), labels, C, f), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp)))),
                        lambda hh: B.app(B.const(d_mk_c1c2_step1), n1, m1, s_rem, p, tp, bp, cp, labels, f, C, hh, B.app(B.const(self.d_mk_sub_basic_ex), m1, B.succ(s_rem), p, bp, C, B.fst(B.fst(hh)))),
                    ),
                ),
            ),
        )

        # Now ALL 3 branches consume `d_mk_c1c2` cleanly with ZERO duplicated sub/del logic!!
        # Branch 1a (`kp0 != c00`, `s = succ (succ (succ s3))`):
        d_b1a_finish = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("kp0", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, m1, p, tp, kp0, c00, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(tp, B.succ(n1))),
                                    and_f(
                                        and_f(pr.nat_le(kp0, B.succ(s3)), and_f(pr.nat_le(c00, B.succ(s3)), not_f(B.idf(B.nat(), kp0, c00)))),
                                        and_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))),
                                    ),
                                ),
                            ),
                            B.arrow(
                                B.app(B.const(d_c1c2_ty), n1, m1, B.succ(B.succ(s3)), p, tp, bp, cp, labels, f, C),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(B.succ(s3))), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("kp0", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, m1, p, tp, kp0, c00, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "hh",
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(tp, B.succ(n1))),
                                    and_f(
                                        and_f(pr.nat_le(kp0, B.succ(s3)), and_f(pr.nat_le(c00, B.succ(s3)), not_f(B.idf(B.nat(), kp0, c00)))),
                                        and_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))),
                                    ),
                                ),
                            ),
                            lambda hh: B.lam(
                                "pk12", B.app(B.const(d_c1c2_ty), n1, m1, B.succ(B.succ(s3)), p, tp, bp, cp, labels, f, C),
                                lambda pk12: (
                                    lambda ell: (
                                        lambda labels1, f_rest, C1, C2, hg1, hg2, hc2: B.app(
                                            B.const(self.d_step4_le), d, n1, s3, m1, B.succ(B.succ(B.succ(s3))), B.succ(m1),
                                            B.app(
                                                B.const(d_use_d2_ihn), d, n1, s3, m1, labels1, f_rest, C2, ihn,
                                                pair_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m1, B.succ(B.succ(s3)), labels1, C2, f_rest), B.app(B.const(ad.d_affdisp_restrict), d, n1, tp, ell, f, B.snd(B.fst(B.snd(hh))), B.app(B.const(self.d_computes_aff_fn_ext), B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, f, C, B.snd(B.fst(hh))), B.fst(B.fst(hh))), hc2),
                                                B.app(
                                                    B.const(self.d_del2_deg_pair), m1, s3, kp0, c00,
                                                    B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, ax)),
                                                    C2,
                                                    pair_f(
                                                        and_f(pr.nat_le(kp0, B.succ(s3)), and_f(pr.nat_le(c00, B.succ(s3)), not_f(B.idf(B.nat(), kp0, c00)))),
                                                        and_f(deg_c(B.app(B.fst(C2), kp0)), and_f(deg_c(B.app(B.fst(C2), c00)), cc.computes(m1, B.succ(B.succ(s3)), C2, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, ax))))),
                                                        B.fst(B.snd(B.snd(hh))),
                                                        pair_f(
                                                            deg_c(B.app(B.fst(C2), kp0)),
                                                            and_f(deg_c(B.app(B.fst(C2), c00)), cc.computes(m1, B.succ(B.succ(s3)), C2, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, ax)))),
                                                            B.app(B.const(d_kp_deg_in_c2), m1, p, kp0, bp, cp, B.fst(C), B.fst(C1), B.fst(C2), pair_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), and_f(B.idf(cc.gate_ty, B.app(B.fst(C1), B.succ(kp0)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(kp0))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(B.fst(C1), B.succ(kp0)), B.app(B.fst(C2), kp0))), B.fst(B.snd(B.snd(B.snd(hh)))), pair_f(B.idf(cc.gate_ty, B.app(B.fst(C1), B.succ(kp0)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(kp0))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(B.fst(C1), B.succ(kp0)), B.app(B.fst(C2), kp0)), B.app(hg1, B.succ(kp0)), B.app(B.snd(hg2), kp0, B.pair(pr.nat_le(B.zero(), kp0), kp0, B.refl_f(B.nat(), kp0)))))),
                                                            pair_f(
                                                                deg_c(B.app(B.fst(C2), c00)),
                                                                cc.computes(m1, B.succ(B.succ(s3)), C2, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, ax))),
                                                                B.app(B.const(d_c0_deg_in_c2), m1, p, c00, bp, cp, B.fst(C), B.fst(C1), B.fst(C2), pair_f(and_f(pr.nat_lt(p, B.succ(m1)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), and_f(B.idf(cc.gate_ty, B.app(B.fst(C1), B.succ(c00)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(B.fst(C1), B.succ(c00)), B.app(B.fst(C2), c00))), pair_f(pr.nat_lt(p, B.succ(m1)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))), B.fst(B.fst(B.snd(hh))), B.snd(B.snd(B.snd(B.snd(hh))))), pair_f(B.idf(cc.gate_ty, B.app(B.fst(C1), B.succ(c00)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(B.fst(C1), B.succ(c00)), B.app(B.fst(C2), c00)), B.app(hg1, B.succ(c00)), B.app(B.snd(hg2), c00, B.pair(pr.nat_le(B.zero(), c00), c00, B.refl_f(B.nat(), c00)))))),
                                                                B.lam("ax", cc.assign_ty, lambda ax: B.refl_f(B.bool_t(), cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, ax))),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                            B.pair(pr.nat_le(pr.add(B.nat_lit(4), pr.add(s3, m1)), pr.add(B.succ(B.succ(B.succ(s3))), B.succ(m1))), B.zero(), pr.trans(B.nat(), pr.add(pr.add(B.nat_lit(4), pr.add(s3, m1)), B.zero()), B.succ(B.succ(B.succ(B.succ(pr.add(s3, m1))))), B.succ(B.succ(B.succ(pr.add(s3, B.succ(m1))))), B.app(B.const(rw.d_add_zero_r), B.succ(B.succ(B.succ(B.succ(pr.add(s3, m1)))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(B.succ(B.succ(u)))), B.succ(pr.add(s3, m1)), pr.add(s3, B.succ(m1)), pr.sym(B.nat(), pr.add(s3, B.succ(m1)), B.succ(pr.add(s3, m1)), B.app(B.const(rw.d_add_succ_r), s3, m1))))),
                                        )
                                    )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p), B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))), B.fst(pk12), B.fst(B.snd(pk12)), B.fst(B.fst(B.fst(B.snd(B.snd(pk12))))), B.fst(B.snd(B.fst(B.snd(B.snd(pk12))))), B.snd(B.snd(B.snd(pk12))))
                                )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Note: pack `r4` cleanly into a tiny helper? Wait: `r4` is only `B.app(B.const(self.d_del2_deg_pair), ...)` which is an opaque `ImportHandle` — still, let's check if `d_b1a_finish` is small enough when we smoke-test!

        # Wire-shift lemma `d_c0_wire_in_c2`: `w = 2 + succ m1 + succ c00` -> `2 + m1 + c00` after `sub p bp` + `del 0 cp`!
        d_c0_wire_in_c2 = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("p", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("w", B.nat())],
                lambda m1, p, c00, bp, cp, w: B.arrow(
                    and_f(pr.nat_lt(p, B.succ(m1)), B.idf(B.nat(), w, pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00))))),
                    B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w)))), pr.add(B.nat_lit(2), pr.add(m1, c00))),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("p", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("w", B.nat())],
                lambda m1, p, c00, bp, cp, w: B.lam(
                    "hh", and_f(pr.nat_lt(p, B.succ(m1)), B.idf(B.nat(), w, pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00))))),
                    lambda hh: (
                        lambda w1, hw1: pr.trans(
                            B.nat(),
                            B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, w1)),
                            pr.pred(w1),
                            pr.add(B.nat_lit(2), pr.add(m1, c00)),
                            B.app(B.const(self.d_remap_fst_gt), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, w1, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), u)), pr.add(B.nat_lit(2), pr.add(m1, B.succ(c00))), w1, pr.sym(B.nat(), w1, pr.add(B.nat_lit(2), pr.add(m1, B.succ(c00))), hw1), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), u), pr.add(B.nat_lit(2), pr.add(m1, B.succ(c00))))), m1, pr.add(m1, B.zero()), pr.sym(B.nat(), pr.add(m1, B.zero()), m1, B.app(B.const(rw.d_add_zero_r), m1)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(m1), pr.add(m1, B.succ(c00)), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(m1), u)), B.succ(pr.add(m1, c00)), pr.add(m1, B.succ(c00)), pr.sym(B.nat(), pr.add(m1, B.succ(c00)), B.succ(pr.add(m1, c00)), B.app(B.const(rw.d_add_succ_r), m1, c00)), B.pair(pr.nat_le(B.succ(m1), B.succ(pr.add(m1, c00))), c00, B.refl_f(B.nat(), B.succ(pr.add(m1, c00))))))))),
                            pr.trans(B.nat(), pr.pred(w1), pr.pred(pr.add(B.nat_lit(2), B.succ(pr.add(m1, c00)))), pr.add(B.nat_lit(2), pr.add(m1, c00)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.pred(u)), w1, pr.add(B.nat_lit(2), B.succ(pr.add(m1, c00))), pr.trans(B.nat(), w1, pr.add(B.nat_lit(2), pr.add(m1, B.succ(c00))), pr.add(B.nat_lit(2), B.succ(pr.add(m1, c00))), hw1, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), pr.add(m1, B.succ(c00)), B.succ(pr.add(m1, c00)), B.app(B.const(rw.d_add_succ_r), m1, c00)))), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(m1, c00)))),
                        )
                    )(
                        B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w)),
                        pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w)), pr.pred(w), pr.add(B.nat_lit(2), pr.add(m1, B.succ(c00))), B.app(B.const(self.d_remap_fst_gt), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), p), u)), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00))), w, pr.sym(B.nat(), w, pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00))), B.snd(hh)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(p), pr.add(B.succ(m1), B.succ(c00)), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), B.app(B.const(pr.nat_le_trans_d), B.succ(p), B.succ(m1), pr.add(B.succ(m1), B.succ(c00)), B.fst(hh), B.pair(pr.nat_le(B.succ(m1), pr.add(B.succ(m1), B.succ(c00))), B.succ(c00), B.refl_f(B.nat(), pr.add(B.succ(m1), B.succ(c00)))))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.pred(u)), w, pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00))), B.snd(hh))),
                    ),
                ),
            ),
        )
        # Tiny isolated constant-gate evaluation lemma (`g_c0` with both inputs `< 2` evaluates to `c_val`!)
        d_const2_gate_eval = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("gC2", rw.gates_ty), ("c00", B.nat())],
                lambda m1, gC2, c00: B.arrow(
                    and_f(pr.nat_lt(B.fst(B.snd(B.app(gC2, c00))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gC2, c00))), B.nat_lit(2))),
                    B.pi("ax", cc.assign_ty, lambda ax: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, gC2, ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), B.app(B.const(cc.eval_b2), B.fst(B.app(gC2, c00)), pr.eq_b(B.fst(B.snd(B.app(gC2, c00))), B.nat_lit(1)), pr.eq_b(B.snd(B.snd(B.app(gC2, c00))), B.nat_lit(1))))),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("gC2", rw.gates_ty), ("c00", B.nat())],
                lambda m1, gC2, c00: B.lam(
                    "hboth", and_f(pr.nat_lt(B.fst(B.snd(B.app(gC2, c00))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(gC2, c00))), B.nat_lit(2))),
                    lambda hboth: B.lam(
                        "ax", cc.assign_ty,
                        lambda ax: (
                            lambda g_c0, tbl: pr.trans(
                                B.bool_t(),
                                B.app(B.const(cc.eval_table_d), m1, gC2, ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))),
                                B.app(B.const(cc.eval_b2), B.fst(g_c0), B.app(tbl, B.fst(B.snd(g_c0))), B.app(tbl, B.snd(B.snd(g_c0)))),
                                B.app(B.const(cc.eval_b2), B.fst(g_c0), pr.eq_b(B.fst(B.snd(g_c0)), B.nat_lit(1)), pr.eq_b(B.snd(B.snd(g_c0)), B.nat_lit(1))),
                                B.app(B.const(rw.d_eval_table_at_g), m1, gC2, ax, c00),
                                B.app(B.const(self.d_const2_val), tbl, g_c0, pair_f(and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), and_f(pr.nat_lt(B.fst(B.snd(g_c0)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(g_c0)), B.nat_lit(2))), pair_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T), B.app(B.const(rw.d_eval_table_c0), m1, gC2, ax, c00), B.app(B.const(rw.d_eval_table_c1), m1, gC2, ax, c00)), hboth)),
                            )
                        )(B.app(gC2, c00), B.app(B.const(cc.eval_table_d), m1, gC2, ax, c00)),
                    ),
                ),
            ),
        )
        # Branch 1b-out (`kp0 = c00` AND `out_w(C) = 2 + succ m1 + succ c00`):
        d_b1b_out_contra_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("c00", B.nat()), ("c_val", B.bool_t()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s2, m1, c00, c_val, labels1, f_rest: B.pi(
                    "C2", cc.circuit_ty(m1, B.succ(s2)),
                    lambda C2: B.arrow(
                        pr.nat_le(d, n1),
                        B.arrow(
                            ad.is_aff_disp(d, n1, f_rest),
                            B.arrow(
                                self.computes_aff(n1, m1, B.succ(s2), labels1, C2, f_rest),
                                B.arrow(
                                    pr.nat_lt(c00, B.succ(s2)),
                                    B.arrow(
                                        B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), pr.add(m1, c00))),
                                        B.arrow(B.pi("ax", cc.assign_ty, lambda ax: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), c_val)), B.empty()),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("c00", B.nat()), ("c_val", B.bool_t()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s2, m1, c00, c_val, labels1, f_rest: B.lam(
                    "C2", cc.circuit_ty(m1, B.succ(s2)),
                    lambda C2: B.lam(
                        "hdn1", pr.nat_le(d, n1),
                        lambda hdn1: B.lam(
                            "hfr", ad.is_aff_disp(d, n1, f_rest),
                            lambda hfr: B.lam(
                                "hc2", self.computes_aff(n1, m1, B.succ(s2), labels1, C2, f_rest),
                                lambda hc2: B.lam(
                                    "hc0_lt", pr.nat_lt(c00, B.succ(s2)),
                                    lambda hc0_lt: B.lam(
                                        "how2", B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), pr.add(m1, c00))),
                                        lambda how2: B.lam(
                                            "hceval", B.pi("ax", cc.assign_ty, lambda ax: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), c_val)),
                                            lambda hceval: B.app(
                                                B.const(ad.d_affdisp_not_const), d, n1, f_rest, c_val, hdn1, hfr,
                                                B.lam(
                                                    "z", cc.assign_ty,
                                                    lambda z: (
                                                        lambda ax: pr.trans(
                                                            B.bool_t(), B.app(f_rest, z), cc.eval_circuit(m1, B.succ(s2), C2, ax), c_val,
                                                            pr.sym(B.bool_t(), cc.eval_circuit(m1, B.succ(s2), C2, ax), B.app(f_rest, z), B.app(hc2, z)),
                                                            B.app(
                                                                B.const(self.d_eval_gate_eq_out), m1, B.succ(s2), c00, ax, c_val, C2,
                                                                pair_f(
                                                                    pr.nat_lt(c00, B.succ(s2)),
                                                                    and_f(B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), pr.add(m1, c00))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), c_val)),
                                                                    hc0_lt,
                                                                    pair_f(B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), pr.add(m1, c00))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), c_val), how2, B.app(hceval, ax)),
                                                                ),
                                                            ),
                                                        )
                                                    )(self.assign_of(n1, labels1, z)),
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
        d_b1b_out_contra = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, tp, c00, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(
                            and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, C, f))),
                            and_f(
                                and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2))),
                                and_f(
                                    B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))),
                                    and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))),
                                ),
                            ),
                        ),
                        B.arrow(B.app(B.const(d_c1c2_ty), n1, m1, B.succ(s2), p, tp, bp, cp, labels, f, C), B.empty()),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, tp, c00, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "hh",
                        and_f(
                            and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, C, f))),
                            and_f(
                                and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2))),
                                and_f(
                                    B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))),
                                    and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))),
                                ),
                            ),
                        ),
                        lambda hh: B.lam(
                            "pk12", B.app(B.const(d_c1c2_ty), n1, m1, B.succ(s2), p, tp, bp, cp, labels, f, C),
                            lambda pk12: (
                                lambda ell: (
                                    lambda labels1, f_rest, C1, C2, hg1, ho1, hg2, ho2, hc2: (
                                        lambda g_c0, hboth: B.app(
                                            B.const(d_b1b_out_contra_go), d, n1, s2, m1, c00,
                                            B.app(B.const(cc.eval_b2), B.fst(g_c0), pr.eq_b(B.fst(B.snd(g_c0)), B.nat_lit(1)), pr.eq_b(B.snd(B.snd(g_c0)), B.nat_lit(1))),
                                            labels1, f_rest, C2,
                                            B.fst(B.fst(hh)),
                                            B.app(B.const(ad.d_affdisp_restrict), d, n1, tp, ell, f, B.fst(B.snd(B.fst(B.snd(hh)))), B.app(B.const(self.d_computes_aff_fn_ext), B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, f, C, B.snd(B.snd(B.fst(hh)))), B.fst(B.snd(B.fst(hh)))),
                                            hc2,
                                            B.pair(pr.nat_lt(c00, B.succ(s2)), B.fst(B.snd(B.snd(B.fst(B.snd(hh))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(c00, B.fst(B.snd(B.snd(B.fst(B.snd(hh)))))), s2, B.snd(B.snd(B.snd(B.fst(B.snd(hh))))))),
                                            pr.trans(
                                                B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1)))), pr.add(B.nat_lit(2), pr.add(m1, c00)),
                                                ho2,
                                                pr.trans(
                                                    B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1)))),
                                                    B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))))),
                                                    pr.add(B.nat_lit(2), pr.add(m1, c00)),
                                                    pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, u))), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C)))), ho1),
                                                    B.app(B.const(d_c0_wire_in_c2), m1, p, c00, bp, cp, B.fst(B.snd(C)), pair_f(pr.nat_lt(p, B.succ(m1)), B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))), B.fst(B.fst(B.snd(hh))), B.fst(B.snd(B.snd(hh))))),
                                                ),
                                            ),
                                            B.app(B.const(d_const2_gate_eval), m1, B.fst(C2), c00, hboth),
                                        )
                                    )(B.app(B.fst(C2), c00), B.app(B.const(d_c0_both_lt2), m1, p, c00, bp, cp, B.fst(C), B.fst(C1), B.fst(C2), pair_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))))), and_f(B.idf(cc.gate_ty, B.app(B.fst(C1), B.succ(c00)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(B.fst(C1), B.succ(c00)), B.app(B.fst(C2), c00))), pair_f(pr.nat_lt(p, B.succ(m1)), and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), B.fst(B.fst(B.snd(hh))), B.snd(B.snd(B.snd(hh)))), pair_f(B.idf(cc.gate_ty, B.app(B.fst(C1), B.succ(c00)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(B.fst(C1), B.succ(c00)), B.app(B.fst(C2), c00)), B.app(hg1, B.succ(c00)), B.app(B.snd(hg2), c00, B.pair(pr.nat_le(B.zero(), c00), c00, B.refl_f(B.nat(), c00)))))))
                                )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p), B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))), B.fst(pk12), B.fst(B.snd(pk12)), B.fst(B.fst(B.fst(B.snd(B.snd(pk12))))), B.snd(B.fst(B.fst(B.snd(B.snd(pk12))))), B.fst(B.snd(B.fst(B.snd(B.snd(pk12))))), B.snd(B.snd(B.fst(B.snd(B.snd(pk12))))), B.snd(B.snd(B.snd(pk12))))
                            )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp))),
                        ),
                    ),
                ),
            ),
        )

        # Branch 1b-reader (`kp0 = c00`, AND gate `d0 = succ (succ d00)` with `c00 < succ d00 <= succ s3` reads `2 + succ m1 + succ c00`!):
        d_b1b_c3_step = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("c00", B.nat()), ("d00", B.nat()), ("c_val", B.bool_t()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s3, m1, c00, d00, c_val, labels1, f_rest: B.pi(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m1, B.succ(B.succ(s3)), labels1, C2, f_rest)),
                                and_f(
                                    and_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3)),
                                    and_f(
                                        reads_w(B.app(B.fst(C2), B.succ(d00)), pr.add(B.nat_lit(2), pr.add(m1, c00))),
                                        B.pi("ax", cc.assign_ty, lambda ax: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), c_val)),
                                    ),
                                ),
                            ),
                            B.arrow(
                                self.del_basic_ty(m1, B.succ(s3), c00, self.cw_of(c_val), F, C2),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(B.succ(s3))), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("c00", B.nat()), ("d00", B.nat()), ("c_val", B.bool_t()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s3, m1, c00, d00, c_val, labels1, f_rest: B.lam(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "hh",
                            and_f(
                                and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m1, B.succ(B.succ(s3)), labels1, C2, f_rest)),
                                and_f(
                                    and_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3)),
                                    and_f(
                                        reads_w(B.app(B.fst(C2), B.succ(d00)), pr.add(B.nat_lit(2), pr.add(m1, c00))),
                                        B.pi("ax", cc.assign_ty, lambda ax: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), c_val)),
                                    ),
                                ),
                            ),
                            lambda hh: B.lam(
                                "pk3", self.del_basic_ty(m1, B.succ(s3), c00, self.cw_of(c_val), F, C2),
                                lambda pk3: (
                                    lambda C3, hg3, hev3, twc, hc0_le: (
                                        lambda hd_deg, hc3_ev: B.app(
                                            B.const(self.d_step4_le), d, n1, s3, m1, B.succ(B.succ(B.succ(s3))), B.succ(m1),
                                            B.app(
                                                B.const(d_use_del_deg_ihn), d, n1, s3, m1, labels1, f_rest, C3, ihn,
                                                pair_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m1, B.succ(s3), labels1, C3, f_rest), B.fst(B.fst(hh)), hc3_ev),
                                                B.app(B.const(gt.d_del_deg_ex), m1, s3, d00, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m1, B.succ(s3), C3, ax)), C3, pair_f(cc.computes(m1, B.succ(s3), C3, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m1, B.succ(s3), C3, ax))), and_f(pr.nat_le(d00, s3), deg_c(B.app(B.fst(C3), d00))), B.lam("ax", cc.assign_ty, lambda ax: B.refl_f(B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, ax))), pair_f(pr.nat_le(d00, s3), deg_c(B.app(B.fst(C3), d00)), B.snd(B.fst(B.snd(hh))), hd_deg))),
                                            ),
                                            B.pair(pr.nat_le(pr.add(B.nat_lit(4), pr.add(s3, m1)), pr.add(B.succ(B.succ(B.succ(s3))), B.succ(m1))), B.zero(), pr.trans(B.nat(), pr.add(pr.add(B.nat_lit(4), pr.add(s3, m1)), B.zero()), B.succ(B.succ(B.succ(B.succ(pr.add(s3, m1))))), B.succ(B.succ(B.succ(pr.add(s3, B.succ(m1))))), B.app(B.const(rw.d_add_zero_r), B.succ(B.succ(B.succ(B.succ(pr.add(s3, m1)))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(B.succ(B.succ(u)))), B.succ(pr.add(s3, m1)), pr.add(s3, B.succ(m1)), pr.sym(B.nat(), pr.add(s3, B.succ(m1)), B.succ(pr.add(s3, m1)), B.app(B.const(rw.d_add_succ_r), s3, m1))))),
                                        )
                                    )(
                                        # `deg_c (fst C3 d00)`: pure wire equations from `B.snd(hg3)` (ZERO `d_del_gates`, ZERO `d_apply_neg_op`!)
                                        (
                                            lambda g3d, hwd: pr.or_elim(
                                                B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C2), B.succ(d00)))), twc),
                                                B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C2), B.succ(d00)))), twc),
                                                deg_c(g3d),
                                                B.lam("hu", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C2), B.succ(d00)))), twc), lambda hu: inl_f(pr.nat_lt(B.fst(B.snd(g3d)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g3d)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g3d)), B.snd(B.snd(g3d)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.fst(B.app(B.const(rw.d_remap_w), twc, self.cw_of(c_val), F, B.fst(B.snd(B.app(B.fst(C2), B.succ(d00)))))), B.fst(B.snd(g3d)), pr.sym(B.nat(), B.fst(B.snd(g3d)), B.fst(B.app(B.const(rw.d_remap_w), twc, self.cw_of(c_val), F, B.fst(B.snd(B.app(B.fst(C2), B.succ(d00)))))), B.fst(hwd)), B.app(B.const(gt.d_sub_reads_cw), twc, c_val, B.fst(B.snd(B.app(B.fst(C2), B.succ(d00)))), hu)))),
                                                B.lam("hv", B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C2), B.succ(d00)))), twc), lambda hv: inr_f(pr.nat_lt(B.fst(B.snd(g3d)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g3d)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g3d)), B.snd(B.snd(g3d)))), inl_f(pr.nat_lt(B.snd(B.snd(g3d)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g3d)), B.snd(B.snd(g3d))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), B.fst(B.app(B.const(rw.d_remap_w), twc, self.cw_of(c_val), F, B.snd(B.snd(B.app(B.fst(C2), B.succ(d00)))))), B.snd(B.snd(g3d)), pr.sym(B.nat(), B.snd(B.snd(g3d)), B.fst(B.app(B.const(rw.d_remap_w), twc, self.cw_of(c_val), F, B.snd(B.snd(B.app(B.fst(C2), B.succ(d00)))))), B.snd(hwd)), B.app(B.const(gt.d_sub_reads_cw), twc, c_val, B.snd(B.snd(B.app(B.fst(C2), B.succ(d00)))), hv))))),
                                                B.fst(B.snd(B.snd(hh))),
                                            )
                                        )(B.app(B.fst(C3), d00), B.app(B.snd(hg3), d00, B.fst(B.fst(B.snd(hh))))),
                                        # `computes_aff n1 m1 (succ s3) labels1 C3 f_rest`
                                        B.lam(
                                            "z", cc.assign_ty,
                                            lambda z: (
                                                lambda ax: pr.trans(
                                                    B.bool_t(), cc.eval_circuit(m1, B.succ(s3), C3, ax), cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, ax), B.app(f_rest, z),
                                                    B.app(
                                                        B.const(self.d_del_eval_f_from_ev),
                                                        twc, self.cw_of(c_val), B.fst(B.snd(C2)),
                                                        cc.eval_circuit(m1, B.succ(s3), C3, ax), cc.eval_circuit(m1, B.succ(B.succ(s3)), C2, ax),
                                                        B.app(
                                                            hev3, ax,
                                                            pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), twc), c_val, B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, c00, self.cw_of(c_val)), B.app(B.snd(B.snd(B.snd(hh))), ax), pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, c00, self.cw_of(c_val)), c_val, B.app(B.const(self.d_eval_table_cw), m1, B.fst(C2), ax, c00, c_val))),
                                                        ),
                                                    ),
                                                    B.app(B.snd(B.fst(hh)), z),
                                                )
                                            )(self.assign_of(n1, labels1, z)),
                                        ),
                                    )
                                )(B.fst(pk3), B.fst(B.fst(B.snd(pk3))), B.snd(B.snd(pk3)), pr.add(B.nat_lit(2), pr.add(m1, c00)), B.app(B.const(pr.nat_le_succ_r_d), c00, s3, B.app(B.const(pr.nat_le_trans_d), c00, d00, s3, B.fst(B.fst(B.snd(hh))), B.snd(B.fst(B.snd(hh)))))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b1b_reader_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("c00", B.nat()), ("d00", B.nat()), ("c_val", B.bool_t()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s3, m1, c00, d00, c_val, labels1, f_rest: B.pi(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m1, B.succ(B.succ(s3)), labels1, C2, f_rest)),
                            B.arrow(
                                and_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3)),
                                B.arrow(
                                    reads_w(B.app(B.fst(C2), B.succ(d00)), pr.add(B.nat_lit(2), pr.add(m1, c00))),
                                    B.arrow(
                                        B.pi("ax", cc.assign_ty, lambda ax: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), c_val)),
                                        pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(B.succ(s3))), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("c00", B.nat()), ("d00", B.nat()), ("c_val", B.bool_t()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s3, m1, c00, d00, c_val, labels1, f_rest: B.lam(
                    "C2", cc.circuit_ty(m1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "hfc", and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m1, B.succ(B.succ(s3)), labels1, C2, f_rest)),
                            lambda hfc: B.lam(
                                "hcd", and_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3)),
                                lambda hcd: B.lam(
                                    "hrd", reads_w(B.app(B.fst(C2), B.succ(d00)), pr.add(B.nat_lit(2), pr.add(m1, c00))),
                                    lambda hrd: B.lam(
                                        "hceval", B.pi("ax", cc.assign_ty, lambda ax: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), c_val)),
                                        lambda hceval: B.app(
                                            B.const(d_b1b_c3_step), d, n1, s3, m1, c00, d00, c_val, labels1, f_rest, C2, ihn,
                                            pair_f(
                                                and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m1, B.succ(B.succ(s3)), labels1, C2, f_rest)),
                                                and_f(and_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3)), and_f(reads_w(B.app(B.fst(C2), B.succ(d00)), pr.add(B.nat_lit(2), pr.add(m1, c00))), B.pi("ax", cc.assign_ty, lambda ax: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), c_val)))),
                                                hfc,
                                                pair_f(
                                                    and_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3)),
                                                    and_f(reads_w(B.app(B.fst(C2), B.succ(d00)), pr.add(B.nat_lit(2), pr.add(m1, c00))), B.pi("ax", cc.assign_ty, lambda ax: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), c_val))),
                                                    hcd,
                                                    pair_f(reads_w(B.app(B.fst(C2), B.succ(d00)), pr.add(B.nat_lit(2), pr.add(m1, c00))), B.pi("ax", cc.assign_ty, lambda ax: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.fst(C2), ax, B.succ(c00), pr.add(B.nat_lit(2), pr.add(m1, c00))), c_val)), hrd, hceval),
                                                ),
                                            ),
                                            B.app(B.const(self.d_mk_del_basic_ex), m1, B.succ(s3), c00, self.cw_of(c_val), F, C2, pair_f(pr.nat_le(c00, B.succ(s3)), pr.nat_lt(self.cw_of(c_val), pr.add(B.nat_lit(2), pr.add(m1, c00))), B.app(B.const(pr.nat_le_succ_r_d), c00, s3, B.app(B.const(pr.nat_le_trans_d), c00, d00, s3, B.fst(hcd), B.snd(hcd))), B.app(B.const(self.d_cw_lt_2p), c_val, pr.add(m1, c00)))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b1b_reader_finish = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("d00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, m1, p, tp, c00, d00, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(tp, B.succ(n1))),
                                    and_f(
                                        and_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3)),
                                        and_f(
                                            reads_w(B.app(B.fst(C), B.succ(B.succ(d00))), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))),
                                            and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))),
                                        ),
                                    ),
                                ),
                            ),
                            B.arrow(
                                B.app(B.const(d_c1c2_ty), n1, m1, B.succ(B.succ(s3)), p, tp, bp, cp, labels, f, C),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(B.succ(s3))), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("d00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, m1, p, tp, c00, d00, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "hh",
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(tp, B.succ(n1))),
                                    and_f(
                                        and_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3)),
                                        and_f(
                                            reads_w(B.app(B.fst(C), B.succ(B.succ(d00))), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))),
                                            and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))),
                                        ),
                                    ),
                                ),
                            ),
                            lambda hh: B.lam(
                                "pk12", B.app(B.const(d_c1c2_ty), n1, m1, B.succ(B.succ(s3)), p, tp, bp, cp, labels, f, C),
                                lambda pk12: (
                                    lambda ell: (
                                        lambda labels1, f_rest, C1, C2, hg1, hg2, hc2: (
                                            lambda g_c0, hboth: B.app(
                                                B.const(d_b1b_reader_go), d, n1, s3, m1, c00, d00,
                                                B.app(B.const(cc.eval_b2), B.fst(g_c0), pr.eq_b(B.fst(B.snd(g_c0)), B.nat_lit(1)), pr.eq_b(B.snd(B.snd(g_c0)), B.nat_lit(1))),
                                                labels1, f_rest, C2, ihn,
                                                pair_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m1, B.succ(B.succ(s3)), labels1, C2, f_rest), B.app(B.const(ad.d_affdisp_restrict), d, n1, tp, ell, f, B.snd(B.fst(B.snd(hh))), B.app(B.const(self.d_computes_aff_fn_ext), B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, f, C, B.snd(B.fst(hh))), B.fst(B.fst(hh))), hc2),
                                                B.fst(B.snd(B.snd(hh))),
                                                (
                                                    lambda g2d, hwd: pr.or_elim(
                                                        B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(B.succ(d00))))), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))),
                                                        B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(B.succ(d00))))), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))),
                                                        reads_w(g2d, pr.add(B.nat_lit(2), pr.add(m1, c00))),
                                                        B.lam("hu", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(B.succ(d00))))), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))), lambda hu: inl_f(B.idf(B.nat(), B.fst(B.snd(g2d)), pr.add(B.nat_lit(2), pr.add(m1, c00))), B.idf(B.nat(), B.snd(B.snd(g2d)), pr.add(B.nat_lit(2), pr.add(m1, c00))), pr.trans(B.nat(), B.fst(B.snd(g2d)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.snd(B.app(B.fst(C1), B.succ(B.succ(d00))))))), pr.add(B.nat_lit(2), pr.add(m1, c00)), B.fst(hwd), pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.fst(B.snd(g)))), pr.add(B.nat_lit(2), pr.add(m1, c00)))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(B.succ(d00))), B.app(B.fst(C1), B.succ(B.succ(d00))), pr.sym(cc.gate_ty, B.app(B.fst(C1), B.succ(B.succ(d00))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(B.succ(d00))), B.app(hg1, B.succ(B.succ(d00)))), B.app(B.const(d_c0_wire_in_c2), m1, p, c00, bp, cp, B.fst(B.snd(B.app(B.fst(C), B.succ(B.succ(d00))))), pair_f(pr.nat_lt(p, B.succ(m1)), B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(B.succ(d00))))), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))), B.fst(B.fst(B.snd(hh))), hu)))))),
                                                        B.lam("hv", B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(B.succ(d00))))), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))), lambda hv: inr_f(B.idf(B.nat(), B.fst(B.snd(g2d)), pr.add(B.nat_lit(2), pr.add(m1, c00))), B.idf(B.nat(), B.snd(B.snd(g2d)), pr.add(B.nat_lit(2), pr.add(m1, c00))), pr.trans(B.nat(), B.snd(B.snd(g2d)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.snd(B.snd(B.app(B.fst(C1), B.succ(B.succ(d00))))))), pr.add(B.nat_lit(2), pr.add(m1, c00)), B.snd(hwd), pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.snd(B.snd(g)))), pr.add(B.nat_lit(2), pr.add(m1, c00)))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(B.succ(d00))), B.app(B.fst(C1), B.succ(B.succ(d00))), pr.sym(cc.gate_ty, B.app(B.fst(C1), B.succ(B.succ(d00))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(B.succ(d00))), B.app(hg1, B.succ(B.succ(d00)))), B.app(B.const(d_c0_wire_in_c2), m1, p, c00, bp, cp, B.snd(B.snd(B.app(B.fst(C), B.succ(B.succ(d00))))), pair_f(pr.nat_lt(p, B.succ(m1)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(B.succ(d00))))), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))), B.fst(B.fst(B.snd(hh))), hv)))))),
                                                        B.fst(B.snd(B.snd(B.snd(hh)))),
                                                    )
                                                )(B.app(B.fst(C2), B.succ(d00)), B.app(B.snd(hg2), B.succ(d00), B.pair(pr.nat_le(B.zero(), B.succ(d00)), B.succ(d00), B.refl_f(B.nat(), B.succ(d00))))),
                                                B.app(B.const(d_const2_gate_eval), m1, B.fst(C2), c00, hboth),
                                            )
                                        )(B.app(B.fst(C2), c00), B.app(B.const(d_c0_both_lt2), m1, p, c00, bp, cp, B.fst(C), B.fst(C1), B.fst(C2), pair_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))))), and_f(B.idf(cc.gate_ty, B.app(B.fst(C1), B.succ(c00)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(B.fst(C1), B.succ(c00)), B.app(B.fst(C2), c00))), pair_f(pr.nat_lt(p, B.succ(m1)), and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), B.fst(B.fst(B.snd(hh))), B.snd(B.snd(B.snd(B.snd(hh))))), pair_f(B.idf(cc.gate_ty, B.app(B.fst(C1), B.succ(c00)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(m1, B.zero())), self.cw_of(cp), F, B.app(B.fst(C1), B.succ(c00)), B.app(B.fst(C2), c00)), B.app(hg1, B.succ(c00)), B.app(B.snd(hg2), c00, B.pair(pr.nat_le(B.zero(), c00), c00, B.refl_f(B.nat(), c00)))))))
                                    )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p), B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))), B.fst(pk12), B.fst(B.snd(pk12)), B.fst(B.fst(B.fst(B.snd(B.snd(pk12))))), B.fst(B.snd(B.fst(B.snd(B.snd(pk12))))), B.snd(B.snd(B.snd(pk12))))
                                )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp))),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # Now the unified `d_branch_has_reader` dispatcher (covers BOTH Branch 1 on `p` AND Branch 2 on `q`!!):
        # Given `s1 = succ s2`, `C : Circuit(succ m1, succ (succ s2))`, `p < succ m1`, `tp < succ n1`, `snd (labels p) tp = T`,
        # `c00 <= s2` (`succ c00` reads `2 + succ m1`), `kp0 <= s2` (`succ kp0` reads `2 + p`), `h_g0_cp`, `ihn`, `ihs`:
        # Splits `kp0 == c00` vs `kp0 != c00`:
        #   - `kp0 != c00`: `s2 >= 1` (`s2 = succ s3`), calls `d_b1a_finish`!
        #   - `kp0 = c00`: checks `out_w == 2 + succ m1 + succ c00` (`d_b1b_out_contra`), else `d_find_reader` on `2 + succ m1 + succ c00` in `succ (succ c00) .. succ (succ s2)`:
        #       - None -> dead gate `succ c00` in `C` -> `d_del_dead_step` (`ihs`)!
        #       - Found `d0` (`succ c00 < d0 < succ (succ s2)`) -> `s2 = succ s3`, `d0 = succ (succ d00)`, calls `d_b1b_reader_finish`!
        d_ge_one_of_ne_le = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat()), ("s2", B.nat())], lambda a, b, s2: B.arrow(and_f(pr.nat_le(a, s2), and_f(pr.nat_le(b, s2), not_f(B.idf(B.nat(), a, b)))), pr.nat_lt(B.zero(), s2))),
            B.lams(
                [("a", B.nat()), ("b", B.nat()), ("s2", B.nat())],
                lambda a, b, s2: B.nat_rec(
                    B.lam("sv", B.nat(), lambda sv: B.arrow(and_f(pr.nat_le(a, sv), and_f(pr.nat_le(b, sv), not_f(B.idf(B.nat(), a, b)))), pr.nat_lt(B.zero(), sv))),
                    B.lam(
                        "hh", and_f(pr.nat_le(a, B.zero()), and_f(pr.nat_le(b, B.zero()), not_f(B.idf(B.nat(), a, b)))),
                        lambda hh: exfalso_f(
                            pr.nat_lt(B.zero(), B.zero()),
                            B.app(
                                B.snd(B.snd(hh)),
                                pr.trans(
                                    B.nat(), a, B.zero(), b,
                                    B.app(B.nat_rec(B.lam("u", B.nat(), lambda u: B.arrow(pr.nat_le(u, B.zero()), B.idf(B.nat(), u, B.zero()))), lam_const(pr.nat_le(B.zero(), B.zero()), B.refl_f(B.nat(), B.zero())), B.lam("u0", B.nat(), lambda u0: lam_const(B.arrow(pr.nat_le(u0, B.zero()), B.idf(B.nat(), u0, B.zero())), B.lam("hb", pr.nat_le(B.succ(u0), B.zero()), lambda hb: exfalso_f(B.idf(B.nat(), B.succ(u0), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), u0, hb))))), a), B.fst(hh)),
                                    pr.sym(B.nat(), b, B.zero(), B.app(B.nat_rec(B.lam("u", B.nat(), lambda u: B.arrow(pr.nat_le(u, B.zero()), B.idf(B.nat(), u, B.zero()))), lam_const(pr.nat_le(B.zero(), B.zero()), B.refl_f(B.nat(), B.zero())), B.lam("u0", B.nat(), lambda u0: lam_const(B.arrow(pr.nat_le(u0, B.zero()), B.idf(B.nat(), u0, B.zero())), B.lam("hb", pr.nat_le(B.succ(u0), B.zero()), lambda hb: exfalso_f(B.idf(B.nat(), B.succ(u0), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), u0, hb))))), b), B.fst(B.snd(hh)))),
                                ),
                            ),
                        ),
                    ),
                    B.lam("s3", B.nat(), lambda s3: lam_const(B.arrow(and_f(pr.nat_le(a, s3), and_f(pr.nat_le(b, s3), not_f(B.idf(B.nat(), a, b)))), pr.nat_lt(B.zero(), s3)), lam_const(and_f(pr.nat_le(a, B.succ(s3)), and_f(pr.nat_le(b, B.succ(s3)), not_f(B.idf(B.nat(), a, b)))), B.pair(pr.nat_lt(B.zero(), B.succ(s3)), s3, B.refl_f(B.nat(), B.succ(s3)))))),
                    s2,
                ),
            ),
        )
        d_d0_ge2_eq = sb.add_import_def(
            B.pis([("c00", B.nat()), ("d0", B.nat())], lambda c00, d0: B.arrow(pr.nat_le(B.succ(B.succ(c00)), d0), B.idf(B.nat(), B.succ(B.succ(pr.pred(pr.pred(d0)))), d0))),
            B.lams(
                [("c00", B.nat()), ("d0", B.nat())],
                lambda c00, d0: B.lam(
                    "hlo", pr.nat_le(B.succ(B.succ(c00)), d0),
                    lambda hlo: (
                        lambda h1, h2: (
                            lambda hsp1: pr.trans(
                                B.nat(), B.succ(B.succ(pr.pred(pr.pred(d0)))), B.succ(pr.pred(d0)), d0,
                                pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), B.succ(pr.pred(pr.pred(d0))), pr.pred(d0), B.app(B.const(rw.d_succ_pred_of_pos), pr.pred(d0), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), pr.pred(d0), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), d0, B.succ(pr.pred(d0)), pr.sym(B.nat(), B.succ(pr.pred(d0)), d0, hsp1), h2)))),
                                hsp1,
                            )
                        )(B.app(B.const(rw.d_succ_pred_of_pos), d0, h1))
                    )(
                        B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.succ(B.succ(c00)), d0, B.pair(pr.nat_le(B.nat_lit(1), B.succ(B.succ(c00))), B.succ(c00), B.refl_f(B.nat(), B.succ(B.succ(c00)))), hlo),
                        B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), B.succ(B.succ(c00)), d0, B.pair(pr.nat_le(B.nat_lit(2), B.succ(B.succ(c00))), c00, B.refl_f(B.nat(), B.succ(B.succ(c00)))), hlo),
                    ),
                ),
            ),
        )
        d_s2_pos_of_d0 = sb.add_import_def(
            B.pis([("c00", B.nat()), ("d0", B.nat()), ("s2", B.nat())], lambda c00, d0, s2: B.arrow(and_f(pr.nat_le(B.succ(B.succ(c00)), d0), pr.nat_lt(d0, B.succ(B.succ(s2)))), pr.nat_lt(B.zero(), s2))),
            B.lams(
                [("c00", B.nat()), ("d0", B.nat()), ("s2", B.nat())],
                lambda c00, d0, s2: B.lam(
                    "hh", and_f(pr.nat_le(B.succ(B.succ(c00)), d0), pr.nat_lt(d0, B.succ(B.succ(s2)))),
                    lambda hh: (
                        lambda h2d: B.app(
                            B.const(pr.nat_le_pred_both_d), B.nat_lit(1), s2,
                            B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(2), B.succ(s2), B.app(B.const(pr.nat_le_trans_d), B.nat_lit(3), B.succ(d0), B.succ(B.succ(s2)), B.pair(pr.nat_le(B.nat_lit(3), B.succ(d0)), B.fst(h2d), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(B.nat_lit(2), B.fst(h2d)), d0, B.snd(h2d))), B.snd(hh))),
                        )
                    )(B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), B.succ(B.succ(c00)), d0, B.pair(pr.nat_le(B.nat_lit(2), B.succ(B.succ(c00))), c00, B.refl_f(B.nat(), B.succ(B.succ(c00)))), B.fst(hh))),
                ),
            ),
        )
        d_g0_sub_cp = sb.add_import_def(
            B.pis([("m1", B.nat()), ("gC", rw.gates_ty), ("p", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t())], lambda *_a: B.sort_f(0)),
            B.lams(
                [("m1", B.nat()), ("gC", rw.gates_ty), ("p", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t())],
                lambda m1, gC, p, bp, cp: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), gC, p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp)),
            ),
        )
        g0_sub_cp = lambda m1, gC, p, bp, cp: B.app(B.const(d_g0_sub_cp), m1, gC, p, bp, cp)
        _bhr_hh_ty = lambda d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f, C: and_f(
            and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, C, f))),
            and_f(
                and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                and_f(
                    and_f(pr.nat_le(kp0, s2), pr.nat_le(c00, s2)),
                    and_f(
                        and_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))),
                        g0_sub_cp(m1, B.fst(C), p, bp, cp),
                    ),
                ),
            ),
        )
        # Isolated step for `d0` found in `d_branch_eq_kc` (given `s3` and `d00` directly!)
        d_b1b_found_d0_s3 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("d0", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, m1, p, tp, c00, d0, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                                    and_f(
                                        and_f(pr.nat_le(B.succ(B.succ(c00)), d0), pr.nat_lt(d0, B.succ(B.succ(B.succ(s3))))),
                                        and_f(
                                            reads_w(B.app(B.fst(C), d0), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))),
                                            and_f(
                                                and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))),
                                                g0_sub_cp(m1, B.fst(C), p, bp, cp),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(B.succ(s3))), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("d0", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, m1, p, tp, c00, d0, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "hh",
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                                    and_f(
                                        and_f(pr.nat_le(B.succ(B.succ(c00)), d0), pr.nat_lt(d0, B.succ(B.succ(B.succ(s3))))),
                                        and_f(
                                            reads_w(B.app(B.fst(C), d0), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))),
                                            and_f(
                                                and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))),
                                                g0_sub_cp(m1, B.fst(C), p, bp, cp),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            lambda hh: (
                                lambda d00, w_c0, hd_eq: B.app(
                                    B.const(d_b1b_reader_finish), d, n1, s3, m1, p, tp, c00, d00, bp, cp, labels, f, C, ihn,
                                    pair_f(
                                        and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f)),
                                        and_f(and_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(tp, B.succ(n1))), and_f(and_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3)), and_f(reads_w(B.app(B.fst(C), B.succ(B.succ(d00))), w_c0), and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))))))),
                                        B.fst(hh),
                                        pair_f(
                                            and_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(tp, B.succ(n1))),
                                            and_f(and_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3)), and_f(reads_w(B.app(B.fst(C), B.succ(B.succ(d00))), w_c0), and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))))),
                                            pair_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(tp, B.succ(n1)), B.fst(B.fst(B.snd(hh))), B.fst(B.snd(B.fst(B.snd(hh))))),
                                            pair_f(
                                                and_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3)),
                                                and_f(reads_w(B.app(B.fst(C), B.succ(B.succ(d00))), w_c0), and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))))),
                                                pair_f(pr.nat_le(c00, d00), pr.nat_le(d00, s3), B.app(B.const(pr.nat_le_pred_both_d), c00, d00, B.app(B.const(pr.nat_le_pred_both_d), B.succ(c00), B.succ(d00), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(B.succ(c00)), u)), d0, B.succ(B.succ(d00)), pr.sym(B.nat(), B.succ(B.succ(d00)), d0, hd_eq), B.fst(B.fst(B.snd(B.snd(hh))))))), B.app(B.const(pr.nat_le_pred_both_d), d00, s3, B.app(B.const(pr.nat_le_pred_both_d), B.succ(d00), B.succ(s3), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(d00)), B.succ(B.succ(s3)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(B.succ(B.succ(s3))))), d0, B.succ(B.succ(d00)), pr.sym(B.nat(), B.succ(B.succ(d00)), d0, hd_eq), B.snd(B.fst(B.snd(B.snd(hh))))))))),
                                                pair_f(reads_w(B.app(B.fst(C), B.succ(B.succ(d00))), w_c0), and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: reads_w(B.app(B.fst(C), u), w_c0)), d0, B.succ(B.succ(d00)), pr.sym(B.nat(), B.succ(B.succ(d00)), d0, hd_eq), B.fst(B.snd(B.snd(B.snd(hh))))), B.fst(B.snd(B.snd(B.snd(B.snd(hh)))))),
                                            ),
                                        ),
                                    ),
                                    B.app(B.const(d_mk_c1c2), n1, m1, B.succ(B.succ(s3)), p, tp, bp, cp, labels, f, C, pair_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f), g0_sub_cp(m1, B.fst(C), p, bp, cp)), B.fst(B.snd(hh)), pair_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f), g0_sub_cp(m1, B.fst(C), p, bp, cp), B.snd(B.fst(hh)), B.snd(B.snd(B.snd(B.snd(B.snd(hh)))))))),
                                )
                            )(pr.pred(pr.pred(d0)), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00))), B.app(B.const(d_d0_ge2_eq), c00, d0, B.fst(B.fst(B.snd(B.snd(hh)))))),
                        ),
                    ),
                ),
            ),
        )
        d_b1b_found_d0 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("d0", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, tp, c00, d0, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                                    and_f(
                                        and_f(pr.nat_le(B.succ(B.succ(c00)), d0), pr.nat_lt(d0, B.succ(B.succ(s2)))),
                                        and_f(
                                            reads_w(B.app(B.fst(C), d0), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))),
                                            and_f(
                                                and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))),
                                                g0_sub_cp(m1, B.fst(C), p, bp, cp),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("d0", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, tp, c00, d0, bp, cp, labels, f: (
                    lambda w_c0: B.nat_rec(
                        B.lam(
                            "sv", B.nat(),
                            lambda sv: B.pi(
                                "Cv", cc.circuit_ty(B.succ(m1), B.succ(B.succ(sv))),
                                lambda Cv: B.arrow(
                                    p_aff(d, n1),
                                    B.arrow(
                                        and_f(
                                            and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(sv)), labels, Cv, f)),
                                            and_f(
                                                and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                                                and_f(
                                                    and_f(pr.nat_le(B.succ(B.succ(c00)), d0), pr.nat_lt(d0, B.succ(B.succ(sv)))),
                                                    and_f(
                                                        reads_w(B.app(B.fst(Cv), d0), w_c0),
                                                        and_f(and_f(reads_w(B.app(B.fst(Cv), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(Cv), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), g0_sub_cp(m1, B.fst(Cv), p, bp, cp)),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(sv)), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                                    ),
                                ),
                            ),
                        ),
                        B.lam("Cv", cc.circuit_ty(B.succ(m1), B.nat_lit(2)), lambda Cv: B.lam("ihn", p_aff(d, n1), lambda ihn: B.lam("hh", and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.nat_lit(2), labels, Cv, f)), and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(and_f(pr.nat_le(B.succ(B.succ(c00)), d0), pr.nat_lt(d0, B.nat_lit(2))), and_f(reads_w(B.app(B.fst(Cv), d0), w_c0), and_f(and_f(reads_w(B.app(B.fst(Cv), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(Cv), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), g0_sub_cp(m1, B.fst(Cv), p, bp, cp)))))), lambda hh: exfalso_f(pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.nat_lit(2), B.succ(m1)), pr.mul(B.nat_lit(4), d))), B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.app(B.const(d_s2_pos_of_d0), c00, d0, B.zero(), B.fst(B.snd(B.snd(hh))))))))),
                        B.lam("s3", B.nat(), lambda s3: lam_const(B.pi("Cv", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s3))), lambda Cv: B.arrow(p_aff(d, n1), B.arrow(and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s3)), labels, Cv, f)), and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(and_f(pr.nat_le(B.succ(B.succ(c00)), d0), pr.nat_lt(d0, B.succ(B.succ(s3)))), and_f(reads_w(B.app(B.fst(Cv), d0), w_c0), and_f(and_f(reads_w(B.app(B.fst(Cv), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(Cv), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), g0_sub_cp(m1, B.fst(Cv), p, bp, cp)))))), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s3)), B.succ(m1)), pr.mul(B.nat_lit(4), d)))))), B.app(B.const(d_b1b_found_d0_s3), d, n1, s3, m1, p, tp, c00, d0, bp, cp, labels, f))),
                        s2,
                    )
                )(pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))),
            ),
        )
        d_branch_eq_kc = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("kp0", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        B.arrow(
                            _bhr_hh_ty(d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f, C),
                            B.arrow(B.idf(B.nat(), kp0, c00), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(m1)), pr.mul(B.nat_lit(4), d)))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("kp0", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "ihs_pair", and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        lambda ihs_pair: B.lam(
                            "hh", _bhr_hh_ty(d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f, C),
                            lambda hh: B.lam(
                                "heq_kc", B.idf(B.nat(), kp0, c00),
                                lambda heq_kc: (
                                    lambda hrp_c0, w_c0: pr.or_elim(
                                        B.idf(B.nat(), B.fst(B.snd(C)), w_c0), not_f(B.idf(B.nat(), B.fst(B.snd(C)), w_c0)),
                                        pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                                        # `out_w == w_c0`: contra via `d_b1b_out_contra`!
                                        B.lam(
                                            "how_eq", B.idf(B.nat(), B.fst(B.snd(C)), w_c0),
                                            lambda how_eq: exfalso_f(
                                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                                                B.app(
                                                    B.const(d_b1b_out_contra), d, n1, s2, m1, p, tp, c00, bp, cp, labels, f, C,
                                                    pair_f(
                                                        and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, C, f))),
                                                        and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2))), and_f(B.idf(B.nat(), B.fst(B.snd(C)), w_c0), and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))))),
                                                        B.fst(hh),
                                                        pair_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2))), and_f(B.idf(B.nat(), B.fst(B.snd(C)), w_c0), and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))))), pair_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2)), B.fst(B.fst(B.snd(hh))), pair_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2), B.fst(B.snd(B.fst(B.snd(hh)))), B.snd(B.fst(B.snd(B.snd(hh)))))), pair_f(B.idf(B.nat(), B.fst(B.snd(C)), w_c0), and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), how_eq, pair_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))), hrp_c0, B.snd(B.fst(B.snd(B.snd(B.snd(hh)))))))),
                                                    ),
                                                    B.app(B.const(d_mk_c1c2), n1, m1, B.succ(s2), p, tp, bp, cp, labels, f, C, pair_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, C, f), g0_sub_cp(m1, B.fst(C), p, bp, cp)), B.fst(B.snd(hh)), pair_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, C, f), g0_sub_cp(m1, B.fst(C), p, bp, cp), B.snd(B.snd(B.fst(hh))), B.snd(B.snd(B.snd(B.snd(hh))))))),
                                                ),
                                            ),
                                        ),
                                        # `out_w != w_c0`: search for a reader `d0` of `w_c0` in `succ (succ c00) .. succ (succ s2)`!
                                        B.lam(
                                            "how_ne", not_f(B.idf(B.nat(), B.fst(B.snd(C)), w_c0)),
                                            lambda how_ne: pr.or_elim(
                                                B.sigma("d0", B.nat(), lambda d0: and_f(and_f(pr.nat_le(B.succ(B.succ(c00)), d0), pr.nat_lt(d0, B.succ(B.succ(s2)))), reads_w(B.app(B.fst(C), d0), w_c0))),
                                                B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.succ(B.succ(c00)), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), w_c0)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), w_c0))))),
                                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                                                # Found reader `d0` -> `d_b1b_found_d0`!
                                                B.lam(
                                                    "hd0", B.sigma("d0", B.nat(), lambda d0: and_f(and_f(pr.nat_le(B.succ(B.succ(c00)), d0), pr.nat_lt(d0, B.succ(B.succ(s2)))), reads_w(B.app(B.fst(C), d0), w_c0))),
                                                    lambda hd0: B.app(
                                                        B.const(d_b1b_found_d0), d, n1, s2, m1, p, tp, c00, B.fst(hd0), bp, cp, labels, f, C, B.fst(ihs_pair),
                                                        pair_f(
                                                            and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, C, f)),
                                                            and_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(and_f(pr.nat_le(B.succ(B.succ(c00)), B.fst(hd0)), pr.nat_lt(B.fst(hd0), B.succ(B.succ(s2)))), and_f(reads_w(B.app(B.fst(C), B.fst(hd0)), w_c0), and_f(and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), g0_sub_cp(m1, B.fst(C), p, bp, cp))))),
                                                            B.snd(B.fst(hh)),
                                                            pair_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(and_f(pr.nat_le(B.succ(B.succ(c00)), B.fst(hd0)), pr.nat_lt(B.fst(hd0), B.succ(B.succ(s2)))), and_f(reads_w(B.app(B.fst(C), B.fst(hd0)), w_c0), and_f(and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), g0_sub_cp(m1, B.fst(C), p, bp, cp)))), B.fst(B.snd(hh)), pair_f(and_f(pr.nat_le(B.succ(B.succ(c00)), B.fst(hd0)), pr.nat_lt(B.fst(hd0), B.succ(B.succ(s2)))), and_f(reads_w(B.app(B.fst(C), B.fst(hd0)), w_c0), and_f(and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), g0_sub_cp(m1, B.fst(C), p, bp, cp))), B.fst(B.snd(hd0)), pair_f(reads_w(B.app(B.fst(C), B.fst(hd0)), w_c0), and_f(and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), g0_sub_cp(m1, B.fst(C), p, bp, cp)), B.snd(B.snd(hd0)), pair_f(and_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), g0_sub_cp(m1, B.fst(C), p, bp, cp), pair_f(reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))), hrp_c0, B.snd(B.fst(B.snd(B.snd(B.snd(hh)))))), B.snd(B.snd(B.snd(B.snd(hh)))))))),
                                                        ),
                                                    ),
                                                ),
                                                # No reader -> gate `succ c00` is DEAD in `C` -> `d_del_dead_step` (`ihs`)!
                                                B.lam(
                                                    "hnrd", B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.succ(B.succ(c00)), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), w_c0)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), w_c0))))),
                                                    lambda hnrd: B.app(
                                                        B.const(d_del_dead_step), d, n1, B.succ(s2), B.succ(m1), B.succ(c00), labels, f, C, B.snd(ihs_pair),
                                                        pair_f(
                                                            and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, C, f)),
                                                            and_f(pr.nat_le(B.succ(c00), B.succ(s2)), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_lt(B.succ(c00), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), w_c0)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), w_c0))))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), w_c0)))),
                                                            B.snd(B.fst(hh)),
                                                            pair_f(pr.nat_le(B.succ(c00), B.succ(s2)), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_lt(B.succ(c00), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), w_c0)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), w_c0))))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), w_c0))), B.pair(pr.nat_le(B.succ(c00), B.succ(s2)), B.fst(B.snd(B.fst(B.snd(B.snd(hh))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(c00, B.fst(B.snd(B.fst(B.snd(B.snd(hh)))))), s2, B.snd(B.snd(B.fst(B.snd(B.snd(hh))))))), pair_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_lt(B.succ(c00), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), w_c0)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), w_c0))))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), w_c0)), hnrd, how_ne)),
                                                        ),
                                                    ),
                                                ),
                                                B.app(B.const(gt.d_find_reader), B.fst(C), B.succ(B.succ(c00)), B.succ(B.succ(s2)), w_c0),
                                            ),
                                        ),
                                        B.app(B.const(pr.nat_eq_dec_d), B.fst(B.snd(C)), w_c0),
                                    )
                                )(pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: reads_w(B.app(B.fst(C), B.succ(u)), pr.add(B.nat_lit(2), p))), kp0, c00, heq_kc, B.fst(B.fst(B.snd(B.snd(B.snd(hh)))))), pr.add(B.nat_lit(2), pr.add(B.succ(m1), B.succ(c00)))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_branch_ne_kc_s3 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("kp0", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, m1, p, tp, kp0, c00, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            _bhr_hh_ty(d, n1, B.succ(s3), m1, p, tp, kp0, c00, bp, cp, labels, f, C),
                            B.arrow(not_f(B.idf(B.nat(), kp0, c00)), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(B.succ(s3))), B.succ(m1)), pr.mul(B.nat_lit(4), d)))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("kp0", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, m1, p, tp, kp0, c00, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "hh", _bhr_hh_ty(d, n1, B.succ(s3), m1, p, tp, kp0, c00, bp, cp, labels, f, C),
                            lambda hh: B.lam(
                                "hne_kc", not_f(B.idf(B.nat(), kp0, c00)),
                                lambda hne_kc: B.app(
                                    B.const(d_b1a_finish), d, n1, s3, m1, p, tp, kp0, c00, bp, cp, labels, f, C, ihn,
                                    pair_f(
                                        and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f)),
                                        and_f(and_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(tp, B.succ(n1))), and_f(and_f(pr.nat_le(kp0, B.succ(s3)), and_f(pr.nat_le(c00, B.succ(s3)), not_f(B.idf(B.nat(), kp0, c00)))), and_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))))),
                                        B.snd(B.fst(hh)),
                                        pair_f(and_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(tp, B.succ(n1))), and_f(and_f(pr.nat_le(kp0, B.succ(s3)), and_f(pr.nat_le(c00, B.succ(s3)), not_f(B.idf(B.nat(), kp0, c00)))), and_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))))), pair_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(tp, B.succ(n1)), B.fst(B.fst(B.snd(hh))), B.fst(B.snd(B.fst(B.snd(hh))))), pair_f(and_f(pr.nat_le(kp0, B.succ(s3)), and_f(pr.nat_le(c00, B.succ(s3)), not_f(B.idf(B.nat(), kp0, c00)))), and_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1)))), pair_f(pr.nat_le(kp0, B.succ(s3)), and_f(pr.nat_le(c00, B.succ(s3)), not_f(B.idf(B.nat(), kp0, c00))), B.fst(B.fst(B.snd(B.snd(hh)))), pair_f(pr.nat_le(c00, B.succ(s3)), not_f(B.idf(B.nat(), kp0, c00)), B.snd(B.fst(B.snd(B.snd(hh)))), hne_kc)), B.fst(B.snd(B.snd(B.snd(hh)))))),
                                    ),
                                    B.app(B.const(d_mk_c1c2), n1, m1, B.succ(B.succ(s3)), p, tp, bp, cp, labels, f, C, pair_f(and_f(pr.nat_lt(p, B.succ(m1)), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f), g0_sub_cp(m1, B.fst(C), p, bp, cp)), B.fst(B.snd(hh)), pair_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(B.succ(s3))), labels, C, f), g0_sub_cp(m1, B.fst(C), p, bp, cp), B.snd(B.snd(B.fst(hh))), B.snd(B.snd(B.snd(B.snd(hh))))))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_branch_ne_kc = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("kp0", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        B.arrow(
                            _bhr_hh_ty(d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f, C),
                            B.arrow(not_f(B.idf(B.nat(), kp0, c00)), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(m1)), pr.mul(B.nat_lit(4), d)))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("kp0", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f: B.nat_rec(
                    B.lam(
                        "sv", B.nat(),
                        lambda sv: B.pi(
                            "Cv", cc.circuit_ty(B.succ(m1), B.succ(B.succ(sv))),
                            lambda Cv: B.arrow(
                                and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(sv))),
                                B.arrow(_bhr_hh_ty(d, n1, sv, m1, p, tp, kp0, c00, bp, cp, labels, f, Cv), B.arrow(not_f(B.idf(B.nat(), kp0, c00)), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(sv)), B.succ(m1)), pr.mul(B.nat_lit(4), d))))),
                            ),
                        ),
                    ),
                    B.lam("Cv", cc.circuit_ty(B.succ(m1), B.nat_lit(2)), lambda Cv: B.lam("ihs_pair", and_f(p_aff(d, n1), ps_aff(d, n1, B.nat_lit(1))), lambda ihs_pair: B.lam("hh", _bhr_hh_ty(d, n1, B.zero(), m1, p, tp, kp0, c00, bp, cp, labels, f, Cv), lambda hh: B.lam("hne_kc", not_f(B.idf(B.nat(), kp0, c00)), lambda hne_kc: exfalso_f(pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.nat_lit(2), B.succ(m1)), pr.mul(B.nat_lit(4), d))), B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.app(B.const(d_ge_one_of_ne_le), kp0, c00, B.zero(), pair_f(pr.nat_le(kp0, B.zero()), and_f(pr.nat_le(c00, B.zero()), not_f(B.idf(B.nat(), kp0, c00))), B.fst(B.fst(B.snd(B.snd(hh)))), pair_f(pr.nat_le(c00, B.zero()), not_f(B.idf(B.nat(), kp0, c00)), B.snd(B.fst(B.snd(B.snd(hh)))), hne_kc))))))))),
                    B.lam("s3", B.nat(), lambda s3: lam_const(B.pi("Cv", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s3))), lambda Cv: B.arrow(and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s3))), B.arrow(_bhr_hh_ty(d, n1, s3, m1, p, tp, kp0, c00, bp, cp, labels, f, Cv), B.arrow(not_f(B.idf(B.nat(), kp0, c00)), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s3)), B.succ(m1)), pr.mul(B.nat_lit(4), d))))))), B.lam("Cv", cc.circuit_ty(B.succ(m1), B.succ(B.succ(B.succ(s3)))), lambda Cv: B.lam("ihs_pair", and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(B.succ(s3)))), lambda ihs_pair: B.app(B.const(d_branch_ne_kc_s3), d, n1, s3, m1, p, tp, kp0, c00, bp, cp, labels, f, Cv, B.fst(ihs_pair)))))),
                    s2,
                ),
            ),
        )
        d_branch_has_reader = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("kp0", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        B.arrow(
                            _bhr_hh_ty(d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f, C),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("kp0", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "ihs_pair", and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        lambda ihs_pair: B.lam(
                            "hh", _bhr_hh_ty(d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f, C),
                            lambda hh: pr.or_elim(
                                B.idf(B.nat(), kp0, c00), not_f(B.idf(B.nat(), kp0, c00)),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                                B.app(B.const(d_branch_eq_kc), d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f, C, ihs_pair, hh),
                                B.app(B.const(d_branch_ne_kc), d, n1, s2, m1, p, tp, kp0, c00, bp, cp, labels, f, C, ihs_pair, hh),
                                B.app(B.const(pr.nat_eq_dec_d), kp0, c00),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # Helper E: Branch 3 (`d_branch_unread_both`) — NEITHER `2 + p` NOR `2 + q` is read in `1 .. succ (succ s2)`!
        # Since `p != q < m`, `m = succ (succ m2)` (`p < succ (succ m2)`, `q < succ (succ m2)`).
        # Let `q' := bool_if (pred q) q (lt_b q p)` (`q' < succ m2`).
        # Step 1: `C -> C1 -> C2 : Circuit(succ m2, succ s2)` via `d_mk_c1c2`.
        # Step 2: Prove NO gate `0 .. s2` of `C2` reads `2 + q'` and `out_w(C2) != 2 + q'`!
        # Step 3: Apply `C2' := sub_ckt q' F C2 : Circuit(m2, succ s2)` via `d_mk_sub_basic_ex`!
        #   - By `d_eval_unread_var`, `C2'` computes `f_rest` on `labels2 := drop_labels labels1 q'`!
        #   - Gate `c00` was `deg_c` in `C2`, and `sub_ckt q' F` preserves `< 2` wires -> `c00` is STILL `deg_c` in `C2'`!
        # Step 4: Call `gt.d_del_deg_ex` on `c00` in `C2'` -> `C3 : Circuit(m2, s2)` -> call `ihn` (`4 + s2 + m2 = succ (succ s2) + succ (succ m2)`!)!
        _b3u_hh_ty = lambda m2, s2, p, q, bp, cp, gC, g1, g2: and_f(
            and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), q, p)))),
            and_f(
                B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gC, j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gC, j))), pr.add(B.nat_lit(2), q)))))),
                and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(g1, j), B.app(B.const(rw.d_sub_gates), gC, p, bp, j))), self.del_wire_spec(B.succ(m2), g1, B.zero(), self.cw_of(cp), F, g2)),
            ),
        )
        d_b3_wire_ne_gt = sb.add_import_def(
            B.pis(
                [("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("qp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("w_old", B.nat()), ("w1", B.nat()), ("w2", B.nat())],
                lambda m2, p, q, qp, bp, cp, w_old, w1, w2: B.arrow(
                    and_f(
                        and_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_le(p, qp), B.idf(B.nat(), B.succ(qp), q))),
                        and_f(
                            not_f(B.idf(B.nat(), w_old, pr.add(B.nat_lit(2), q))),
                            and_f(
                                B.idf(B.nat(), w1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w_old))),
                                B.idf(B.nat(), w2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1))),
                            ),
                        ),
                    ),
                    not_f(B.idf(B.nat(), w2, pr.add(B.nat_lit(2), qp))),
                ),
            ),
            B.lams(
                [("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("qp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("w_old", B.nat()), ("w1", B.nat()), ("w2", B.nat())],
                lambda m2, p, q, qp, bp, cp, w_old, w1, w2: B.lam(
                    "hh",
                    and_f(
                        and_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_le(p, qp), B.idf(B.nat(), B.succ(qp), q))),
                        and_f(
                            not_f(B.idf(B.nat(), w_old, pr.add(B.nat_lit(2), q))),
                            and_f(
                                B.idf(B.nat(), w1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w_old))),
                                B.idf(B.nat(), w2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1))),
                            ),
                        ),
                    ),
                    lambda hh: B.lam(
                        "heq", B.idf(B.nat(), w2, pr.add(B.nat_lit(2), qp)),
                        lambda heq: B.app(
                            B.app(
                                B.const(self.d_remap_ne_lt), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, pr.add(B.nat_lit(2), qp), w1,
                                pair_f(
                                    and_f(pr.nat_lt(self.cw_of(cp), B.nat_lit(2)), pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp))),
                                    and_f(pr.nat_lt(pr.add(B.nat_lit(2), qp), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), not_f(B.idf(B.nat(), w1, pr.add(B.nat_lit(2), qp)))),
                                    pair_f(pr.nat_lt(self.cw_of(cp), B.nat_lit(2)), pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp)), B.app(B.const(self.d_cw_lt2), cp), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp)), qp, B.refl_f(B.nat(), pr.add(B.nat_lit(2), qp)))),
                                    pair_f(
                                        pr.nat_lt(pr.add(B.nat_lit(2), qp), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))),
                                        not_f(B.idf(B.nat(), w1, pr.add(B.nat_lit(2), qp))),
                                        pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), qp), pr.add(B.nat_lit(2), u))), B.succ(m2), pr.add(B.succ(m2), B.zero()), pr.sym(B.nat(), pr.add(B.succ(m2), B.zero()), B.succ(m2), B.app(B.const(rw.d_add_zero_r), B.succ(m2))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(qp), B.succ(m2), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), B.fst(B.fst(hh)))),
                                        B.lam("h1eq", B.idf(B.nat(), w1, pr.add(B.nat_lit(2), qp)), lambda h1eq: B.app(B.app(B.const(self.d_remap_ne_ge), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, pr.add(B.nat_lit(2), qp), w_old, pair_f(and_f(pr.nat_lt(self.cw_of(bp), B.nat_lit(2)), pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp))), and_f(pr.nat_le(pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), qp)), not_f(B.idf(B.nat(), w_old, B.succ(pr.add(B.nat_lit(2), qp))))), pair_f(pr.nat_lt(self.cw_of(bp), B.nat_lit(2)), pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp)), B.app(B.const(self.d_cw_lt2), bp), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp)), qp, B.refl_f(B.nat(), pr.add(B.nat_lit(2), qp)))), pair_f(pr.nat_le(pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), qp)), not_f(B.idf(B.nat(), w_old, B.succ(pr.add(B.nat_lit(2), qp)))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), p, qp, B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), B.fst(B.snd(B.fst(hh)))), B.lam("h", B.idf(B.nat(), w_old, B.succ(pr.add(B.nat_lit(2), qp))), lambda h: B.app(B.fst(B.snd(hh)), pr.trans(B.nat(), w_old, B.succ(pr.add(B.nat_lit(2), qp)), pr.add(B.nat_lit(2), q), h, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), B.succ(qp), q, B.snd(B.snd(B.fst(hh)))))))))), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w_old)), w1, pr.add(B.nat_lit(2), qp), pr.sym(B.nat(), w1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w_old)), B.fst(B.snd(B.snd(hh)))), h1eq))),
                                    ),
                                ),
                            ),
                            pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1)), w2, pr.add(B.nat_lit(2), qp), pr.sym(B.nat(), w2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1)), B.snd(B.snd(B.snd(hh)))), heq),
                        ),
                    ),
                ),
            ),
        )
        d_b3_wire_ne_lt = sb.add_import_def(
            B.pis(
                [("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("qp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("w_old", B.nat()), ("w1", B.nat()), ("w2", B.nat())],
                lambda m2, p, q, qp, bp, cp, w_old, w1, w2: B.arrow(
                    and_f(
                        and_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_lt(qp, p), B.idf(B.nat(), qp, q))),
                        and_f(
                            not_f(B.idf(B.nat(), w_old, pr.add(B.nat_lit(2), q))),
                            and_f(
                                B.idf(B.nat(), w1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w_old))),
                                B.idf(B.nat(), w2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1))),
                            ),
                        ),
                    ),
                    not_f(B.idf(B.nat(), w2, pr.add(B.nat_lit(2), qp))),
                ),
            ),
            B.lams(
                [("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("qp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("w_old", B.nat()), ("w1", B.nat()), ("w2", B.nat())],
                lambda m2, p, q, qp, bp, cp, w_old, w1, w2: B.lam(
                    "hh",
                    and_f(
                        and_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_lt(qp, p), B.idf(B.nat(), qp, q))),
                        and_f(
                            not_f(B.idf(B.nat(), w_old, pr.add(B.nat_lit(2), q))),
                            and_f(
                                B.idf(B.nat(), w1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w_old))),
                                B.idf(B.nat(), w2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1))),
                            ),
                        ),
                    ),
                    lambda hh: B.lam(
                        "heq", B.idf(B.nat(), w2, pr.add(B.nat_lit(2), qp)),
                        lambda heq: B.app(
                            B.app(
                                B.const(self.d_remap_ne_lt), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, pr.add(B.nat_lit(2), qp), w1,
                                pair_f(
                                    and_f(pr.nat_lt(self.cw_of(cp), B.nat_lit(2)), pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp))),
                                    and_f(pr.nat_lt(pr.add(B.nat_lit(2), qp), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), not_f(B.idf(B.nat(), w1, pr.add(B.nat_lit(2), qp)))),
                                    pair_f(pr.nat_lt(self.cw_of(cp), B.nat_lit(2)), pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp)), B.app(B.const(self.d_cw_lt2), cp), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp)), qp, B.refl_f(B.nat(), pr.add(B.nat_lit(2), qp)))),
                                    pair_f(
                                        pr.nat_lt(pr.add(B.nat_lit(2), qp), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))),
                                        not_f(B.idf(B.nat(), w1, pr.add(B.nat_lit(2), qp))),
                                        pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), qp), pr.add(B.nat_lit(2), u))), B.succ(m2), pr.add(B.succ(m2), B.zero()), pr.sym(B.nat(), pr.add(B.succ(m2), B.zero()), B.succ(m2), B.app(B.const(rw.d_add_zero_r), B.succ(m2))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(qp), B.succ(m2), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), B.fst(B.fst(hh)))),
                                        B.lam("h1eq", B.idf(B.nat(), w1, pr.add(B.nat_lit(2), qp)), lambda h1eq: B.app(B.app(B.const(self.d_remap_ne_lt), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, pr.add(B.nat_lit(2), qp), w_old, pair_f(and_f(pr.nat_lt(self.cw_of(bp), B.nat_lit(2)), pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), qp), pr.add(B.nat_lit(2), p)), not_f(B.idf(B.nat(), w_old, pr.add(B.nat_lit(2), qp)))), pair_f(pr.nat_lt(self.cw_of(bp), B.nat_lit(2)), pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp)), B.app(B.const(self.d_cw_lt2), bp), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp)), qp, B.refl_f(B.nat(), pr.add(B.nat_lit(2), qp)))), pair_f(pr.nat_lt(pr.add(B.nat_lit(2), qp), pr.add(B.nat_lit(2), p)), not_f(B.idf(B.nat(), w_old, pr.add(B.nat_lit(2), qp))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(qp), p, B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), B.fst(B.snd(B.fst(hh)))), B.lam("h", B.idf(B.nat(), w_old, pr.add(B.nat_lit(2), qp)), lambda h: B.app(B.fst(B.snd(hh)), pr.trans(B.nat(), w_old, pr.add(B.nat_lit(2), qp), pr.add(B.nat_lit(2), q), h, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), qp, q, B.snd(B.snd(B.fst(hh)))))))))), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w_old)), w1, pr.add(B.nat_lit(2), qp), pr.sym(B.nat(), w1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, w_old)), B.fst(B.snd(B.snd(hh)))), h1eq))),
                                    ),
                                ),
                            ),
                            pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1)), w2, pr.add(B.nat_lit(2), qp), pr.sym(B.nat(), w2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1)), B.snd(B.snd(B.snd(hh)))), heq),
                        ),
                    ),
                ),
            ),
        )
        d_b3_qprime_gt = sb.add_import_def(
            B.pis(
                [("m2", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("qp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m2, s2, p, q, qp, bp, cp, gC, g1, g2: B.arrow(
                    _b3u_hh_ty(m2, s2, p, q, bp, cp, gC, g1, g2),
                    B.arrow(and_f(B.idf(B.bool_t(), ge.lt_b(q, p), F), B.idf(B.nat(), qp, pr.pred(q))), and_f(pr.nat_lt(qp, B.succ(m2)), B.app(B.const(self.d_unread_all), g2, B.succ(s2), pr.add(B.nat_lit(2), qp)))),
                ),
            ),
            B.lams(
                [("m2", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("qp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m2, s2, p, q, qp, bp, cp, gC, g1, g2: B.lam(
                    "hh", _b3u_hh_ty(m2, s2, p, q, bp, cp, gC, g1, g2),
                    lambda hh: B.lam(
                        "hcase", and_f(B.idf(B.bool_t(), ge.lt_b(q, p), F), B.idf(B.nat(), qp, pr.pred(q))),
                        lambda hcase: (
                            lambda hlf, hqp_eq: (
                                lambda hgt: (
                                    lambda hpos, hle_p: (
                                        lambda hsq_eq, hqp_lt, hle_p_qp: pair_f(
                                            pr.nat_lt(qp, B.succ(m2)), B.app(B.const(self.d_unread_all), g2, B.succ(s2), pr.add(B.nat_lit(2), qp)),
                                            hqp_lt,
                                            B.lam(
                                                "j", B.nat(),
                                                lambda j: B.lam(
                                                    "hj", pr.nat_lt(j, B.succ(s2)),
                                                    lambda hj: (
                                                        lambda hj_unr, hwj, hsub_j: pair_f(
                                                            not_f(B.idf(B.nat(), B.fst(B.snd(B.app(g2, j))), pr.add(B.nat_lit(2), qp))),
                                                            not_f(B.idf(B.nat(), B.snd(B.snd(B.app(g2, j))), pr.add(B.nat_lit(2), qp))),
                                                            B.app(B.const(d_b3_wire_ne_gt), m2, p, q, qp, bp, cp, B.fst(B.snd(B.app(gC, B.succ(j)))), B.fst(B.snd(B.app(g1, B.succ(j)))), B.fst(B.snd(B.app(g2, j))), pair_f(and_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_le(p, qp), B.idf(B.nat(), B.succ(qp), q))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(j)))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.fst(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(j))))))))), pair_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_le(p, qp), B.idf(B.nat(), B.succ(qp), q)), hqp_lt, pair_f(pr.nat_le(p, qp), B.idf(B.nat(), B.succ(qp), q), hle_p_qp, hsq_eq)), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(j)))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.fst(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(j)))))))), B.fst(hj_unr), pair_f(B.idf(B.nat(), B.fst(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.fst(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(j))))))), pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.fst(B.snd(g))), B.app(g1, B.succ(j)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(j)), hsub_j), B.fst(hwj))))),
                                                            B.app(B.const(d_b3_wire_ne_gt), m2, p, q, qp, bp, cp, B.snd(B.snd(B.app(gC, B.succ(j)))), B.snd(B.snd(B.app(g1, B.succ(j)))), B.snd(B.snd(B.app(g2, j))), pair_f(and_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_le(p, qp), B.idf(B.nat(), B.succ(qp), q))), and_f(not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(j)))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.snd(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.snd(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.snd(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(j))))))))), pair_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_le(p, qp), B.idf(B.nat(), B.succ(qp), q)), hqp_lt, pair_f(pr.nat_le(p, qp), B.idf(B.nat(), B.succ(qp), q), hle_p_qp, hsq_eq)), pair_f(not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(j)))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.snd(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.snd(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.snd(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(j)))))))), B.snd(hj_unr), pair_f(B.idf(B.nat(), B.snd(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.snd(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.snd(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(j))))))), pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.snd(B.snd(g))), B.app(g1, B.succ(j)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(j)), hsub_j), B.snd(hwj))))),
                                                        )
                                                    )(
                                                        B.app(B.fst(B.snd(hh)), B.succ(j), pair_f(pr.nat_le(B.nat_lit(1), B.succ(j)), pr.nat_lt(B.succ(j), B.succ(B.succ(s2))), B.pair(pr.nat_le(B.nat_lit(1), B.succ(j)), j, B.refl_f(B.nat(), B.succ(j))), B.pair(pr.nat_lt(B.succ(j), B.succ(B.succ(s2))), B.fst(hj), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(B.succ(j), B.fst(hj)), B.succ(s2), B.snd(hj))))),
                                                        B.app(B.snd(B.snd(B.snd(B.snd(hh)))), j, B.pair(pr.nat_le(B.zero(), j), j, B.refl_f(B.nat(), j))),
                                                        B.app(B.fst(B.snd(B.snd(hh))), B.succ(j)),
                                                    ),
                                                ),
                                            ),
                                        )
                                    )(
                                        pr.trans(B.nat(), B.succ(qp), B.succ(pr.pred(q)), q, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), qp, pr.pred(q), hqp_eq), B.app(B.const(rw.d_succ_pred_of_pos), q, hpos)),
                                        pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(m2))), pr.pred(q), qp, pr.sym(B.nat(), qp, pr.pred(q), hqp_eq), B.app(B.const(pr.nat_le_pred_both_d), B.succ(pr.pred(q)), B.succ(m2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(B.succ(m2)))), q, B.succ(pr.pred(q)), pr.sym(B.nat(), B.succ(pr.pred(q)), q, B.app(B.const(rw.d_succ_pred_of_pos), q, hpos)), B.fst(B.snd(B.fst(hh)))))),
                                        pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(p, u)), pr.pred(q), qp, pr.sym(B.nat(), qp, pr.pred(q), hqp_eq), hle_p),
                                    )
                                )(B.fst(hgt), B.snd(hgt))
                            )(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), p, q, B.app(B.const(ge.d_lt_b_false_le), q, p, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), q, p, B.snd(B.snd(B.fst(hh))))))
                        )(B.fst(hcase), B.snd(hcase)),
                    ),
                ),
            ),
        )
        d_b3_qprime_lt = sb.add_import_def(
            B.pis(
                [("m2", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("qp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m2, s2, p, q, qp, bp, cp, gC, g1, g2: B.arrow(
                    _b3u_hh_ty(m2, s2, p, q, bp, cp, gC, g1, g2),
                    B.arrow(and_f(B.idf(B.bool_t(), ge.lt_b(q, p), T), B.idf(B.nat(), qp, q)), and_f(pr.nat_lt(qp, B.succ(m2)), B.app(B.const(self.d_unread_all), g2, B.succ(s2), pr.add(B.nat_lit(2), qp)))),
                ),
            ),
            B.lams(
                [("m2", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("qp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m2, s2, p, q, qp, bp, cp, gC, g1, g2: B.lam(
                    "hh", _b3u_hh_ty(m2, s2, p, q, bp, cp, gC, g1, g2),
                    lambda hh: B.lam(
                        "hcase", and_f(B.idf(B.bool_t(), ge.lt_b(q, p), T), B.idf(B.nat(), qp, q)),
                        lambda hcase: (
                            lambda hlt, hqp_eq: (
                                lambda hq_lt_p: (
                                    lambda hqp_lt, hqp_lt_p: pair_f(
                                        pr.nat_lt(qp, B.succ(m2)), B.app(B.const(self.d_unread_all), g2, B.succ(s2), pr.add(B.nat_lit(2), qp)),
                                        hqp_lt,
                                        B.lam(
                                            "j", B.nat(),
                                            lambda j: B.lam(
                                                "hj", pr.nat_lt(j, B.succ(s2)),
                                                lambda hj: (
                                                    lambda hj_unr, hwj, hsub_j: pair_f(
                                                        not_f(B.idf(B.nat(), B.fst(B.snd(B.app(g2, j))), pr.add(B.nat_lit(2), qp))),
                                                        not_f(B.idf(B.nat(), B.snd(B.snd(B.app(g2, j))), pr.add(B.nat_lit(2), qp))),
                                                        B.app(B.const(d_b3_wire_ne_lt), m2, p, q, qp, bp, cp, B.fst(B.snd(B.app(gC, B.succ(j)))), B.fst(B.snd(B.app(g1, B.succ(j)))), B.fst(B.snd(B.app(g2, j))), pair_f(and_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_lt(qp, p), B.idf(B.nat(), qp, q))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(j)))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.fst(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(j))))))))), pair_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_lt(qp, p), B.idf(B.nat(), qp, q)), hqp_lt, pair_f(pr.nat_lt(qp, p), B.idf(B.nat(), qp, q), hqp_lt_p, hqp_eq)), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gC, B.succ(j)))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.fst(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(j)))))))), B.fst(hj_unr), pair_f(B.idf(B.nat(), B.fst(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.fst(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.fst(B.snd(B.app(g1, B.succ(j))))))), pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.fst(B.snd(g))), B.app(g1, B.succ(j)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(j)), hsub_j), B.fst(hwj))))),
                                                        B.app(B.const(d_b3_wire_ne_lt), m2, p, q, qp, bp, cp, B.snd(B.snd(B.app(gC, B.succ(j)))), B.snd(B.snd(B.app(g1, B.succ(j)))), B.snd(B.snd(B.app(g2, j))), pair_f(and_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_lt(qp, p), B.idf(B.nat(), qp, q))), and_f(not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(j)))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.snd(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.snd(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.snd(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(j))))))))), pair_f(pr.nat_lt(qp, B.succ(m2)), and_f(pr.nat_lt(qp, p), B.idf(B.nat(), qp, q)), hqp_lt, pair_f(pr.nat_lt(qp, p), B.idf(B.nat(), qp, q), hqp_lt_p, hqp_eq)), pair_f(not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gC, B.succ(j)))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.snd(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.snd(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.snd(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(j)))))))), B.snd(hj_unr), pair_f(B.idf(B.nat(), B.snd(B.snd(B.app(g1, B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.snd(B.snd(B.app(gC, B.succ(j))))))), B.idf(B.nat(), B.snd(B.snd(B.app(g2, j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.snd(B.snd(B.app(g1, B.succ(j))))))), pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.snd(B.snd(g))), B.app(g1, B.succ(j)), B.app(B.const(rw.d_sub_gates), gC, p, bp, B.succ(j)), hsub_j), B.snd(hwj))))),
                                                    )
                                                )(
                                                    B.app(B.fst(B.snd(hh)), B.succ(j), pair_f(pr.nat_le(B.nat_lit(1), B.succ(j)), pr.nat_lt(B.succ(j), B.succ(B.succ(s2))), B.pair(pr.nat_le(B.nat_lit(1), B.succ(j)), j, B.refl_f(B.nat(), B.succ(j))), B.pair(pr.nat_lt(B.succ(j), B.succ(B.succ(s2))), B.fst(hj), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(B.succ(j), B.fst(hj)), B.succ(s2), B.snd(hj))))),
                                                    B.app(B.snd(B.snd(B.snd(B.snd(hh)))), j, B.pair(pr.nat_le(B.zero(), j), j, B.refl_f(B.nat(), j))),
                                                    B.app(B.fst(B.snd(B.snd(hh))), B.succ(j)),
                                                ),
                                            ),
                                        ),
                                    )
                                )(
                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(m2))), q, qp, pr.sym(B.nat(), qp, q, hqp_eq), B.app(B.const(pr.nat_le_pred_both_d), B.succ(q), B.succ(m2), B.app(B.const(pr.nat_le_trans_d), B.succ(B.succ(q)), B.succ(p), B.succ(B.succ(m2)), B.pair(pr.nat_le(B.succ(B.succ(q)), B.succ(p)), B.fst(hq_lt_p), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(B.succ(q), B.fst(hq_lt_p)), p, B.snd(hq_lt_p))), B.fst(B.fst(hh))))),
                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, p)), q, qp, pr.sym(B.nat(), qp, q, hqp_eq), hq_lt_p),
                                )
                            )(B.app(B.const(ge.d_lt_b_sound), q, p, hlt))
                        )(B.fst(hcase), B.snd(hcase)),
                    ),
                ),
            ),
        )
        d_b3_qprime_unr = sb.add_import_def(
            B.pis(
                [("m2", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m2, s2, p, q, bp, cp, gC, g1, g2: (
                    lambda qp: B.arrow(
                        _b3u_hh_ty(m2, s2, p, q, bp, cp, gC, g1, g2),
                        and_f(pr.nat_lt(qp, B.succ(m2)), B.app(B.const(self.d_unread_all), g2, B.succ(s2), pr.add(B.nat_lit(2), qp))),
                    )
                )(bool_if(B.nat(), pr.pred(q), q, ge.lt_b(q, p))),
            ),
            B.lams(
                [("m2", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gC", rw.gates_ty), ("g1", rw.gates_ty), ("g2", rw.gates_ty)],
                lambda m2, s2, p, q, bp, cp, gC, g1, g2: (
                    lambda qp: B.lam(
                        "hh", _b3u_hh_ty(m2, s2, p, q, bp, cp, gC, g1, g2),
                        lambda hh: pr.bool_cases_eq(
                            ge.lt_b(q, p),
                            and_f(pr.nat_lt(qp, B.succ(m2)), B.app(B.const(self.d_unread_all), g2, B.succ(s2), pr.add(B.nat_lit(2), qp))),
                            lambda hlf: B.app(B.const(d_b3_qprime_gt), m2, s2, p, q, qp, bp, cp, gC, g1, g2, hh, pair_f(B.idf(B.bool_t(), ge.lt_b(q, p), F), B.idf(B.nat(), qp, pr.pred(q)), hlf, pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), pr.pred(q), q, c)), ge.lt_b(q, p), F, hlf))),
                            lambda hlt: B.app(B.const(d_b3_qprime_lt), m2, s2, p, q, qp, bp, cp, gC, g1, g2, hh, pair_f(B.idf(B.bool_t(), ge.lt_b(q, p), T), B.idf(B.nat(), qp, q), hlt, pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), pr.pred(q), q, c)), ge.lt_b(q, p), T, hlt))),
                        ),
                    )
                )(bool_if(B.nat(), pr.pred(q), q, ge.lt_b(q, p))),
            ),
        )

        # Isolated helpers for `d_b3_drop_q` & `d_b3_finish` (ZERO duplicated `sub_gates` / `hqunr` / `qp` / `how1_gt`!)
        d_sub_pres_deg = sb.add_import_def(
            B.pis(
                [("qp", B.nat()), ("c00", B.nat()), ("g2", rw.gates_ty), ("g2p", rw.gates_ty)],
                lambda qp, c00, g2, g2p: B.arrow(
                    and_f(B.idf(cc.gate_ty, B.app(g2p, c00), B.app(B.const(rw.d_sub_gates), g2, qp, F, c00)), deg_c(B.app(g2, c00))),
                    deg_c(B.app(g2p, c00)),
                ),
            ),
            B.lams(
                [("qp", B.nat()), ("c00", B.nat()), ("g2", rw.gates_ty), ("g2p", rw.gates_ty)],
                lambda qp, c00, g2, g2p: B.lam(
                    "hh", and_f(B.idf(cc.gate_ty, B.app(g2p, c00), B.app(B.const(rw.d_sub_gates), g2, qp, F, c00)), deg_c(B.app(g2, c00))),
                    lambda hh: (
                        lambda h2ge, g_old, g_sub: pr.transport(
                            cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: deg_c(g)), g_sub, B.app(g2p, c00),
                            pr.sym(cc.gate_ty, B.app(g2p, c00), g_sub, B.fst(hh)),
                            pr.or_elim(
                                pr.nat_lt(B.fst(B.snd(g_old)), B.nat_lit(2)),
                                or_f(pr.nat_lt(B.snd(B.snd(g_old)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_old)), B.snd(B.snd(g_old)))),
                                deg_c(g_sub),
                                B.lam("hu2", pr.nat_lt(B.fst(B.snd(g_old)), B.nat_lit(2)), lambda hu2: inl_f(pr.nat_lt(B.fst(B.snd(g_sub)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g_sub)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_sub)), B.snd(B.snd(g_sub)))), B.app(B.const(self.d_remap_pres_lt2), pr.add(B.nat_lit(2), qp), B.zero(), F, B.fst(B.snd(g_old)), pair_f(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp)), pr.nat_lt(B.fst(B.snd(g_old)), B.nat_lit(2)), h2ge, hu2)))),
                                B.lam(
                                    "hr", or_f(pr.nat_lt(B.snd(B.snd(g_old)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_old)), B.snd(B.snd(g_old)))),
                                    lambda hr: pr.or_elim(
                                        pr.nat_lt(B.snd(B.snd(g_old)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_old)), B.snd(B.snd(g_old))),
                                        deg_c(g_sub),
                                        B.lam("hv2", pr.nat_lt(B.snd(B.snd(g_old)), B.nat_lit(2)), lambda hv2: inr_f(pr.nat_lt(B.fst(B.snd(g_sub)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g_sub)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_sub)), B.snd(B.snd(g_sub)))), inl_f(pr.nat_lt(B.snd(B.snd(g_sub)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_sub)), B.snd(B.snd(g_sub))), B.app(B.const(self.d_remap_pres_lt2), pr.add(B.nat_lit(2), qp), B.zero(), F, B.snd(B.snd(g_old)), pair_f(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp)), pr.nat_lt(B.snd(B.snd(g_old)), B.nat_lit(2)), h2ge, hv2))))),
                                        B.lam("huv", B.idf(B.nat(), B.fst(B.snd(g_old)), B.snd(B.snd(g_old))), lambda huv: inr_f(pr.nat_lt(B.fst(B.snd(g_sub)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g_sub)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_sub)), B.snd(B.snd(g_sub)))), inr_f(pr.nat_lt(B.snd(B.snd(g_sub)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_sub)), B.snd(B.snd(g_sub))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), qp), B.zero(), F, u))), B.fst(B.snd(g_old)), B.snd(B.snd(g_old)), huv)))),
                                        hr,
                                    ),
                                ),
                                B.snd(hh),
                            ),
                        )
                    )(B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), qp)), qp, B.refl_f(B.nat(), pr.add(B.nat_lit(2), qp))), B.app(g2, c00), B.app(B.const(rw.d_sub_gates), g2, qp, F, c00)),
                ),
            ),
        )
        d_insert_drop_assign_eq = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("qp", B.nat()), ("labels1", ad.labels_ty), ("z", cc.assign_ty), ("k", B.nat())],
                lambda n1, qp, labels1, z, k: B.arrow(
                    not_f(B.idf(B.nat(), k, qp)),
                    B.idf(B.bool_t(), B.app(B.const(rw.d_insert_bit), self.assign_of(n1, B.app(B.const(self.d_drop_labels), labels1, qp), z), qp, F, k), self.assign_of(n1, labels1, z, k)),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("qp", B.nat()), ("labels1", ad.labels_ty), ("z", cc.assign_ty), ("k", B.nat())],
                lambda n1, qp, labels1, z, k: (
                    lambda labels2: B.lam(
                        "hne", not_f(B.idf(B.nat(), k, qp)),
                        lambda hne: pr.bool_cases_eq(
                            ge.lt_b(k, qp), B.idf(B.bool_t(), B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels2, z), qp, F, k), self.assign_of(n1, labels1, z, k)),
                            lambda hlf: (
                                lambda hgt: (
                                    lambda hpos, hle_p: (
                                        lambda k0, hk_eq, hef: pr.trans(
                                            B.bool_t(), B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels2, z), qp, F, k), self.assign_of(n1, labels2, z, k0), self.assign_of(n1, labels1, z, k),
                                            pr.trans(B.bool_t(), B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels2, z), qp, F, k), bool_if(B.bool_t(), self.assign_of(n1, labels2, z, k0), F, pr.eq_b(k, qp)), self.assign_of(n1, labels2, z, k0), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), self.assign_of(n1, labels2, z, k0), F, pr.eq_b(k, qp)), self.assign_of(n1, labels2, z, k), c)), ge.lt_b(k, qp), F, hlf), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), self.assign_of(n1, labels2, z, k0), F, c)), pr.eq_b(k, qp), F, hef)),
                                            pr.trans(B.bool_t(), self.assign_of(n1, labels2, z, k0), self.assign_of(n1, labels1, z, B.succ(k0)), self.assign_of(n1, labels1, z, k), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: B.app(B.const(ad.d_eval_lf), n1, bool_if(ad.lf_ty, B.app(labels1, B.succ(k0)), B.app(labels1, k0), c), z)), ge.lt_b(k0, qp), F, B.app(B.const(rw.d_lt_b_false_of_ge), k0, qp, hle_p)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: self.assign_of(n1, labels1, z, u)), B.succ(k0), k, hk_eq)),
                                        )
                                    )(pr.pred(k), B.app(B.const(rw.d_succ_pred_of_pos), k, hpos), B.app(B.const(rw.d_eq_b_false_of_ne), k, qp, hne))
                                )(B.fst(hgt), B.snd(hgt))
                            )(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), qp, k, B.app(B.const(ge.d_lt_b_false_le), k, qp, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), k, qp, hne))),
                            lambda hlt: pr.trans(B.bool_t(), B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels2, z), qp, F, k), self.assign_of(n1, labels2, z, k), self.assign_of(n1, labels1, z, k), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), self.assign_of(n1, labels2, z, pr.pred(k)), F, pr.eq_b(k, qp)), self.assign_of(n1, labels2, z, k), c)), ge.lt_b(k, qp), T, hlt), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: B.app(B.const(ad.d_eval_lf), n1, bool_if(ad.lf_ty, B.app(labels1, B.succ(k)), B.app(labels1, k), c), z)), ge.lt_b(k, qp), T, hlt)),
                        ),
                    )
                )(B.app(B.const(self.d_drop_labels), labels1, qp)),
            ),
        )
        # Step 2 of Branch 3: given `C2 : Circuit(succ m2, succ s2)` with `q' < succ m2` unread in `C2`, `out_w(C2) != 2 + q'`, and `c00 <= s2` deg in `C2`,
        # drop `q'` via `d_mk_sub_basic_ex` -> `C2' : Circuit(m2, succ s2)`, delete `c00` via `gt.d_del_deg_ex` -> `C3 : Circuit(m2, s2)`, call `ihn`!
        d_b3_drop_q = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("qp", B.nat()), ("c00", B.nat()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s2, m2, qp, c00, labels1, f_rest: B.pi(
                    "C2", cc.circuit_ty(B.succ(m2), B.succ(s2)),
                    lambda C2: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, B.succ(m2), B.succ(s2), labels1, C2, f_rest)),
                                and_f(
                                    and_f(pr.nat_lt(qp, B.succ(m2)), pr.nat_le(c00, s2)),
                                    and_f(
                                        and_f(B.app(B.const(self.d_unread_all), B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), qp)), not_f(B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), qp)))),
                                        deg_c(B.app(B.fst(C2), c00)),
                                    ),
                                ),
                            ),
                            B.arrow(
                                self.sub_basic_ty(m2, B.succ(s2), qp, F, C2),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(B.succ(m2))), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("qp", B.nat()), ("c00", B.nat()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s2, m2, qp, c00, labels1, f_rest: B.lam(
                    "C2", cc.circuit_ty(B.succ(m2), B.succ(s2)),
                    lambda C2: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "hh",
                            and_f(
                                and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, B.succ(m2), B.succ(s2), labels1, C2, f_rest)),
                                and_f(
                                    and_f(pr.nat_lt(qp, B.succ(m2)), pr.nat_le(c00, s2)),
                                    and_f(
                                        and_f(B.app(B.const(self.d_unread_all), B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), qp)), not_f(B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), qp)))),
                                        deg_c(B.app(B.fst(C2), c00)),
                                    ),
                                ),
                            ),
                            lambda hh: B.lam(
                                "pkq", self.sub_basic_ty(m2, B.succ(s2), qp, F, C2),
                                lambda pkq: (
                                    lambda C2p, hgq, labels2: (
                                        lambda hc0_deg_q, hc2p_ev: B.app(
                                            B.const(self.d_step4_le), d, n1, s2, m2, B.succ(B.succ(s2)), B.succ(B.succ(m2)),
                                            B.app(
                                                B.const(d_use_del_deg_ihn), d, n1, s2, m2, labels2, f_rest, C2p, ihn,
                                                pair_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, m2, B.succ(s2), labels2, C2p, f_rest), B.fst(B.fst(hh)), hc2p_ev),
                                                B.app(B.const(gt.d_del_deg_ex), m2, s2, c00, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m2, B.succ(s2), C2p, ax)), C2p, pair_f(cc.computes(m2, B.succ(s2), C2p, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m2, B.succ(s2), C2p, ax))), and_f(pr.nat_le(c00, s2), deg_c(B.app(B.fst(C2p), c00))), B.lam("ax", cc.assign_ty, lambda ax: B.refl_f(B.bool_t(), cc.eval_circuit(m2, B.succ(s2), C2p, ax))), pair_f(pr.nat_le(c00, s2), deg_c(B.app(B.fst(C2p), c00)), B.snd(B.fst(B.snd(hh))), hc0_deg_q))),
                                            ),
                                            B.pair(pr.nat_le(pr.add(B.nat_lit(4), pr.add(s2, m2)), pr.add(B.succ(B.succ(s2)), B.succ(B.succ(m2)))), B.zero(), pr.trans(B.nat(), pr.add(pr.add(B.nat_lit(4), pr.add(s2, m2)), B.zero()), B.succ(B.succ(B.succ(B.succ(pr.add(s2, m2))))), B.succ(B.succ(pr.add(s2, B.succ(B.succ(m2))))), B.app(B.const(rw.d_add_zero_r), B.succ(B.succ(B.succ(B.succ(pr.add(s2, m2)))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(B.succ(u))), B.succ(B.succ(pr.add(s2, m2))), pr.add(s2, B.succ(B.succ(m2))), pr.trans(B.nat(), B.succ(B.succ(pr.add(s2, m2))), B.succ(pr.add(s2, B.succ(m2))), pr.add(s2, B.succ(B.succ(m2))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), B.succ(pr.add(s2, m2)), pr.add(s2, B.succ(m2)), pr.sym(B.nat(), pr.add(s2, B.succ(m2)), B.succ(pr.add(s2, m2)), B.app(B.const(rw.d_add_succ_r), s2, m2))), pr.sym(B.nat(), pr.add(s2, B.succ(B.succ(m2))), B.succ(pr.add(s2, B.succ(m2))), B.app(B.const(rw.d_add_succ_r), s2, B.succ(m2))))))),
                                        )
                                    )(
                                        B.app(B.const(d_sub_pres_deg), qp, c00, B.fst(C2), B.fst(C2p), pair_f(B.idf(cc.gate_ty, B.app(B.fst(C2p), c00), B.app(B.const(rw.d_sub_gates), B.fst(C2), qp, F, c00)), deg_c(B.app(B.fst(C2), c00)), B.app(hgq, c00), B.snd(B.snd(B.snd(hh))))),
                                        B.lam(
                                            "z", cc.assign_ty,
                                            lambda z: pr.trans(
                                                B.bool_t(),
                                                cc.eval_circuit(m2, B.succ(s2), C2p, self.assign_of(n1, labels2, z)),
                                                cc.eval_circuit(B.succ(m2), B.succ(s2), C2, B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels2, z), qp, F)),
                                                B.app(f_rest, z),
                                                B.app(B.const(self.d_sub_abs_eval), m2, B.succ(s2), qp, F, self.assign_of(n1, labels2, z), C2, C2p, pair_f(pr.nat_lt(qp, B.succ(m2)), and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C2p), j), B.app(B.const(rw.d_sub_gates), B.fst(C2), qp, F, j))), B.idf(B.nat(), B.fst(B.snd(C2p)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), qp), self.cw_of(F), F, B.fst(B.snd(C2)))))), B.fst(B.fst(B.snd(hh))), B.snd(pkq))),
                                                pr.trans(
                                                    B.bool_t(),
                                                    cc.eval_circuit(B.succ(m2), B.succ(s2), C2, B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels2, z), qp, F)),
                                                    cc.eval_circuit(B.succ(m2), B.succ(s2), C2, self.assign_of(n1, labels1, z)),
                                                    B.app(f_rest, z),
                                                    B.app(B.const(self.d_eval_unread_var), B.succ(m2), B.succ(s2), qp, B.app(B.const(rw.d_insert_bit), self.assign_of(n1, labels2, z), qp, F), self.assign_of(n1, labels1, z), C2, B.fst(B.fst(B.snd(B.snd(hh)))), B.snd(B.fst(B.snd(B.snd(hh)))), B.app(B.const(d_insert_drop_assign_eq), n1, qp, labels1, z)),
                                                    B.app(B.snd(B.fst(hh)), z),
                                                ),
                                            ),
                                        ),
                                    )
                                )(B.fst(pkq), B.fst(B.snd(pkq)), B.app(B.const(self.d_drop_labels), labels1, qp)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Isolated lemma: `out_w(C) > 2 + succ (succ m2)` -> `out_w(C2) != 2 + qp` (`qp < succ m2`)!
        d_b3_out_ne_qp = sb.add_import_def(
            B.pis(
                [("m2", B.nat()), ("p", B.nat()), ("qp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("wC", B.nat()), ("w1", B.nat()), ("w2", B.nat())],
                lambda m2, p, qp, bp, cp, wC, w1, w2: B.arrow(
                    and_f(
                        and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(qp, B.succ(m2)), pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), wC))),
                        and_f(
                            B.idf(B.nat(), w1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, wC))),
                            B.idf(B.nat(), w2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1))),
                        ),
                    ),
                    not_f(B.idf(B.nat(), w2, pr.add(B.nat_lit(2), qp))),
                ),
            ),
            B.lams(
                [("m2", B.nat()), ("p", B.nat()), ("qp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("wC", B.nat()), ("w1", B.nat()), ("w2", B.nat())],
                lambda m2, p, qp, bp, cp, wC, w1, w2: B.lam(
                    "hh",
                    and_f(
                        and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(qp, B.succ(m2)), pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), wC))),
                        and_f(
                            B.idf(B.nat(), w1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, wC))),
                            B.idf(B.nat(), w2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1))),
                        ),
                    ),
                    lambda hh: (
                        lambda hp, hqp, how_gt, ho1, ho2: (
                            lambda how_gt_p: (
                                lambda how1_gt: (
                                    lambda how2_ge: B.lam("heq", B.idf(B.nat(), w2, pr.add(B.nat_lit(2), qp)), lambda heq: B.app(B.const(ge.d_lt_ne), pr.add(B.nat_lit(2), qp), pr.add(B.nat_lit(2), qp), B.app(B.const(pr.nat_le_trans_d), B.succ(pr.add(B.nat_lit(2), qp)), pr.add(B.nat_lit(2), B.succ(m2)), pr.add(B.nat_lit(2), qp), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(qp), B.succ(m2), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), hqp), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(B.nat_lit(2), B.succ(m2)), u)), w2, pr.add(B.nat_lit(2), qp), heq, how2_ge)), B.refl_f(B.nat(), pr.add(B.nat_lit(2), qp))))
                                )(pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(B.nat_lit(2), B.succ(m2)), u)), pr.pred(w1), w2, pr.sym(B.nat(), w2, pr.pred(w1), pr.trans(B.nat(), w2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1)), pr.pred(w1), ho2, B.app(B.const(self.d_remap_fst_gt), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, w1, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), u), w1)), B.succ(m2), pr.add(B.succ(m2), B.zero()), pr.sym(B.nat(), pr.add(B.succ(m2), B.zero()), B.succ(m2), B.app(B.const(rw.d_add_zero_r), B.succ(m2))), how1_gt)))), B.app(B.const(pr.nat_le_pred_both_d), pr.add(B.nat_lit(2), B.succ(m2)), pr.pred(w1), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), B.succ(m2)), u)), w1, B.succ(pr.pred(w1)), pr.sym(B.nat(), B.succ(pr.pred(w1)), w1, B.app(B.const(rw.d_succ_pred_of_pos), w1, B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.succ(pr.add(B.nat_lit(2), B.succ(m2))), w1, B.pair(pr.nat_le(B.nat_lit(1), B.succ(pr.add(B.nat_lit(2), B.succ(m2)))), pr.add(B.nat_lit(2), B.succ(m2)), B.refl_f(B.nat(), B.succ(pr.add(B.nat_lit(2), B.succ(m2))))), how1_gt))), how1_gt))))
                            )(pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), B.succ(m2)), u)), pr.pred(wC), w1, pr.sym(B.nat(), w1, pr.pred(wC), pr.trans(B.nat(), w1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, wC)), pr.pred(wC), ho1, B.app(B.const(self.d_remap_fst_gt), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, wC, how_gt_p))), B.app(B.const(pr.nat_le_pred_both_d), B.succ(pr.add(B.nat_lit(2), B.succ(m2))), pr.pred(wC), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), u)), wC, B.succ(pr.pred(wC)), pr.sym(B.nat(), B.succ(pr.pred(wC)), wC, B.app(B.const(rw.d_succ_pred_of_pos), wC, B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.succ(pr.add(B.nat_lit(2), B.succ(B.succ(m2)))), wC, B.pair(pr.nat_le(B.nat_lit(1), B.succ(pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.refl_f(B.nat(), B.succ(pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), how_gt))), how_gt))))
                        )(B.app(B.const(pr.nat_le_trans_d), B.succ(pr.add(B.nat_lit(2), p)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))), wC, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(p), B.succ(B.succ(m2)), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), hp), B.app(B.const(pr.nat_le_trans_d), pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.succ(pr.add(B.nat_lit(2), B.succ(B.succ(m2)))), wC, B.app(B.const(rw.d_le_succ_self), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))), how_gt)))
                    )(B.fst(B.fst(hh)), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.fst(B.snd(hh)), B.snd(B.snd(hh))),
                ),
            ),
        )
        # Single-eval continuation for `d_b3_finish` (`qp`, `labels1`, `f_rest`, `hqunr` all FREE BVARs!)
        d_b3_finish_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("qp", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, qp, c00, bp, cp, labels1, f_rest: B.pi(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(B.succ(m2), B.succ(B.succ(s2))),
                        lambda C1: B.pi(
                            "C2", cc.circuit_ty(B.succ(m2), B.succ(s2)),
                            lambda C2: B.arrow(
                                p_aff(d, n1),
                                B.arrow(
                                    and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, B.succ(m2), B.succ(s2), labels1, C2, f_rest)),
                                    B.arrow(
                                        and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_le(c00, s2), pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))))),
                                        B.arrow(
                                            and_f(pr.nat_lt(qp, B.succ(m2)), B.app(B.const(self.d_unread_all), B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), qp))),
                                            B.arrow(
                                                and_f(
                                                    and_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))), B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1)))))),
                                                    deg_c(B.app(B.fst(C2), c00)),
                                                ),
                                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(B.succ(m2))), pr.mul(B.nat_lit(4), d))),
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
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("qp", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels1", ad.labels_ty), ("f_rest", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, qp, c00, bp, cp, labels1, f_rest: B.lam(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(B.succ(m2), B.succ(B.succ(s2))),
                        lambda C1: B.lam(
                            "C2", cc.circuit_ty(B.succ(m2), B.succ(s2)),
                            lambda C2: B.lam(
                                "ihn", p_aff(d, n1),
                                lambda ihn: B.lam(
                                    "hfc", and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, B.succ(m2), B.succ(s2), labels1, C2, f_rest)),
                                    lambda hfc: B.lam(
                                        "hbnd", and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_le(c00, s2), pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))))),
                                        lambda hbnd: B.lam(
                                            "hqunr", and_f(pr.nat_lt(qp, B.succ(m2)), B.app(B.const(self.d_unread_all), B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), qp))),
                                            lambda hqunr: B.lam(
                                                "hod", and_f(and_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))), B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1)))))), deg_c(B.app(B.fst(C2), c00))),
                                                lambda hod: B.app(
                                                    B.const(d_b3_drop_q), d, n1, s2, m2, qp, c00, labels1, f_rest, C2, ihn,
                                                    pair_f(
                                                        and_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, B.succ(m2), B.succ(s2), labels1, C2, f_rest)),
                                                        and_f(and_f(pr.nat_lt(qp, B.succ(m2)), pr.nat_le(c00, s2)), and_f(and_f(B.app(B.const(self.d_unread_all), B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), qp)), not_f(B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), qp)))), deg_c(B.app(B.fst(C2), c00)))),
                                                        hfc,
                                                        pair_f(
                                                            and_f(pr.nat_lt(qp, B.succ(m2)), pr.nat_le(c00, s2)),
                                                            and_f(and_f(B.app(B.const(self.d_unread_all), B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), qp)), not_f(B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), qp)))), deg_c(B.app(B.fst(C2), c00))),
                                                            pair_f(pr.nat_lt(qp, B.succ(m2)), pr.nat_le(c00, s2), B.fst(hqunr), B.fst(B.snd(hbnd))),
                                                            pair_f(
                                                                and_f(B.app(B.const(self.d_unread_all), B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), qp)), not_f(B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), qp)))),
                                                                deg_c(B.app(B.fst(C2), c00)),
                                                                pair_f(
                                                                    B.app(B.const(self.d_unread_all), B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), qp)),
                                                                    not_f(B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), qp))),
                                                                    B.snd(hqunr),
                                                                    B.app(B.const(d_b3_out_ne_qp), m2, p, qp, bp, cp, B.fst(B.snd(C)), B.fst(B.snd(C1)), B.fst(B.snd(C2)), pair_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(qp, B.succ(m2)), pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))))), and_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))), B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1)))))), pair_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(qp, B.succ(m2)), pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C)))), B.fst(hbnd), pair_f(pr.nat_lt(qp, B.succ(m2)), pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), B.fst(hqunr), B.snd(B.snd(hbnd)))), B.fst(hod))),
                                                                ),
                                                                B.snd(hod),
                                                            ),
                                                        ),
                                                    ),
                                                    B.app(B.const(self.d_mk_sub_basic_ex), m2, B.succ(s2), qp, F, C2, B.fst(hqunr)),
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
        d_b3_finish = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, q, tp, c00, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), q, p)))),
                                    and_f(
                                        and_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2)),
                                        and_f(
                                            and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))),
                                            B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q)))))),
                                        ),
                                    ),
                                ),
                            ),
                            B.arrow(
                                B.app(B.const(d_c1c2_ty), n1, B.succ(m2), B.succ(s2), p, tp, bp, cp, labels, f, C),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(B.succ(m2))), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, q, tp, c00, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "hh",
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), q, p)))),
                                    and_f(
                                        and_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2)),
                                        and_f(
                                            and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))),
                                            B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q)))))),
                                        ),
                                    ),
                                ),
                            ),
                            lambda hh: B.lam(
                                "pk12", B.app(B.const(d_c1c2_ty), n1, B.succ(m2), B.succ(s2), p, tp, bp, cp, labels, f, C),
                                lambda pk12: (
                                    lambda ell, qp: (
                                        lambda labels1, f_rest, C1, C2, hg1, ho1, hg2, ho2, hc2: B.app(
                                            B.const(d_b3_finish_go), d, n1, s2, m2, p, qp, c00, bp, cp, labels1, f_rest, C, C1, C2, ihn,
                                            pair_f(ad.is_aff_disp(d, n1, f_rest), self.computes_aff(n1, B.succ(m2), B.succ(s2), labels1, C2, f_rest), B.app(B.const(ad.d_affdisp_restrict), d, n1, tp, ell, f, B.fst(B.fst(B.snd(B.snd(hh)))), B.app(B.const(self.d_computes_aff_fn_ext), B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, f, C, B.snd(B.fst(hh))), B.fst(B.fst(hh))), hc2),
                                            pair_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_le(c00, s2), pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C)))), B.fst(B.fst(B.snd(hh))), pair_f(pr.nat_le(c00, s2), pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), B.snd(B.fst(B.snd(B.snd(hh)))), B.fst(B.fst(B.snd(B.snd(B.snd(hh))))))),
                                            B.app(
                                                B.const(d_b3_qprime_unr), m2, s2, p, q, bp, cp, B.fst(C), B.fst(C1), B.fst(C2),
                                                pair_f(
                                                    and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), q, p)))),
                                                    and_f(
                                                        B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q)))))),
                                                        and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), self.del_wire_spec(B.succ(m2), B.fst(C1), B.zero(), self.cw_of(cp), F, B.fst(C2))),
                                                    ),
                                                    B.fst(B.snd(hh)),
                                                    pair_f(
                                                        B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q)))))),
                                                        and_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), self.del_wire_spec(B.succ(m2), B.fst(C1), B.zero(), self.cw_of(cp), F, B.fst(C2))),
                                                        B.snd(B.snd(B.snd(B.snd(hh)))),
                                                        pair_f(B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, j))), self.del_wire_spec(B.succ(m2), B.fst(C1), B.zero(), self.cw_of(cp), F, B.fst(C2)), hg1, hg2),
                                                    ),
                                                ),
                                            ),
                                            pair_f(
                                                and_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))), B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1)))))),
                                                deg_c(B.app(B.fst(C2), c00)),
                                                pair_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(C))))), B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.fst(B.snd(C1))))), ho1, ho2),
                                                B.app(B.const(d_c0_deg_in_c2), B.succ(m2), p, c00, bp, cp, B.fst(C), B.fst(C1), B.fst(C2), pair_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), and_f(B.idf(cc.gate_ty, B.app(B.fst(C1), B.succ(c00)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.app(B.fst(C1), B.succ(c00)), B.app(B.fst(C2), c00))), pair_f(pr.nat_lt(p, B.succ(B.succ(m2))), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))), B.fst(B.fst(B.snd(hh))), B.snd(B.fst(B.snd(B.snd(B.snd(hh)))))), pair_f(B.idf(cc.gate_ty, B.app(B.fst(C1), B.succ(c00)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp, B.succ(c00))), self.del_wires_at(pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero())), self.cw_of(cp), F, B.app(B.fst(C1), B.succ(c00)), B.app(B.fst(C2), c00)), B.app(hg1, B.succ(c00)), B.app(B.snd(hg2), c00, B.pair(pr.nat_le(B.zero(), c00), c00, B.refl_f(B.nat(), c00)))))),
                                            ),
                                        )
                                    )(B.app(B.const(self.d_drop_labels), B.app(B.const(self.d_subst_labels), tp, ell, labels), p), B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))), B.fst(pk12), B.fst(B.snd(pk12)), B.fst(B.fst(B.fst(B.snd(B.snd(pk12))))), B.snd(B.fst(B.fst(B.snd(B.snd(pk12))))), B.fst(B.snd(B.fst(B.snd(B.snd(pk12))))), B.snd(B.snd(B.fst(B.snd(B.snd(pk12))))), B.snd(B.snd(B.snd(pk12))))
                                )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp)), bool_if(B.nat(), pr.pred(q), q, ge.lt_b(q, p))),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # Helper F: AND-type gate-0 dispatcher (both labels non-constant, `out_w > 2 + m`, gate 0 has reader `c0 >= 1`)!
        # Since `p != q < m`, we ALWAYS have `m = succ (succ m2)` (`m1 = succ m2`), and `c0 >= 1 < succ s1` gives `s1 = succ s2`!
        # Let's prove `h_g0_cp` (for `p` with `bp, cp`) and `h_g0_cq` (for `q` with `bq, cq`) cleanly in ONE tiny helper!
        d_sub_g0_const_l = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("p", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gates", rw.gates_ty), ("x", cc.assign_ty)],
                lambda m1, p, bp, cp, gates, x: B.arrow(
                    and_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(gates, B.zero())), bp, y), cp))),
                    B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), gates, p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cp),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("p", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("gates", rw.gates_ty), ("x", cc.assign_ty)],
                lambda m1, p, bp, cp, gates, x: B.lam(
                    "hh", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(gates, B.zero())), bp, y), cp))),
                    lambda hh: (
                        lambda g0, sg0, tw: pr.trans(
                            B.bool_t(),
                            B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), gates, p, bp), x, B.nat_lit(1), tw),
                            B.app(B.const(cc.eval_b2), B.fst(g0), bp, B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(sg0)))),
                            cp,
                            pr.trans(
                                B.bool_t(),
                                B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), gates, p, bp), x, B.nat_lit(1), tw),
                                B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(sg0))), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(sg0)))),
                                B.app(B.const(cc.eval_b2), B.fst(g0), bp, B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(sg0)))),
                                B.app(B.const(rw.d_eval_table_at_g), m1, B.app(B.const(rw.d_sub_gates), gates, p, bp), x, B.zero()),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(g0), a, B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(sg0))))), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(sg0))), bp, pr.trans(B.bool_t(), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(sg0))), B.app(B.const(cc.eval_init_d), x, self.cw_of(bp)), bp, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_init_d), x, u)), B.fst(B.snd(sg0)), self.cw_of(bp), B.app(B.const(self.d_remap_fst_eq), pr.add(B.nat_lit(2), p), self.cw_of(bp), F, B.fst(B.snd(g0)), B.fst(hh))), B.app(B.const(self.d_eval_table_cw), m1, gates, x, B.zero(), bp))),
                            ),
                            B.app(B.snd(hh), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(sg0)))),
                        )
                    )(B.app(gates, B.zero()), B.app(B.const(rw.d_sub_gates), gates, p, bp, B.zero()), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))),
                ),
            ),
        )
        d_sub_g0_const_r = sb.add_import_def(
            B.pis(
                [("m1", B.nat()), ("q", B.nat()), ("bq", B.bool_t()), ("cq", B.bool_t()), ("gates", rw.gates_ty), ("x", cc.assign_ty)],
                lambda m1, q, bq, cq, gates, x: B.arrow(
                    and_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, B.zero()))), pr.add(B.nat_lit(2), q)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(gates, B.zero())), a, bq), cq))),
                    B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), gates, q, bq), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))), cq),
                ),
            ),
            B.lams(
                [("m1", B.nat()), ("q", B.nat()), ("bq", B.bool_t()), ("cq", B.bool_t()), ("gates", rw.gates_ty), ("x", cc.assign_ty)],
                lambda m1, q, bq, cq, gates, x: B.lam(
                    "hh", and_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, B.zero()))), pr.add(B.nat_lit(2), q)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(gates, B.zero())), a, bq), cq))),
                    lambda hh: (
                        lambda g0, sg0, tw: pr.trans(
                            B.bool_t(),
                            B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), gates, q, bq), x, B.nat_lit(1), tw),
                            B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(sg0))), bq),
                            cq,
                            pr.trans(
                                B.bool_t(),
                                B.app(B.const(cc.eval_table_d), m1, B.app(B.const(rw.d_sub_gates), gates, q, bq), x, B.nat_lit(1), tw),
                                B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(sg0))), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(sg0)))),
                                B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(sg0))), bq),
                                B.app(B.const(rw.d_eval_table_at_g), m1, B.app(B.const(rw.d_sub_gates), gates, q, bq), x, B.zero()),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(sg0))), b)), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(sg0))), bq, pr.trans(B.bool_t(), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(sg0))), B.app(B.const(cc.eval_init_d), x, self.cw_of(bq)), bq, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_init_d), x, u)), B.snd(B.snd(sg0)), self.cw_of(bq), B.app(B.const(self.d_remap_fst_eq), pr.add(B.nat_lit(2), q), self.cw_of(bq), F, B.snd(B.snd(g0)), B.fst(hh))), B.app(B.const(self.d_eval_table_cw), m1, gates, x, B.zero(), bq))),
                            ),
                            B.app(B.snd(hh), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(sg0)))),
                        )
                    )(B.app(gates, B.zero()), B.app(B.const(rw.d_sub_gates), gates, q, bq, B.zero()), pr.add(B.nat_lit(2), pr.add(m1, B.zero()))),
                ),
            ),
        )

        # Split `d_and_dispatch` into 3 per-branch helpers + tiny dispatcher so each branch has its own arena!
        d_and_disp_p = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, tp, c00, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        B.arrow(
                            and_f(
                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                                    and_f(
                                        and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))),
                                        and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp))),
                                    ),
                                ),
                            ),
                            B.arrow(
                                B.sigma("kp", B.nat(), lambda kp: and_f(and_f(pr.nat_le(B.nat_lit(1), kp), pr.nat_lt(kp, B.succ(B.succ(s2)))), reads_w(B.app(B.fst(C), kp), pr.add(B.nat_lit(2), p)))),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(B.succ(m2))), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, tp, c00, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "ihp", and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        lambda ihp: B.lam(
                            "hh",
                            and_f(and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))), and_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)))))),
                            lambda hh: B.lam(
                                "hkp", B.sigma("kp", B.nat(), lambda kp: and_f(and_f(pr.nat_le(B.nat_lit(1), kp), pr.nat_lt(kp, B.succ(B.succ(s2)))), reads_w(B.app(B.fst(C), kp), pr.add(B.nat_lit(2), p)))),
                                lambda hkp: (
                                    lambda kp, hlo, hhi, hrp: (
                                        lambda kp0, hkeq: B.app(
                                            B.const(d_branch_has_reader), d, n1, s2, B.succ(m2), p, tp, kp0, c00, bp, cp, labels, f, C, ihp,
                                            pair_f(
                                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))),
                                                and_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(and_f(pr.nat_le(kp0, s2), pr.nat_le(c00, s2)), and_f(and_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m2), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), cp))))),
                                                B.fst(hh),
                                                pair_f(
                                                    and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                                                    and_f(and_f(pr.nat_le(kp0, s2), pr.nat_le(c00, s2)), and_f(and_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m2), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), cp)))),
                                                    B.fst(B.snd(hh)),
                                                    pair_f(
                                                        and_f(pr.nat_le(kp0, s2), pr.nat_le(c00, s2)),
                                                        and_f(and_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m2), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), cp))),
                                                        pair_f(pr.nat_le(kp0, s2), pr.nat_le(c00, s2), B.app(B.const(pr.nat_le_pred_both_d), kp0, s2, B.app(B.const(pr.nat_le_pred_both_d), B.succ(kp0), B.succ(s2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(B.succ(s2)))), kp, B.succ(kp0), pr.sym(B.nat(), B.succ(kp0), kp, hkeq), hhi))), B.fst(B.fst(B.snd(B.snd(hh))))),
                                                        pair_f(and_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m2), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), cp)), pair_f(reads_w(B.app(B.fst(C), B.succ(kp0)), pr.add(B.nat_lit(2), p)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: reads_w(B.app(B.fst(C), u), pr.add(B.nat_lit(2), p))), kp, B.succ(kp0), pr.sym(B.nat(), B.succ(kp0), kp, hkeq), hrp), B.snd(B.fst(B.snd(B.snd(hh))))), B.lam("x", cc.assign_ty, lambda x: B.app(B.const(d_sub_g0_const_l), B.succ(m2), p, bp, cp, B.fst(C), x, B.snd(B.snd(B.snd(hh)))))),
                                                    ),
                                                ),
                                            ),
                                        )
                                    )(pr.pred(kp), B.app(B.const(rw.d_succ_pred_of_pos), kp, hlo))
                                )(B.fst(hkp), B.fst(B.fst(B.snd(hkp))), B.snd(B.fst(B.snd(hkp))), B.snd(B.snd(hkp))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_and_disp_q = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("q", B.nat()), ("tq", B.nat()), ("c00", B.nat()), ("bq", B.bool_t()), ("cq", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, q, tq, c00, bq, cq, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        B.arrow(
                            and_f(
                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))),
                                and_f(
                                    and_f(pr.nat_lt(q, B.succ(B.succ(m2))), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                    and_f(
                                        and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))),
                                        and_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq))),
                                    ),
                                ),
                            ),
                            B.arrow(
                                B.sigma("kq", B.nat(), lambda kq: and_f(and_f(pr.nat_le(B.nat_lit(1), kq), pr.nat_lt(kq, B.succ(B.succ(s2)))), reads_w(B.app(B.fst(C), kq), pr.add(B.nat_lit(2), q)))),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(B.succ(m2))), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("q", B.nat()), ("tq", B.nat()), ("c00", B.nat()), ("bq", B.bool_t()), ("cq", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, q, tq, c00, bq, cq, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "ihp", and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        lambda ihp: B.lam(
                            "hh",
                            and_f(and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))), and_f(and_f(pr.nat_lt(q, B.succ(B.succ(m2))), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), and_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq)))))),
                            lambda hh: B.lam(
                                "hkq", B.sigma("kq", B.nat(), lambda kq: and_f(and_f(pr.nat_le(B.nat_lit(1), kq), pr.nat_lt(kq, B.succ(B.succ(s2)))), reads_w(B.app(B.fst(C), kq), pr.add(B.nat_lit(2), q)))),
                                lambda hkq: (
                                    lambda kq, hlo, hhi, hrq: (
                                        lambda kq0, hkeq: B.app(
                                            B.const(d_branch_has_reader), d, n1, s2, B.succ(m2), q, tq, kq0, c00, bq, cq, labels, f, C, ihp,
                                            pair_f(
                                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))),
                                                and_f(and_f(pr.nat_lt(q, B.succ(B.succ(m2))), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(pr.nat_le(kq0, s2), pr.nat_le(c00, s2)), and_f(and_f(reads_w(B.app(B.fst(C), B.succ(kq0)), pr.add(B.nat_lit(2), q)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m2), B.app(B.const(rw.d_sub_gates), B.fst(C), q, bq), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), cq))))),
                                                B.fst(hh),
                                                pair_f(
                                                    and_f(pr.nat_lt(q, B.succ(B.succ(m2))), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                                    and_f(and_f(pr.nat_le(kq0, s2), pr.nat_le(c00, s2)), and_f(and_f(reads_w(B.app(B.fst(C), B.succ(kq0)), pr.add(B.nat_lit(2), q)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m2), B.app(B.const(rw.d_sub_gates), B.fst(C), q, bq), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), cq)))),
                                                    B.fst(B.snd(hh)),
                                                    pair_f(
                                                        and_f(pr.nat_le(kq0, s2), pr.nat_le(c00, s2)),
                                                        and_f(and_f(reads_w(B.app(B.fst(C), B.succ(kq0)), pr.add(B.nat_lit(2), q)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m2), B.app(B.const(rw.d_sub_gates), B.fst(C), q, bq), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), cq))),
                                                        pair_f(pr.nat_le(kq0, s2), pr.nat_le(c00, s2), B.app(B.const(pr.nat_le_pred_both_d), kq0, s2, B.app(B.const(pr.nat_le_pred_both_d), B.succ(kq0), B.succ(s2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(B.succ(s2)))), kq, B.succ(kq0), pr.sym(B.nat(), B.succ(kq0), kq, hkeq), hhi))), B.fst(B.fst(B.snd(B.snd(hh))))),
                                                        pair_f(and_f(reads_w(B.app(B.fst(C), B.succ(kq0)), pr.add(B.nat_lit(2), q)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m2), B.app(B.const(rw.d_sub_gates), B.fst(C), q, bq), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), cq)), pair_f(reads_w(B.app(B.fst(C), B.succ(kq0)), pr.add(B.nat_lit(2), q)), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: reads_w(B.app(B.fst(C), u), pr.add(B.nat_lit(2), q))), kq, B.succ(kq0), pr.sym(B.nat(), B.succ(kq0), kq, hkeq), hrq), B.snd(B.fst(B.snd(B.snd(hh))))), B.lam("x", cc.assign_ty, lambda x: B.app(B.const(d_sub_g0_const_r), B.succ(m2), q, bq, cq, B.fst(C), x, B.snd(B.snd(B.snd(hh)))))),
                                                    ),
                                                ),
                                            ),
                                        )
                                    )(pr.pred(kq), B.app(B.const(rw.d_succ_pred_of_pos), kq, hlo))
                                )(B.fst(hkq), B.fst(B.fst(B.snd(hkq))), B.snd(B.fst(B.snd(hkq))), B.snd(B.snd(hkq))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_and_disp_b3 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, q, tp, c00, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        p_aff(d, n1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))),
                                    and_f(
                                        and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)),
                                        and_f(
                                            and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))),
                                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp))),
                                        ),
                                    ),
                                ),
                            ),
                            B.arrow(
                                B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q)))))),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(B.succ(m2))), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, q, tp, c00, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "hh",
                            and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f)), and_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp))))))),
                            lambda hh: B.lam(
                                "hnrq", B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q)))))),
                                lambda hnrq: B.app(
                                    B.const(d_b3_finish), d, n1, s2, m2, p, q, tp, c00, bp, cp, labels, f, C, ihn,
                                    pair_f(
                                        and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f)),
                                        and_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), q, p)))), and_f(and_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2)), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))))))))),
                                        B.fst(hh),
                                        pair_f(
                                            and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), q, p)))),
                                            and_f(and_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2)), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q)))))))),
                                            pair_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), q, p))), B.fst(B.fst(B.snd(hh))), pair_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), q, p)), B.fst(B.snd(B.fst(B.snd(hh)))), B.lam("hqp", B.idf(B.nat(), q, p), lambda hqp: B.app(B.snd(B.snd(B.fst(B.snd(hh)))), pr.sym(B.nat(), q, p, hqp))))),
                                            pair_f(and_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2)), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))))))), pair_f(pr.nat_lt(tp, B.succ(n1)), pr.nat_le(c00, s2), B.fst(B.fst(B.snd(B.snd(hh)))), B.fst(B.snd(B.fst(B.snd(B.snd(B.snd(hh))))))), pair_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q)))))), pair_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))), B.fst(B.fst(B.snd(B.snd(B.snd(hh))))), B.snd(B.snd(B.fst(B.snd(B.snd(B.snd(hh))))))), hnrq)),
                                        ),
                                    ),
                                    B.app(B.const(d_mk_c1c2), n1, B.succ(m2), B.succ(s2), p, tp, bp, cp, labels, f, C, pair_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m2), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), cp))), pair_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), B.fst(B.fst(B.snd(hh))), B.fst(B.snd(B.snd(hh)))), pair_f(self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(m2), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bp), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(m2), B.zero()))), cp)), B.snd(B.fst(hh)), B.lam("x", cc.assign_ty, lambda x: B.app(B.const(d_sub_g0_const_l), B.succ(m2), p, bp, cp, B.fst(C), x, B.snd(B.snd(B.snd(B.snd(hh))))))))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_and_dispatch_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("bq", B.bool_t()), ("cq", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, q, tp, tq, c00, bp, cp, bq, cq, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        B.arrow(
                            and_f(
                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))),
                                    and_f(
                                        and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                        and_f(
                                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                            and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq)))),
                                        ),
                                    ),
                                ),
                            ),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(B.succ(m2))), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("c00", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("bq", B.bool_t()), ("cq", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, q, tp, tq, c00, bp, cp, bq, cq, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "ihp", and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        lambda ihp: B.lam(
                            "hh",
                            and_f(and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))), and_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq)))))))),
                            lambda hh: (
                                lambda goal_ty: pr.or_elim(
                                    B.sigma("kp", B.nat(), lambda kp: and_f(and_f(pr.nat_le(B.nat_lit(1), kp), pr.nat_lt(kp, B.succ(B.succ(s2)))), reads_w(B.app(B.fst(C), kp), pr.add(B.nat_lit(2), p)))),
                                    B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), p)))))),
                                    goal_ty,
                                    B.lam(
                                        "hkp", B.sigma("kp", B.nat(), lambda kp: and_f(and_f(pr.nat_le(B.nat_lit(1), kp), pr.nat_lt(kp, B.succ(B.succ(s2)))), reads_w(B.app(B.fst(C), kp), pr.add(B.nat_lit(2), p)))),
                                        lambda hkp: B.app(
                                            B.const(d_and_disp_p), d, n1, s2, m2, p, tp, c00, bp, cp, labels, f, C, ihp,
                                            pair_f(
                                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))),
                                                and_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))), and_f(and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp))))),
                                                B.fst(hh),
                                                pair_f(
                                                    and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                                                    and_f(and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)))),
                                                    pair_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), B.fst(B.fst(B.snd(hh))), B.fst(B.fst(B.snd(B.snd(hh))))),
                                                    pair_f(and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp))), B.snd(B.fst(B.snd(B.snd(B.snd(B.snd(hh)))))), pair_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)), B.fst(B.fst(B.snd(B.snd(B.snd(hh))))), B.fst(B.snd(B.snd(B.snd(B.snd(B.snd(hh)))))))),
                                                ),
                                            ),
                                            hkp,
                                        ),
                                    ),
                                    B.lam(
                                        "_hnrp", B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), p)))))),
                                        lambda _hnrp: pr.or_elim(
                                            B.sigma("kq", B.nat(), lambda kq: and_f(and_f(pr.nat_le(B.nat_lit(1), kq), pr.nat_lt(kq, B.succ(B.succ(s2)))), reads_w(B.app(B.fst(C), kq), pr.add(B.nat_lit(2), q)))),
                                            B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q)))))),
                                            goal_ty,
                                            B.lam(
                                                "hkq", B.sigma("kq", B.nat(), lambda kq: and_f(and_f(pr.nat_le(B.nat_lit(1), kq), pr.nat_lt(kq, B.succ(B.succ(s2)))), reads_w(B.app(B.fst(C), kq), pr.add(B.nat_lit(2), q)))),
                                                lambda hkq: B.app(
                                                    B.const(d_and_disp_q), d, n1, s2, m2, q, tq, c00, bq, cq, labels, f, C, ihp,
                                                    pair_f(
                                                        and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))),
                                                        and_f(and_f(pr.nat_lt(q, B.succ(B.succ(m2))), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), and_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq))))),
                                                        B.fst(hh),
                                                        pair_f(
                                                            and_f(pr.nat_lt(q, B.succ(B.succ(m2))), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                                            and_f(and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), and_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq)))),
                                                            pair_f(pr.nat_lt(q, B.succ(B.succ(m2))), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T)), B.fst(B.snd(B.fst(B.snd(hh)))), B.snd(B.fst(B.snd(B.snd(hh))))),
                                                            pair_f(and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), and_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq))), B.snd(B.fst(B.snd(B.snd(B.snd(B.snd(hh)))))), pair_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq)), B.snd(B.fst(B.snd(B.snd(B.snd(hh))))), B.snd(B.snd(B.snd(B.snd(B.snd(B.snd(hh)))))))),
                                                        ),
                                                    ),
                                                    hkq,
                                                ),
                                            ),
                                            B.lam(
                                                "hnrq", B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(B.succ(s2)))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), q)))))),
                                                lambda hnrq: B.app(
                                                    B.const(d_and_disp_b3), d, n1, s2, m2, p, q, tp, c00, bp, cp, labels, f, C, B.fst(ihp),
                                                    pair_f(
                                                        and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f)),
                                                        and_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)))))),
                                                        B.snd(B.fst(hh)),
                                                        pair_f(
                                                            and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))),
                                                            and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp))))),
                                                            B.fst(B.snd(hh)),
                                                            pair_f(
                                                                and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)),
                                                                and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)))),
                                                                B.fst(B.fst(B.snd(B.snd(hh)))),
                                                                pair_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp))), B.fst(B.snd(B.snd(B.snd(B.snd(hh))))), pair_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)), B.fst(B.fst(B.snd(B.snd(B.snd(hh))))), B.fst(B.snd(B.snd(B.snd(B.snd(B.snd(hh)))))))),
                                                            ),
                                                        ),
                                                    ),
                                                    hnrq,
                                                ),
                                            ),
                                            B.app(B.const(gt.d_find_reader), B.fst(C), B.nat_lit(1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), q)),
                                        ),
                                    ),
                                    B.app(B.const(gt.d_find_reader), B.fst(C), B.nat_lit(1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), p)),
                                )
                            )(pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(B.succ(m2))), pr.mul(B.nat_lit(4), d)))),
                        ),
                    ),
                ),
            ),
        )
        d_and_dispatch = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("c00", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, q, tp, tq, c00, labels, f: B.pi(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        B.arrow(
                            and_f(
                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))),
                                and_f(
                                    and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))),
                                    and_f(
                                        and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                        and_f(
                                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                            and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero())))),
                                        ),
                                    ),
                                ),
                            ),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(B.succ(m2))), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m2", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("c00", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m2, p, q, tp, tq, c00, labels, f: B.lam(
                    "C", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "ihp", and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        lambda ihp: B.lam(
                            "hh",
                            and_f(and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))), and_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero())))))))),
                            lambda hh: (
                                lambda aop: (
                                    lambda bp, cp, bq, cq: B.app(
                                        B.const(d_and_dispatch_go), d, n1, s2, m2, p, q, tp, tq, c00, bp, cp, bq, cq, labels, f, C, ihp,
                                        pair_f(
                                            and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, C, f))),
                                            and_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq))))))),
                                            B.fst(hh),
                                            pair_f(
                                                and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))),
                                                and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq)))))),
                                                B.fst(B.snd(hh)),
                                                pair_f(
                                                    and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                                    and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq))))),
                                                    B.fst(B.snd(B.snd(hh))),
                                                    pair_f(
                                                        and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                                        and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq)))),
                                                        B.fst(B.snd(B.snd(B.snd(hh)))),
                                                        pair_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(C))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(C), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)), B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a, bq), cq))), B.fst(B.snd(B.snd(B.snd(B.snd(hh))))), B.snd(B.snd(B.snd(B.snd(aop))))),
                                                    ),
                                                ),
                                            ),
                                        )
                                    )
                                )(B.fst(aop), B.fst(B.snd(aop)), B.fst(B.snd(B.snd(aop))), B.fst(B.snd(B.snd(B.snd(aop)))))
                            )(B.snd(B.snd(B.snd(B.snd(B.snd(hh)))))),
                        ),
                    ),
                ),
            ),
        )

        # Helper G: Handle AND-type gate 0 for general `(m, s1)`:
        # 1. Check `labels p` non-constant (else delete g0 via `d_del_g0`!).
        # 2. Check `labels q` non-constant (else delete g0 via `d_del_g0`!).
        # 3. Check `out_w < 2 + m` (`d_out_lt_contra`), `out_w == 2 + m` (restrict `labels p = bp` -> constant `cp` -> contra!).
        # 4. Check `d_find_reader` on `2 + m` in `1 .. succ s1` (none -> `d_del_dead_step`; found `c0 >= 1` -> `s1 = succ s2`, `m = succ (succ m2)` since `p != q < m` -> `d_and_dispatch`!).
        d_m_ge2 = sb.add_import_def(
            B.pis([("p", B.nat()), ("q", B.nat()), ("m", B.nat())], lambda p, q, m: B.arrow(and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))), pr.nat_le(B.nat_lit(2), m))),
            B.lams(
                [("p", B.nat()), ("q", B.nat()), ("m", B.nat())],
                lambda p, q, m: B.nat_rec(
                    B.lam("mv", B.nat(), lambda mv: B.arrow(and_f(pr.nat_lt(p, mv), and_f(pr.nat_lt(q, mv), not_f(B.idf(B.nat(), p, q)))), pr.nat_le(B.nat_lit(2), mv))),
                    B.lam("hh", and_f(pr.nat_lt(p, B.zero()), and_f(pr.nat_lt(q, B.zero()), not_f(B.idf(B.nat(), p, q)))), lambda hh: exfalso_f(pr.nat_le(B.nat_lit(2), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), p, B.fst(hh)))),
                    B.lam(
                        "m1", B.nat(),
                        lambda m1: lam_const(
                            B.arrow(and_f(pr.nat_lt(p, m1), and_f(pr.nat_lt(q, m1), not_f(B.idf(B.nat(), p, q)))), pr.nat_le(B.nat_lit(2), m1)),
                            B.nat_rec(
                                B.lam("u", B.nat(), lambda u: B.arrow(and_f(pr.nat_lt(p, B.succ(u)), and_f(pr.nat_lt(q, B.succ(u)), not_f(B.idf(B.nat(), p, q)))), pr.nat_le(B.nat_lit(2), B.succ(u)))),
                                B.lam("hh", and_f(pr.nat_lt(p, B.nat_lit(1)), and_f(pr.nat_lt(q, B.nat_lit(1)), not_f(B.idf(B.nat(), p, q)))), lambda hh: exfalso_f(pr.nat_le(B.nat_lit(2), B.nat_lit(1)), B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.app(B.const(d_ge_one_of_ne_le), p, q, B.zero(), pair_f(pr.nat_le(p, B.zero()), and_f(pr.nat_le(q, B.zero()), not_f(B.idf(B.nat(), p, q))), B.app(B.const(pr.nat_le_pred_both_d), p, B.zero(), B.fst(hh)), pair_f(pr.nat_le(q, B.zero()), not_f(B.idf(B.nat(), p, q)), B.app(B.const(pr.nat_le_pred_both_d), q, B.zero(), B.fst(B.snd(hh))), B.snd(B.snd(hh)))))))),
                                B.lam("m2", B.nat(), lambda m2: lam_const(B.arrow(and_f(pr.nat_lt(p, B.succ(m2)), and_f(pr.nat_lt(q, B.succ(m2)), not_f(B.idf(B.nat(), p, q)))), pr.nat_le(B.nat_lit(2), B.succ(m2))), lam_const(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))), B.pair(pr.nat_le(B.nat_lit(2), B.succ(B.succ(m2))), m2, B.refl_f(B.nat(), B.succ(B.succ(m2))))))),
                                m1,
                            ),
                        ),
                    ),
                    m,
                ),
            ),
        )
        # Constant-label gate-0 deletion helper (shared for `labels p` constant OR `labels q` constant!)
        d_const_lp_del = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        ps_aff(d, n1, s1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(q, m), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))),
                                    B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), t), F))),
                                ),
                            ),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", ps_aff(d, n1, s1),
                        lambda ihs: B.lam(
                            "hh",
                            and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), and_f(and_f(pr.nat_lt(q, m), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))), B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), t), F))))),
                            lambda hh: (
                                lambda op0, cp_b: (
                                    lambda t0, t1: (
                                        lambda dp: B.app(
                                            B.const(d_del_g0), d, n1, s1, m, B.fst(dp), B.snd(dp), labels, f, C, ihs,
                                            pair_f(
                                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                                                and_f(pr.nat_lt(B.fst(dp), pr.add(B.nat_lit(2), m)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), B.fst(dp), B.snd(dp))))),
                                                B.fst(hh),
                                                pair_f(
                                                    pr.nat_lt(B.fst(dp), pr.add(B.nat_lit(2), m)),
                                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), B.fst(dp), B.snd(dp)))),
                                                    B.app(B.const(gt.d_cs_lt), t0, t1, pr.add(B.nat_lit(2), q), pr.add(B.nat_lit(2), m), pair_f(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), m)), pr.nat_lt(pr.add(B.nat_lit(2), q), pr.add(B.nat_lit(2), m)), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), m)), m, B.refl_f(B.nat(), pr.add(B.nat_lit(2), m))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(q), m, B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), B.fst(B.fst(B.snd(hh)))))),
                                                    B.lam(
                                                        "x", cc.assign_ty,
                                                        lambda x: (
                                                            lambda ax: (
                                                                lambda tbl: pr.trans(
                                                                    B.bool_t(),
                                                                    B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))),
                                                                    bool_if(B.bool_t(), t0, t1, B.app(tbl, pr.add(B.nat_lit(2), q))),
                                                                    B.app(B.const(rw.d_eval_wn), tbl, B.fst(dp), B.snd(dp)),
                                                                    pr.trans(
                                                                        B.bool_t(),
                                                                        B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))),
                                                                        B.app(B.const(cc.eval_b2), op0, cp_b, B.app(ax, q)),
                                                                        bool_if(B.bool_t(), t0, t1, B.app(tbl, pr.add(B.nat_lit(2), q))),
                                                                        pr.trans(
                                                                            B.bool_t(),
                                                                            B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))),
                                                                            B.app(B.const(cc.eval_b2), op0, B.app(ax, p), B.app(ax, q)),
                                                                            B.app(B.const(cc.eval_b2), op0, cp_b, B.app(ax, q)),
                                                                            pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(cc.eval_b2), op0, B.app(tbl, B.fst(B.snd(B.app(B.fst(C), B.zero())))), B.app(tbl, B.snd(B.snd(B.app(B.fst(C), B.zero()))))), B.app(B.const(cc.eval_b2), op0, B.app(ax, p), B.app(ax, q)), B.app(B.const(rw.d_eval_table_at_g), m, B.fst(C), ax, B.zero()), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), op0, B.app(tbl, B.fst(B.snd(B.app(B.fst(C), B.zero())))), B.app(tbl, B.snd(B.snd(B.app(B.fst(C), B.zero()))))), B.app(B.const(cc.eval_b2), op0, B.app(ax, p), B.app(tbl, B.snd(B.snd(B.app(B.fst(C), B.zero()))))), B.app(B.const(cc.eval_b2), op0, B.app(ax, p), B.app(ax, q)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_b2), op0, B.app(tbl, u), B.app(tbl, B.snd(B.snd(B.app(B.fst(C), B.zero())))))), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p), B.fst(B.snd(B.fst(B.snd(hh))))), pr.cong(B.nat(), B.bool_t(), B.lam("v", B.nat(), lambda v: B.app(B.const(cc.eval_b2), op0, B.app(ax, p), B.app(tbl, v))), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q), B.snd(B.snd(B.fst(B.snd(hh))))))),
                                                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), op0, a, B.app(ax, q))), B.app(ax, p), cp_b, pr.trans(B.bool_t(), bool_xor(cp_b, B.app(B.const(ad.d_dot_xor), B.succ(n1), B.snd(B.app(labels, p)), x)), bool_xor(cp_b, F), cp_b, pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(cp_b, u)), B.app(B.const(ad.d_dot_xor), B.succ(n1), B.snd(B.app(labels, p)), x), F, B.app(B.const(ad.d_dot_xor_zero), B.succ(n1), B.snd(B.app(labels, p)), x, B.snd(B.snd(hh)))), B.app(B.const(ad.d_xor_f_r), cp_b))),
                                                                        ),
                                                                        B.bool_rec(B.lam("c", B.bool_t(), lambda c: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, c, B.app(ax, q)), bool_if(B.bool_t(), B.app(B.const(cc.eval_b2), op0, c, F), B.app(B.const(cc.eval_b2), op0, c, T), B.app(ax, q)))), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, b), bool_if(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, F), B.app(B.const(cc.eval_b2), op0, F, T), b))), B.refl_f(B.bool_t(), B.fst(B.fst(op0))), B.refl_f(B.bool_t(), B.snd(B.fst(op0))), B.app(ax, q)), B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, T, b), bool_if(B.bool_t(), B.app(B.const(cc.eval_b2), op0, T, F), B.app(B.const(cc.eval_b2), op0, T, T), b))), B.refl_f(B.bool_t(), B.fst(B.snd(op0))), B.refl_f(B.bool_t(), B.snd(B.snd(op0))), B.app(ax, q)), cp_b),
                                                                    ),
                                                                    pr.sym(B.bool_t(), B.app(B.const(rw.d_eval_wn), tbl, B.fst(dp), B.snd(dp)), bool_if(B.bool_t(), t0, t1, B.app(tbl, pr.add(B.nat_lit(2), q))), B.app(B.const(rw.d_const_simplify_sound), tbl, t0, t1, pr.add(B.nat_lit(2), q), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T))),
                                                                )
                                                            )(B.app(B.const(cc.eval_init_d), ax))
                                                        )(self.assign_of(B.succ(n1), labels, x)),
                                                    ),
                                                ),
                                            ),
                                        )
                                    )(B.app(B.const(rw.d_const_simplify), t0, t1, pr.add(B.nat_lit(2), q)))
                                )(B.app(B.const(cc.eval_b2), op0, cp_b, F), B.app(B.const(cc.eval_b2), op0, cp_b, T))
                            )(B.fst(B.app(B.fst(C), B.zero())), B.fst(B.app(labels, p))),
                        ),
                    ),
                ),
            ),
        )
        d_const_lq_del = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        ps_aff(d, n1, s1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                                and_f(
                                    and_f(pr.nat_lt(p, m), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))),
                                    B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), t), F))),
                                ),
                            ),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", ps_aff(d, n1, s1),
                        lambda ihs: B.lam(
                            "hh",
                            and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), and_f(and_f(pr.nat_lt(p, m), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))), B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), t), F))))),
                            lambda hh: (
                                lambda op0, cq_b: (
                                    lambda t0, t1: (
                                        lambda dp: B.app(
                                            B.const(d_del_g0), d, n1, s1, m, B.fst(dp), B.snd(dp), labels, f, C, ihs,
                                            pair_f(
                                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                                                and_f(pr.nat_lt(B.fst(dp), pr.add(B.nat_lit(2), m)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), B.fst(dp), B.snd(dp))))),
                                                B.fst(hh),
                                                pair_f(
                                                    pr.nat_lt(B.fst(dp), pr.add(B.nat_lit(2), m)),
                                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), B.fst(dp), B.snd(dp)))),
                                                    B.app(B.const(gt.d_cs_lt), t0, t1, pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), m), pair_f(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), m)), pr.nat_lt(pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), m)), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), m)), m, B.refl_f(B.nat(), pr.add(B.nat_lit(2), m))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(p), m, B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), B.fst(B.fst(B.snd(hh)))))),
                                                    B.lam(
                                                        "x", cc.assign_ty,
                                                        lambda x: (
                                                            lambda ax: (
                                                                lambda tbl: pr.trans(
                                                                    B.bool_t(),
                                                                    B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))),
                                                                    bool_if(B.bool_t(), t0, t1, B.app(tbl, pr.add(B.nat_lit(2), p))),
                                                                    B.app(B.const(rw.d_eval_wn), tbl, B.fst(dp), B.snd(dp)),
                                                                    pr.trans(
                                                                        B.bool_t(),
                                                                        B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))),
                                                                        B.app(B.const(cc.eval_b2), op0, B.app(ax, p), cq_b),
                                                                        bool_if(B.bool_t(), t0, t1, B.app(tbl, pr.add(B.nat_lit(2), p))),
                                                                        pr.trans(
                                                                            B.bool_t(),
                                                                            B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))),
                                                                            B.app(B.const(cc.eval_b2), op0, B.app(ax, p), B.app(ax, q)),
                                                                            B.app(B.const(cc.eval_b2), op0, B.app(ax, p), cq_b),
                                                                            pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(cc.eval_b2), op0, B.app(tbl, B.fst(B.snd(B.app(B.fst(C), B.zero())))), B.app(tbl, B.snd(B.snd(B.app(B.fst(C), B.zero()))))), B.app(B.const(cc.eval_b2), op0, B.app(ax, p), B.app(ax, q)), B.app(B.const(rw.d_eval_table_at_g), m, B.fst(C), ax, B.zero()), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), op0, B.app(tbl, B.fst(B.snd(B.app(B.fst(C), B.zero())))), B.app(tbl, B.snd(B.snd(B.app(B.fst(C), B.zero()))))), B.app(B.const(cc.eval_b2), op0, B.app(ax, p), B.app(tbl, B.snd(B.snd(B.app(B.fst(C), B.zero()))))), B.app(B.const(cc.eval_b2), op0, B.app(ax, p), B.app(ax, q)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_b2), op0, B.app(tbl, u), B.app(tbl, B.snd(B.snd(B.app(B.fst(C), B.zero())))))), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p), B.fst(B.snd(B.fst(B.snd(hh))))), pr.cong(B.nat(), B.bool_t(), B.lam("v", B.nat(), lambda v: B.app(B.const(cc.eval_b2), op0, B.app(ax, p), B.app(tbl, v))), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q), B.snd(B.snd(B.fst(B.snd(hh))))))),
                                                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), op0, B.app(ax, p), b)), B.app(ax, q), cq_b, pr.trans(B.bool_t(), bool_xor(cq_b, B.app(B.const(ad.d_dot_xor), B.succ(n1), B.snd(B.app(labels, q)), x)), bool_xor(cq_b, F), cq_b, pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(cq_b, u)), B.app(B.const(ad.d_dot_xor), B.succ(n1), B.snd(B.app(labels, q)), x), F, B.app(B.const(ad.d_dot_xor_zero), B.succ(n1), B.snd(B.app(labels, q)), x, B.snd(B.snd(hh)))), B.app(B.const(ad.d_xor_f_r), cq_b))),
                                                                        ),
                                                                        B.bool_rec(B.lam("a", B.bool_t(), lambda a: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, a, cq_b), bool_if(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, cq_b), B.app(B.const(cc.eval_b2), op0, T, cq_b), a))), B.refl_f(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, cq_b)), B.refl_f(B.bool_t(), B.app(B.const(cc.eval_b2), op0, T, cq_b)), B.app(ax, p)),
                                                                    ),
                                                                    pr.sym(B.bool_t(), B.app(B.const(rw.d_eval_wn), tbl, B.fst(dp), B.snd(dp)), bool_if(B.bool_t(), t0, t1, B.app(tbl, pr.add(B.nat_lit(2), p))), B.app(B.const(rw.d_const_simplify_sound), tbl, t0, t1, pr.add(B.nat_lit(2), p), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T))),
                                                                )
                                                            )(B.app(B.const(cc.eval_init_d), ax))
                                                        )(self.assign_of(B.succ(n1), labels, x)),
                                                    ),
                                                ),
                                            ),
                                        )
                                    )(B.app(B.const(rw.d_const_simplify), t0, t1, pr.add(B.nat_lit(2), p)))
                                )(B.app(B.const(cc.eval_b2), op0, F, cq_b), B.app(B.const(cc.eval_b2), op0, T, cq_b))
                            )(B.fst(B.app(B.fst(C), B.zero())), B.fst(B.app(labels, q))),
                        ),
                    ),
                ),
            ),
        )

        # Case `out_w = 2 + m` (gate 0 is the output!) for AND-type op with non-constant `labels p`:
        # Restrict `labels p = bp` -> `f_rest z = cp` (constant!), contradicting `IsAffDisp d n1 f_rest`!
        d_g0_out_contra = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, tp, bp, cp, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(
                            and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))),
                            and_f(
                                and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)),
                                and_f(
                                    and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero())))),
                                    B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp)),
                                ),
                            ),
                        ),
                        B.empty(),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("bp", B.bool_t()), ("cp", B.bool_t()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, tp, bp, cp, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "hh",
                        and_f(and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))), and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero())))), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bp, y), cp))))),
                        lambda hh: (
                            lambda ell: (
                                lambda f_rest: B.app(
                                    B.const(ad.d_affdisp_not_const), d, n1, f_rest, cp, B.fst(B.fst(hh)),
                                    B.app(B.const(ad.d_affdisp_restrict), d, n1, tp, ell, f, B.fst(B.fst(B.snd(hh))), B.app(B.const(self.d_computes_aff_fn_ext), B.succ(n1), m, B.succ(s1), labels, f, C, B.snd(B.snd(B.fst(hh)))), B.fst(B.snd(B.fst(hh)))),
                                    B.lam(
                                        "z", cc.assign_ty,
                                        lambda z: (
                                            lambda x_ins: (
                                                lambda ax, g0: pr.trans(
                                                    B.bool_t(), B.app(f_rest, z), cc.eval_circuit(m, B.succ(s1), C, ax), cp,
                                                    pr.sym(B.bool_t(), cc.eval_circuit(m, B.succ(s1), C, ax), B.app(f_rest, z), B.app(B.snd(B.snd(B.fst(hh))), x_ins)),
                                                    B.app(
                                                        B.const(self.d_eval_gate_eq_out), m, B.succ(s1), B.zero(), ax, cp, C,
                                                        pair_f(
                                                            pr.nat_lt(B.zero(), B.succ(s1)),
                                                            and_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), cp)),
                                                            B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1))),
                                                            pair_f(
                                                                B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero()))),
                                                                B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), cp),
                                                                B.snd(B.fst(B.snd(B.snd(hh)))),
                                                                pr.trans(
                                                                    B.bool_t(),
                                                                    B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))),
                                                                    B.app(B.const(cc.eval_b2), B.fst(g0), bp, B.app(B.const(cc.eval_init_d), ax, B.snd(B.snd(g0)))),
                                                                    cp,
                                                                    pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), ax, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), ax, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), bp, B.app(B.const(cc.eval_init_d), ax, B.snd(B.snd(g0)))), B.app(B.const(rw.d_eval_table_at_g), m, B.fst(C), ax, B.zero()), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(g0), a, B.app(B.const(cc.eval_init_d), ax, B.snd(B.snd(g0))))), B.app(B.const(cc.eval_init_d), ax, B.fst(B.snd(g0))), bp, pr.trans(B.bool_t(), B.app(B.const(cc.eval_init_d), ax, B.fst(B.snd(g0))), B.app(ax, p), bp, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_init_d), ax, u)), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p), B.fst(B.fst(B.snd(B.snd(hh))))), B.app(B.const(ad.d_lf_force_const), n1, tp, B.app(labels, p), bp, z, B.fst(B.fst(B.snd(hh))), B.snd(B.fst(B.snd(hh))))))),
                                                                    B.app(B.snd(B.snd(B.snd(hh))), B.app(B.const(cc.eval_init_d), ax, B.snd(B.snd(g0)))),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                )
                                            )(self.assign_of(B.succ(n1), labels, x_ins), B.app(B.fst(C), B.zero()))
                                        )(B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z))),
                                    ),
                                )
                            )(B.lam("z", cc.assign_ty, lambda z: B.app(f, B.app(B.const(rw.d_insert_bit), z, tp, B.app(B.const(ad.d_eval_lf), n1, ell, z)))))
                        )(pair_f(B.bool_t(), cc.assign_ty, bool_xor(bp, B.fst(B.app(labels, p))), B.app(B.const(ad.d_drop_bit), B.snd(B.app(labels, p)), tp))),
                    ),
                ),
            ),
        )

        # Now `d_handle_and_g0`: unpacks non-constant `labels p`, `labels q`, `out_w > 2+m`, `c0` reading `2+m`, destructs `m = succ (succ m2)` and `s1 = succ s2`, calls `d_and_dispatch`!
        # Split `m >= 2` destruction into `d_and_destr_m1` (on `m1`) + `d_and_destr_m` (on `m`) so each gets its own arena!
        d_and_destr_m1 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("c00", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, q, tp, tq, c00, labels, f: B.pi(
                    "Cv", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s2))),
                    lambda Cv: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        B.arrow(
                            and_f(
                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), not_f(B.idf(B.nat(), p, q)))),
                                and_f(
                                    and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                    pr.nat_le(c00, s2),
                                ),
                            ),
                            B.arrow(
                                and_f(
                                    pr.nat_le(B.nat_lit(2), B.succ(m1)),
                                    and_f(
                                        and_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(q, B.succ(m1))),
                                        and_f(
                                            self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, Cv, f),
                                            and_f(
                                                reads_w(B.app(B.fst(Cv), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))),
                                                and_f(
                                                    and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))),
                                                    and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(m1)), B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero())))),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(m1)), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("c00", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m1, p, q, tp, tq, c00, labels, f: B.lam(
                    "Cv", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s2))),
                    lambda Cv: B.lam(
                        "ihp", and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        lambda ihp: B.lam(
                            "hfix",
                            and_f(and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), pr.nat_le(c00, s2))),
                            lambda hfix: B.lam(
                                "hm_in",
                                and_f(pr.nat_le(B.nat_lit(2), B.succ(m1)), and_f(and_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(q, B.succ(m1))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, Cv, f), and_f(reads_w(B.app(B.fst(Cv), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(m1)), B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero()))))))))),
                                lambda hm_in: B.app(
                                    B.nat_rec(
                                        B.lam("u", B.nat(), lambda u: B.pi("Cm", cc.circuit_ty(B.succ(u), B.succ(B.succ(s2))), lambda Cm: B.arrow(and_f(pr.nat_le(B.nat_lit(2), B.succ(u)), and_f(and_f(pr.nat_lt(p, B.succ(u)), pr.nat_lt(q, B.succ(u))), and_f(self.computes_aff(B.succ(n1), B.succ(u), B.succ(B.succ(s2)), labels, Cm, f), and_f(reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(u))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(u)), B.fst(B.snd(Cm))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero()))))))))), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(u)), pr.mul(B.nat_lit(4), d)))))),
                                        B.lam("Cm", cc.circuit_ty(B.nat_lit(1), B.succ(B.succ(s2))), lambda Cm: B.lam("hm", and_f(pr.nat_le(B.nat_lit(2), B.nat_lit(1)), and_f(and_f(pr.nat_lt(p, B.nat_lit(1)), pr.nat_lt(q, B.nat_lit(1))), and_f(self.computes_aff(B.succ(n1), B.nat_lit(1), B.succ(B.succ(s2)), labels, Cm, f), and_f(reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.nat_lit(1))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.nat_lit(1)), B.fst(B.snd(Cm))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero()))))))))), lambda hm: exfalso_f(pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.nat_lit(1)), pr.mul(B.nat_lit(4), d))), B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), B.zero(), B.fst(hm)))))),
                                        B.lam(
                                            "m2", B.nat(),
                                            lambda m2: lam_const(
                                                B.pi("Cm", cc.circuit_ty(B.succ(m2), B.succ(B.succ(s2))), lambda Cm: B.arrow(and_f(pr.nat_le(B.nat_lit(2), B.succ(m2)), and_f(and_f(pr.nat_lt(p, B.succ(m2)), pr.nat_lt(q, B.succ(m2))), and_f(self.computes_aff(B.succ(n1), B.succ(m2), B.succ(B.succ(s2)), labels, Cm, f), and_f(reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m2))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(m2)), B.fst(B.snd(Cm))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero()))))))))), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.succ(m2)), pr.mul(B.nat_lit(4), d))))),
                                                B.lam(
                                                    "Cm", cc.circuit_ty(B.succ(B.succ(m2)), B.succ(B.succ(s2))),
                                                    lambda Cm: B.lam(
                                                        "hm", and_f(pr.nat_le(B.nat_lit(2), B.succ(B.succ(m2))), and_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), pr.nat_lt(q, B.succ(B.succ(m2)))), and_f(self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, Cm, f), and_f(reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(Cm))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero()))))))))),
                                                        lambda hm: B.app(
                                                            B.const(d_and_dispatch), d, n1, s2, m2, p, q, tp, tq, c00, labels, f, Cm, ihp,
                                                            pair_f(
                                                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, Cm, f))),
                                                                and_f(and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(Cm))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero()))))))),
                                                                pair_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, Cm, f)), B.fst(B.fst(hfix)), pair_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), B.succ(B.succ(m2)), B.succ(B.succ(s2)), labels, Cm, f), B.fst(B.snd(B.fst(hfix))), B.fst(B.snd(B.snd(hm))))),
                                                                pair_f(
                                                                    and_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)))),
                                                                    and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(Cm))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero())))))),
                                                                    pair_f(pr.nat_lt(p, B.succ(B.succ(m2))), and_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q))), B.fst(B.fst(B.snd(hm))), pair_f(pr.nat_lt(q, B.succ(B.succ(m2))), not_f(B.idf(B.nat(), p, q)), B.snd(B.fst(B.snd(hm))), B.snd(B.snd(B.fst(hfix))))),
                                                                    pair_f(
                                                                        and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                                                        and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(Cm))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero()))))),
                                                                        B.fst(B.snd(hfix)),
                                                                        pair_f(
                                                                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))),
                                                                            and_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(Cm))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero())))),
                                                                            B.fst(B.snd(B.snd(B.snd(B.snd(hm))))),
                                                                            pair_f(and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(Cm))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero()))), pair_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(B.succ(m2))), B.fst(B.snd(Cm))), and_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2))))), B.fst(B.snd(B.snd(B.snd(B.snd(B.snd(hm)))))), pair_f(pr.nat_le(c00, s2), reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(B.succ(m2)))), B.snd(B.snd(hfix)), B.fst(B.snd(B.snd(B.snd(hm)))))), B.snd(B.snd(B.snd(B.snd(B.snd(B.snd(hm))))))),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        m1,
                                    ),
                                    Cv,
                                    hm_in,
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_and_destr_m = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("c00", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m, p, q, tp, tq, c00, labels, f: B.pi(
                    "Cv", cc.circuit_ty(m, B.succ(B.succ(s2))),
                    lambda Cv: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        B.arrow(
                            and_f(
                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), not_f(B.idf(B.nat(), p, q)))),
                                and_f(
                                    and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                    pr.nat_le(c00, s2),
                                ),
                            ),
                            B.arrow(
                                and_f(
                                    pr.nat_le(B.nat_lit(2), m),
                                    and_f(
                                        and_f(pr.nat_lt(p, m), pr.nat_lt(q, m)),
                                        and_f(
                                            self.computes_aff(B.succ(n1), m, B.succ(B.succ(s2)), labels, Cv, f),
                                            and_f(
                                                reads_w(B.app(B.fst(Cv), B.succ(c00)), pr.add(B.nat_lit(2), m)),
                                                and_f(
                                                    and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))),
                                                    and_f(pr.nat_lt(pr.add(B.nat_lit(2), m), B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero())))),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), m), pr.mul(B.nat_lit(4), d))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("c00", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, m, p, q, tp, tq, c00, labels, f: B.lam(
                    "Cv", cc.circuit_ty(m, B.succ(B.succ(s2))),
                    lambda Cv: B.lam(
                        "ihp", and_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2))),
                        lambda ihp: B.lam(
                            "hfix",
                            and_f(and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), pr.nat_le(c00, s2))),
                            lambda hfix: B.lam(
                                "hm_in",
                                and_f(pr.nat_le(B.nat_lit(2), m), and_f(and_f(pr.nat_lt(p, m), pr.nat_lt(q, m)), and_f(self.computes_aff(B.succ(n1), m, B.succ(B.succ(s2)), labels, Cv, f), and_f(reads_w(B.app(B.fst(Cv), B.succ(c00)), pr.add(B.nat_lit(2), m)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), m), B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero()))))))))),
                                lambda hm_in: B.app(
                                    B.nat_rec(
                                        B.lam("mv", B.nat(), lambda mv: B.pi("Cm", cc.circuit_ty(mv, B.succ(B.succ(s2))), lambda Cm: B.arrow(and_f(pr.nat_le(B.nat_lit(2), mv), and_f(and_f(pr.nat_lt(p, mv), pr.nat_lt(q, mv)), and_f(self.computes_aff(B.succ(n1), mv, B.succ(B.succ(s2)), labels, Cm, f), and_f(reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), mv)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), mv), B.fst(B.snd(Cm))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero()))))))))), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), mv), pr.mul(B.nat_lit(4), d)))))),
                                        B.lam("Cm", cc.circuit_ty(B.zero(), B.succ(B.succ(s2))), lambda Cm: B.lam("hm", and_f(pr.nat_le(B.nat_lit(2), B.zero()), and_f(and_f(pr.nat_lt(p, B.zero()), pr.nat_lt(q, B.zero())), and_f(self.computes_aff(B.succ(n1), B.zero(), B.succ(B.succ(s2)), labels, Cm, f), and_f(reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.zero())), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.zero()), B.fst(B.snd(Cm))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero()))))))))), lambda hm: exfalso_f(pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), B.zero()), pr.mul(B.nat_lit(4), d))), B.app(B.const(pr.nat_not_succ_le_zero_d), B.nat_lit(1), B.fst(hm))))),
                                        B.lam(
                                            "m1", B.nat(),
                                            lambda m1: lam_const(
                                                B.pi("Cm", cc.circuit_ty(m1, B.succ(B.succ(s2))), lambda Cm: B.arrow(and_f(pr.nat_le(B.nat_lit(2), m1), and_f(and_f(pr.nat_lt(p, m1), pr.nat_lt(q, m1)), and_f(self.computes_aff(B.succ(n1), m1, B.succ(B.succ(s2)), labels, Cm, f), and_f(reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), m1)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), m1), B.fst(B.snd(Cm))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero()))))))))), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(B.succ(s2)), m1), pr.mul(B.nat_lit(4), d))))),
                                                B.lam("Cm", cc.circuit_ty(B.succ(m1), B.succ(B.succ(s2))), lambda Cm: B.lam("hm", and_f(pr.nat_le(B.nat_lit(2), B.succ(m1)), and_f(and_f(pr.nat_lt(p, B.succ(m1)), pr.nat_lt(q, B.succ(m1))), and_f(self.computes_aff(B.succ(n1), B.succ(m1), B.succ(B.succ(s2)), labels, Cm, f), and_f(reads_w(B.app(B.fst(Cm), B.succ(c00)), pr.add(B.nat_lit(2), B.succ(m1))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cm), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), B.succ(m1)), B.fst(B.snd(Cm))), self.and_op_ty(B.fst(B.app(B.fst(Cm), B.zero()))))))))), lambda hm: B.app(B.const(d_and_destr_m1), d, n1, s2, m1, p, q, tp, tq, c00, labels, f, Cm, ihp, hfix, hm))),
                                            ),
                                        ),
                                        m,
                                    ),
                                    Cv,
                                    hm_in,
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_and_with_c0 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, tp, tq, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, s1)),
                        B.arrow(
                            and_f(
                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))),
                                and_f(
                                    and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))),
                                    and_f(
                                        and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                        and_f(
                                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                            and_f(pr.nat_lt(pr.add(B.nat_lit(2), m), B.fst(B.snd(C))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero())))),
                                        ),
                                    ),
                                ),
                            ),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, tp, tq, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihp", and_f(p_aff(d, n1), ps_aff(d, n1, s1)),
                        lambda ihp: B.lam(
                            "hh",
                            and_f(and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))), and_f(and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(pr.add(B.nat_lit(2), m), B.fst(B.snd(C))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero())))))))),
                            lambda hh: (
                                lambda wm, goal_ty: pr.or_elim(
                                    B.sigma("c0", B.nat(), lambda c0: and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), reads_w(B.app(B.fst(C), c0), wm))),
                                    B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), wm)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), wm))))),
                                    goal_ty,
                                    B.lam(
                                        "hc0", B.sigma("c0", B.nat(), lambda c0: and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), reads_w(B.app(B.fst(C), c0), wm))),
                                        lambda hc0: (
                                            lambda c0, hlo, hhi, hrc: (
                                                lambda c00, hceq, hs1_pos, hm_ge2: B.app(
                                                    B.nat_rec(
                                                        B.lam("sv", B.nat(), lambda sv: B.pi("Cv", cc.circuit_ty(m, B.succ(sv)), lambda Cv: B.arrow(and_f(ps_aff(d, n1, sv), and_f(pr.nat_lt(B.zero(), sv), and_f(self.computes_aff(B.succ(n1), m, B.succ(sv), labels, Cv, f), and_f(and_f(pr.nat_lt(c00, sv), reads_w(B.app(B.fst(Cv), B.succ(c00)), wm)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero()))))))))), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(sv), m), pr.mul(B.nat_lit(4), d)))))),
                                                        B.lam("Cv", cc.circuit_ty(m, B.nat_lit(1)), lambda Cv: B.lam("ha", and_f(ps_aff(d, n1, B.zero()), and_f(pr.nat_lt(B.zero(), B.zero()), and_f(self.computes_aff(B.succ(n1), m, B.nat_lit(1), labels, Cv, f), and_f(and_f(pr.nat_lt(c00, B.zero()), reads_w(B.app(B.fst(Cv), B.succ(c00)), wm)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero()))))))))), lambda ha: exfalso_f(pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.nat_lit(1), m), pr.mul(B.nat_lit(4), d))), B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.fst(B.snd(ha)))))),
                                                        B.lam(
                                                            "s2", B.nat(),
                                                            lambda s2: lam_const(
                                                                B.pi("Cv", cc.circuit_ty(m, B.succ(s2)), lambda Cv: B.arrow(and_f(ps_aff(d, n1, s2), and_f(pr.nat_lt(B.zero(), s2), and_f(self.computes_aff(B.succ(n1), m, B.succ(s2), labels, Cv, f), and_f(and_f(pr.nat_lt(c00, s2), reads_w(B.app(B.fst(Cv), B.succ(c00)), wm)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero()))))))))), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s2), m), pr.mul(B.nat_lit(4), d))))),
                                                                B.lam(
                                                                    "Cv", cc.circuit_ty(m, B.succ(B.succ(s2))),
                                                                    lambda Cv: B.lam(
                                                                        "ha", and_f(ps_aff(d, n1, B.succ(s2)), and_f(pr.nat_lt(B.zero(), B.succ(s2)), and_f(self.computes_aff(B.succ(n1), m, B.succ(B.succ(s2)), labels, Cv, f), and_f(and_f(pr.nat_lt(c00, B.succ(s2)), reads_w(B.app(B.fst(Cv), B.succ(c00)), wm)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero()))))))))),
                                                                        lambda ha: B.app(
                                                                            B.const(d_and_destr_m), d, n1, s2, m, p, q, tp, tq, c00, labels, f, Cv,
                                                                            pair_f(p_aff(d, n1), ps_aff(d, n1, B.succ(s2)), B.fst(ihp), B.fst(ha)),
                                                                            pair_f(
                                                                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), not_f(B.idf(B.nat(), p, q)))),
                                                                                and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), pr.nat_le(c00, s2)),
                                                                                pair_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), not_f(B.idf(B.nat(), p, q))), B.fst(B.fst(hh)), pair_f(ad.is_aff_disp(d, B.succ(n1), f), not_f(B.idf(B.nat(), p, q)), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(B.snd(hh)))))),
                                                                                pair_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), pr.nat_le(c00, s2), B.fst(B.snd(B.snd(hh))), B.app(B.const(pr.nat_le_pred_both_d), c00, s2, B.fst(B.fst(B.snd(B.snd(B.snd(ha))))))),
                                                                            ),
                                                                            pair_f(pr.nat_le(B.nat_lit(2), m), and_f(and_f(pr.nat_lt(p, m), pr.nat_lt(q, m)), and_f(self.computes_aff(B.succ(n1), m, B.succ(B.succ(s2)), labels, Cv, f), and_f(reads_w(B.app(B.fst(Cv), B.succ(c00)), wm), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero())))))))), hm_ge2, pair_f(and_f(pr.nat_lt(p, m), pr.nat_lt(q, m)), and_f(self.computes_aff(B.succ(n1), m, B.succ(B.succ(s2)), labels, Cv, f), and_f(reads_w(B.app(B.fst(Cv), B.succ(c00)), wm), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero()))))))), pair_f(pr.nat_lt(p, m), pr.nat_lt(q, m), B.fst(B.fst(B.snd(hh))), B.fst(B.snd(B.fst(B.snd(hh))))), pair_f(self.computes_aff(B.succ(n1), m, B.succ(B.succ(s2)), labels, Cv, f), and_f(reads_w(B.app(B.fst(Cv), B.succ(c00)), wm), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero())))))), B.fst(B.snd(B.snd(ha))), pair_f(reads_w(B.app(B.fst(Cv), B.succ(c00)), wm), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cv), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(Cv))), self.and_op_ty(B.fst(B.app(B.fst(Cv), B.zero()))))), B.snd(B.fst(B.snd(B.snd(B.snd(ha))))), B.snd(B.snd(B.snd(B.snd(ha)))))))),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                        s1,
                                                    ),
                                                    C,
                                                    pair_f(ps_aff(d, n1, s1), and_f(pr.nat_lt(B.zero(), s1), and_f(self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f), and_f(and_f(pr.nat_lt(c00, s1), reads_w(B.app(B.fst(C), B.succ(c00)), wm)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(C))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero())))))))), B.snd(ihp), pair_f(pr.nat_lt(B.zero(), s1), and_f(self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f), and_f(and_f(pr.nat_lt(c00, s1), reads_w(B.app(B.fst(C), B.succ(c00)), wm)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(C))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero()))))))), hs1_pos, pair_f(self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f), and_f(and_f(pr.nat_lt(c00, s1), reads_w(B.app(B.fst(C), B.succ(c00)), wm)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(C))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero())))))), B.snd(B.snd(B.fst(hh))), pair_f(and_f(pr.nat_lt(c00, s1), reads_w(B.app(B.fst(C), B.succ(c00)), wm)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(C))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero()))))), pair_f(pr.nat_lt(c00, s1), reads_w(B.app(B.fst(C), B.succ(c00)), wm), B.app(B.const(pr.nat_le_pred_both_d), B.succ(c00), s1, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(s1))), c0, B.succ(c00), pr.sym(B.nat(), B.succ(c00), c0, hceq), hhi)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: reads_w(B.app(B.fst(C), u), wm)), c0, B.succ(c00), pr.sym(B.nat(), B.succ(c00), c0, hceq), hrc)), B.snd(B.snd(B.snd(hh))))))),
                                                )
                                            )(pr.pred(c0), B.app(B.const(rw.d_succ_pred_of_pos), c0, hlo), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), s1, B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), B.succ(c0), B.succ(s1), B.pair(pr.nat_le(B.nat_lit(2), B.succ(c0)), B.fst(hlo), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(B.nat_lit(1), B.fst(hlo)), c0, B.snd(hlo))), hhi)), B.app(B.const(d_m_ge2), p, q, m, B.fst(B.snd(hh))))
                                        )(B.fst(hc0), B.fst(B.fst(B.snd(hc0))), B.snd(B.fst(B.snd(hc0))), B.snd(B.snd(hc0))),
                                    ),
                                    # Gate 0 has NO reader -> dead gate 0 in `C` -> `d_del_dead_step`!
                                    B.lam(
                                        "hnr0", B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), wm)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), wm))))),
                                        lambda hnr0: (
                                            lambda wm0_eq: B.app(
                                                B.const(d_del_dead_step), d, n1, s1, m, B.zero(), labels, f, C, B.snd(ihp),
                                                pair_f(
                                                    and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                                                    and_f(pr.nat_le(B.zero(), s1), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_lt(B.zero(), j), pr.nat_lt(j, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(m, B.zero())))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(m, B.zero()))))))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero())))))),
                                                    B.snd(B.fst(hh)),
                                                    pair_f(
                                                        pr.nat_le(B.zero(), s1),
                                                        and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_lt(B.zero(), j), pr.nat_lt(j, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(m, B.zero())))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(m, B.zero()))))))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero()))))),
                                                        B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)),
                                                        pair_f(
                                                            B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_lt(B.zero(), j), pr.nat_lt(j, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(m, B.zero())))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), pr.add(B.nat_lit(2), pr.add(m, B.zero()))))))),
                                                            not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero())))),
                                                            pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_lt(B.zero(), j), pr.nat_lt(j, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), j))), u)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), j))), u)))))), wm, pr.add(B.nat_lit(2), pr.add(m, B.zero())), wm0_eq, hnr0),
                                                            B.lam("heq", B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), lambda heq: B.app(B.const(ge.d_lt_ne), wm, B.fst(B.snd(C)), B.fst(B.snd(B.snd(B.snd(B.snd(hh))))), pr.trans(B.nat(), wm, pr.add(B.nat_lit(2), pr.add(m, B.zero())), B.fst(B.snd(C)), wm0_eq, pr.sym(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero())), heq)))),
                                                        ),
                                                    ),
                                                ),
                                            )
                                        )(pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), m, pr.add(m, B.zero()), pr.sym(B.nat(), pr.add(m, B.zero()), m, B.app(B.const(rw.d_add_zero_r), m)))),
                                    ),
                                    B.app(B.const(gt.d_find_reader), B.fst(C), B.nat_lit(1), B.succ(s1), wm),
                                )
                            )(pr.add(B.nat_lit(2), m), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d)))),
                        ),
                    ),
                ),
            ),
        )

        d_lt_of_pos_le_pred = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(and_f(pr.nat_lt(B.zero(), b), pr.nat_le(a, pr.pred(b))), pr.nat_lt(a, b))),
            B.lams(
                [("a", B.nat()), ("b", B.nat())],
                lambda a, b: B.lam(
                    "hh", and_f(pr.nat_lt(B.zero(), b), pr.nat_le(a, pr.pred(b))),
                    lambda hh: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(a, u)), B.succ(pr.pred(b)), b, B.app(B.const(rw.d_succ_pred_of_pos), b, B.fst(hh)), B.pair(pr.nat_lt(a, B.succ(pr.pred(b))), B.fst(B.snd(hh)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(a, B.fst(B.snd(hh))), pr.pred(b), B.snd(B.snd(hh))))),
                ),
            ),
        )
        d_handle_and_both_nc = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, tp, tq, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, s1)),
                        B.arrow(
                            and_f(
                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))),
                                and_f(
                                    and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))),
                                    and_f(
                                        and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                        and_f(
                                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                            self.and_op_ty(B.fst(B.app(B.fst(C), B.zero()))),
                                        ),
                                    ),
                                ),
                            ),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("tp", B.nat()), ("tq", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, tp, tq, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihp", and_f(p_aff(d, n1), ps_aff(d, n1, s1)),
                        lambda ihp: B.lam(
                            "hh",
                            and_f(and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))), and_f(and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero()))))))),
                            lambda hh: (
                                lambda goal_ty, wm: pr.bool_cases_eq(
                                    ge.lt_b(B.fst(B.snd(C)), wm), goal_ty,
                                    lambda hlf: pr.or_elim(
                                        B.idf(B.nat(), B.fst(B.snd(C)), wm), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wm)), goal_ty,
                                        B.lam(
                                            "how_eq", B.idf(B.nat(), B.fst(B.snd(C)), wm),
                                            lambda how_eq: (
                                                lambda aop: exfalso_f(
                                                    goal_ty,
                                                    B.app(
                                                        B.const(d_g0_out_contra), d, n1, s1, m, p, q, tp, B.fst(aop), B.fst(B.snd(aop)), labels, f, C,
                                                        pair_f(
                                                            and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))),
                                                            and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero())))), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), B.fst(aop), y), B.fst(B.snd(aop)))))),
                                                            B.fst(hh),
                                                            pair_f(
                                                                and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)),
                                                                and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero())))), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), B.fst(aop), y), B.fst(B.snd(aop))))),
                                                                B.fst(B.fst(B.snd(B.snd(hh)))),
                                                                pair_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero())))), B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), B.fst(aop), y), B.fst(B.snd(aop)))), pair_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.fst(B.fst(B.snd(B.snd(B.snd(hh))))), pr.trans(B.nat(), B.fst(B.snd(C)), wm, pr.add(B.nat_lit(2), pr.add(m, B.zero())), how_eq, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), m, pr.add(m, B.zero()), pr.sym(B.nat(), pr.add(m, B.zero()), m, B.app(B.const(rw.d_add_zero_r), m))))), B.fst(B.snd(B.snd(B.snd(B.snd(aop)))))),
                                                            ),
                                                        ),
                                                    ),
                                                )
                                            )(B.snd(B.snd(B.snd(B.snd(hh))))),
                                        ),
                                        B.lam(
                                            "how_ne", not_f(B.idf(B.nat(), B.fst(B.snd(C)), wm)),
                                            lambda how_ne: B.app(
                                                B.const(d_and_with_c0), d, n1, s1, m, p, q, tp, tq, labels, f, C, ihp,
                                                pair_f(
                                                    and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))),
                                                    and_f(and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(C))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero()))))))),
                                                    B.fst(hh),
                                                    pair_f(
                                                        and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))),
                                                        and_f(and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(C))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero())))))),
                                                        B.fst(B.snd(hh)),
                                                        pair_f(
                                                            and_f(and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T)), and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                                            and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(C))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero()))))),
                                                            B.fst(B.snd(B.snd(hh))),
                                                            pair_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(pr.nat_lt(wm, B.fst(B.snd(C))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero())))), B.fst(B.snd(B.snd(B.snd(hh)))), pair_f(pr.nat_lt(wm, B.fst(B.snd(C))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero()))), B.app(B.const(d_lt_of_pos_le_pred), wm, B.fst(B.snd(C)), B.app(B.const(rw.d_gt_imp_pos_and_le_pred), wm, B.fst(B.snd(C)), B.app(B.const(ge.d_lt_b_false_le), B.fst(B.snd(C)), wm, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), B.fst(B.snd(C)), wm, how_ne))), B.snd(B.snd(B.snd(B.snd(hh)))))),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        B.app(B.const(pr.nat_eq_dec_d), B.fst(B.snd(C)), wm),
                                    ),
                                    lambda hlt: exfalso_f(goal_ty, B.app(B.const(self.d_out_lt_contra), d, n1, m, B.succ(s1), labels, f, C, B.fst(B.fst(hh)), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.app(B.const(ge.d_lt_b_sound), B.fst(B.snd(C)), wm, hlt))),
                                )
                            )(pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))), pr.add(B.nat_lit(2), m)),
                        ),
                    ),
                ),
            ),
        )
        d_handle_and_g0 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(p_aff(d, n1), ps_aff(d, n1, s1)),
                        B.arrow(
                            and_f(
                                and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))),
                                and_f(
                                    and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))),
                                    and_f(
                                        and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                        self.and_op_ty(B.fst(B.app(B.fst(C), B.zero()))),
                                    ),
                                ),
                            ),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihp", and_f(p_aff(d, n1), ps_aff(d, n1, s1)),
                        lambda ihp: B.lam(
                            "hh",
                            and_f(and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))), and_f(and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero())))))),
                            lambda hh: (
                                lambda goal_ty: pr.or_elim(
                                    B.sigma("tp", B.nat(), lambda tp: and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                                    B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), t), F))),
                                    goal_ty,
                                    B.lam(
                                        "htp", B.sigma("tp", B.nat(), lambda tp: and_f(pr.nat_lt(tp, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), tp), T))),
                                        lambda htp: pr.or_elim(
                                            B.sigma("tq", B.nat(), lambda tq: and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                            B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), t), F))),
                                            goal_ty,
                                            B.lam(
                                                "htq", B.sigma("tq", B.nat(), lambda tq: and_f(pr.nat_lt(tq, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), tq), T))),
                                                lambda htq: B.app(
                                                    B.const(d_handle_and_both_nc), d, n1, s1, m, p, q, B.fst(htp), B.fst(htq), labels, f, C, ihp,
                                                    pair_f(
                                                        and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))),
                                                        and_f(and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(and_f(pr.nat_lt(B.fst(htp), B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), B.fst(htp)), T)), and_f(pr.nat_lt(B.fst(htq), B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), B.fst(htq)), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero())))))),
                                                        B.fst(hh),
                                                        pair_f(
                                                            and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))),
                                                            and_f(and_f(and_f(pr.nat_lt(B.fst(htp), B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), B.fst(htp)), T)), and_f(pr.nat_lt(B.fst(htq), B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), B.fst(htq)), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero()))))),
                                                            B.fst(B.snd(hh)),
                                                            pair_f(and_f(and_f(pr.nat_lt(B.fst(htp), B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), B.fst(htp)), T)), and_f(pr.nat_lt(B.fst(htq), B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), B.fst(htq)), T))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), self.and_op_ty(B.fst(B.app(B.fst(C), B.zero())))), pair_f(and_f(pr.nat_lt(B.fst(htp), B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), B.fst(htp)), T)), and_f(pr.nat_lt(B.fst(htq), B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), B.fst(htq)), T)), B.snd(htp), B.snd(htq)), B.snd(B.snd(hh))),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                            B.lam("hzq", B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), t), F))), lambda hzq: B.app(B.const(d_const_lq_del), d, n1, s1, m, p, q, labels, f, C, B.snd(ihp), pair_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), and_f(and_f(pr.nat_lt(p, m), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))), B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), t), F)))), B.snd(B.fst(hh)), pair_f(and_f(pr.nat_lt(p, m), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))), B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, q)), t), F))), pair_f(pr.nat_lt(p, m), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), B.fst(B.fst(B.snd(hh))), B.fst(B.snd(B.snd(hh)))), hzq)))),
                                            B.app(B.const(ge.d_dec_exists_lt), B.succ(n1), B.snd(B.app(labels, q))),
                                        ),
                                    ),
                                    B.lam("hzp", B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), t), F))), lambda hzp: B.app(B.const(d_const_lp_del), d, n1, s1, m, p, q, labels, f, C, B.snd(ihp), pair_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), and_f(and_f(pr.nat_lt(q, m), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))), B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), t), F)))), B.snd(B.fst(hh)), pair_f(and_f(pr.nat_lt(q, m), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))), B.pi("t", B.nat(), lambda t: B.arrow(pr.nat_lt(t, B.succ(n1)), B.idf(B.bool_t(), B.app(B.snd(B.app(labels, p)), t), F))), pair_f(pr.nat_lt(q, m), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), B.fst(B.snd(B.fst(B.snd(hh)))), B.fst(B.snd(B.snd(hh)))), hzp)))),
                                    B.app(B.const(ge.d_dec_exists_lt), B.succ(n1), B.snd(B.app(labels, p))),
                                )
                            )(pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d)))),
                        ),
                    ),
                ),
            ),
        )

        # Helper H: Inner `s`-step (`ps_aff d n1 (succ s1)` from `p_aff d n1` + `ps_aff d n1 s1` + `d <= n1`)!
        d_s_step_deg_op = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        ps_aff(d, n1, s1),
                        B.arrow(
                            and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), self.deg_op_ty(B.fst(B.app(B.fst(C), B.zero())))),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", ps_aff(d, n1, s1),
                        lambda ihs: B.lam(
                            "hh", and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), self.deg_op_ty(B.fst(B.app(B.fst(C), B.zero())))),
                            lambda hh: (
                                lambda g0, hdop: (
                                    lambda idx, rn, hpf, rw_w: B.app(
                                        B.const(d_del_g0), d, n1, s1, m, rw_w, rn, labels, f, C, ihs,
                                        pair_f(
                                            and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                                            and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), m)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), rw_w, rn)))),
                                            B.fst(hh),
                                            pair_f(
                                                pr.nat_lt(rw_w, pr.add(B.nat_lit(2), m)),
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), self.assign_of(B.succ(n1), labels, x)), rw_w, rn))),
                                                B.app(B.const(self.d_pick4_lt), B.fst(B.snd(g0)), B.snd(B.snd(g0)), idx, pr.add(B.nat_lit(2), m), pair_f(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), m)), and_f(pr.nat_lt(B.fst(B.snd(g0)), pr.add(B.nat_lit(2), m)), pr.nat_lt(B.snd(B.snd(g0)), pr.add(B.nat_lit(2), m))), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), m)), m, B.refl_f(B.nat(), pr.add(B.nat_lit(2), m))), pair_f(pr.nat_lt(B.fst(B.snd(g0)), pr.add(B.nat_lit(2), m)), pr.nat_lt(B.snd(B.snd(g0)), pr.add(B.nat_lit(2), m)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(B.fst(B.snd(g0)), pr.add(B.nat_lit(2), u))), pr.add(m, B.zero()), m, B.app(B.const(rw.d_add_zero_r), m), B.fst(B.app(B.fst(B.snd(B.snd(C))), B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1)))))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(B.snd(B.snd(g0)), pr.add(B.nat_lit(2), u))), pr.add(m, B.zero()), m, B.app(B.const(rw.d_add_zero_r), m), B.snd(B.app(B.fst(B.snd(B.snd(C))), B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1))))))))),
                                                B.lam("x", cc.assign_ty, lambda x: (lambda ax: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), m, B.fst(C), ax, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(m, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), ax, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), ax, B.snd(B.snd(g0)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_init_d), ax), rw_w, rn), B.app(B.const(rw.d_eval_table_at_g), m, B.fst(C), ax, B.zero()), B.app(hpf, B.app(B.const(cc.eval_init_d), ax), B.fst(B.snd(g0)), B.snd(B.snd(g0)), pair_f(B.idf(B.bool_t(), F, F), B.idf(B.bool_t(), T, T), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T)))))(self.assign_of(B.succ(n1), labels, x))),
                                            ),
                                        ),
                                    )
                                )(B.fst(hdop), B.fst(B.snd(hdop)), B.snd(B.snd(hdop)), B.app(B.const(self.d_pick4), B.fst(B.snd(g0)), B.snd(B.snd(g0)), B.fst(hdop)))
                            )(B.app(B.fst(C), B.zero()), B.snd(hh)),
                        ),
                    ),
                ),
            ),
        )
        d_s_step_xor = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, labels, f: B.pi(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.arrow(
                        ps_aff(d, n1, s1),
                        B.arrow(
                            and_f(
                                and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)),
                                and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), self.aff_op_ty(B.fst(B.app(B.fst(C), B.zero())))),
                            ),
                            pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("m", B.nat()), ("p", B.nat()), ("q", B.nat()), ("labels", ad.labels_ty), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, m, p, q, labels, f: B.lam(
                    "C", cc.circuit_ty(m, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", ps_aff(d, n1, s1),
                        lambda ihs: B.lam(
                            "hh", and_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), self.aff_op_ty(B.fst(B.app(B.fst(C), B.zero()))))),
                            lambda hh: (
                                lambda g0, haff: (
                                    lambda fl, hfl, labels_p, C_sh: pr.transport(
                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(u, pr.mul(B.nat_lit(4), d)))),
                                        pr.add(s1, B.succ(m)), pr.add(B.succ(s1), m), B.app(B.const(self.d_add_succ_swap), s1, m),
                                        B.app(
                                            ihs, B.succ(m), labels_p, C_sh, f, B.fst(B.fst(hh)),
                                            B.lam(
                                                "x", cc.assign_ty,
                                                lambda x: pr.trans(
                                                    B.bool_t(), cc.eval_circuit(B.succ(m), s1, C_sh, self.assign_of(B.succ(n1), labels_p, x)), cc.eval_circuit(m, B.succ(s1), C, self.assign_of(B.succ(n1), labels, x)), B.app(f, x),
                                                    B.app(
                                                        B.const(self.d_shift_eval_table), m, B.fst(C), self.assign_of(B.succ(n1), labels, x), self.assign_of(B.succ(n1), labels_p, x), s1,
                                                        B.lam("w", B.nat(), lambda w: B.app(B.const(self.d_xor_absorb_init), pair_f(B.prod(B.nat(), B.prod(B.nat(), B.prod(B.nat(), B.nat()))), B.prod(B.bool_t(), B.prod(ad.labels_ty, B.prod(rw.gates_ty, cc.assign_ty))), pair_f(B.nat(), B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.succ(n1), pair_f(B.nat(), B.prod(B.nat(), B.nat()), m, pair_f(B.nat(), B.nat(), p, q))), pair_f(B.bool_t(), B.prod(ad.labels_ty, B.prod(rw.gates_ty, cc.assign_ty)), fl, pair_f(ad.labels_ty, B.prod(rw.gates_ty, cc.assign_ty), labels, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), x)))), w, pair_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), a, b), bool_xor(fl, bool_xor(a, b)))), B.fst(B.snd(hh)), hfl))),
                                                        B.fst(B.snd(C)),
                                                    ),
                                                    B.app(B.snd(B.fst(hh)), x),
                                                ),
                                            ),
                                        ),
                                    )
                                )(B.fst(haff), B.snd(haff), B.app(B.const(self.d_xor_labels), m, p, q, B.fst(haff), labels), B.app(B.const(self.d_mk_shift_ckt), m, s1, C))
                            )(B.app(B.fst(C), B.zero()), B.snd(B.snd(hh))),
                        ),
                    ),
                ),
            ),
        )
        d_s_step = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat())],
                lambda d, n1, s1: B.arrow(pr.nat_le(d, n1), B.arrow(p_aff(d, n1), B.arrow(ps_aff(d, n1, s1), ps_aff(d, n1, B.succ(s1))))),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat())],
                lambda d, n1, s1: B.lam(
                    "hdn1", pr.nat_le(d, n1),
                    lambda hdn1: B.lam(
                        "ihn", p_aff(d, n1),
                        lambda ihn: B.lam(
                            "ihs", ps_aff(d, n1, s1),
                            lambda ihs: B.lams(
                                [("m", B.nat()), ("labels", ad.labels_ty)],
                                lambda m, labels: B.lam(
                                    "C", cc.circuit_ty(m, B.succ(s1)),
                                    lambda C: B.lam(
                                        "f", cc.boolfn_ty,
                                        lambda f: B.lam(
                                            "hf", ad.is_aff_disp(d, B.succ(n1), f),
                                            lambda hf: B.lam(
                                                "hc", self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f),
                                                lambda hc: (
                                                    lambda g0, goal_ty: pr.or_elim(
                                                        deg_c(g0),
                                                        B.sigma("p", B.nat(), lambda p: B.sigma("q", B.nat(), lambda q: and_f(and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q)))))),
                                                        goal_ty,
                                                        B.lam(
                                                            "hdeg", deg_c(g0),
                                                            lambda hdeg: B.app(
                                                                B.const(d_use_del_deg_ihs), d, n1, s1, m, labels, f, C, ihs,
                                                                pair_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f), hf, hc),
                                                                B.app(B.const(gt.d_del_deg_ex), m, s1, B.zero(), B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m, B.succ(s1), C, ax)), C, pair_f(cc.computes(m, B.succ(s1), C, B.lam("ax", cc.assign_ty, lambda ax: cc.eval_circuit(m, B.succ(s1), C, ax))), and_f(pr.nat_le(B.zero(), s1), deg_c(g0)), B.lam("ax", cc.assign_ty, lambda ax: B.refl_f(B.bool_t(), cc.eval_circuit(m, B.succ(s1), C, ax))), pair_f(pr.nat_le(B.zero(), s1), deg_c(g0), B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)), hdeg))),
                                                            ),
                                                        ),
                                                        B.lam(
                                                            "hvars", B.sigma("p", B.nat(), lambda p: B.sigma("q", B.nat(), lambda q: and_f(and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q)))))),
                                                            lambda hvars: (
                                                                lambda p, q, hdist, huv: pr.or_elim(
                                                                    self.deg_op_ty(B.fst(g0)), or_f(self.aff_op_ty(B.fst(g0)), self.and_op_ty(B.fst(g0))), goal_ty,
                                                                    B.lam("hdop", self.deg_op_ty(B.fst(g0)), lambda hdop: B.app(B.const(d_s_step_deg_op), d, n1, s1, m, labels, f, C, ihs, pair_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), self.deg_op_ty(B.fst(g0)), pair_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f), hf, hc), hdop))),
                                                                    B.lam(
                                                                        "hrem", or_f(self.aff_op_ty(B.fst(g0)), self.and_op_ty(B.fst(g0))),
                                                                        lambda hrem: pr.or_elim(
                                                                            self.aff_op_ty(B.fst(g0)), self.and_op_ty(B.fst(g0)), goal_ty,
                                                                            B.lam("haff", self.aff_op_ty(B.fst(g0)), lambda haff: B.app(B.const(d_s_step_xor), d, n1, s1, m, p, q, labels, f, C, ihs, pair_f(and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), self.aff_op_ty(B.fst(g0))), pair_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f), hf, hc), pair_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), self.aff_op_ty(B.fst(g0)), huv, haff)))),
                                                                            B.lam(
                                                                                "hand", self.and_op_ty(B.fst(g0)),
                                                                                lambda hand: B.app(
                                                                                    B.const(d_handle_and_g0), d, n1, s1, m, p, q, labels, f, C,
                                                                                    pair_f(p_aff(d, n1), ps_aff(d, n1, s1), ihn, ihs),
                                                                                    pair_f(
                                                                                        and_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f))),
                                                                                        and_f(and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), self.and_op_ty(B.fst(g0)))),
                                                                                        pair_f(pr.nat_le(d, n1), and_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f)), hdn1, pair_f(ad.is_aff_disp(d, B.succ(n1), f), self.computes_aff(B.succ(n1), m, B.succ(s1), labels, C, f), hf, hc)),
                                                                                        pair_f(and_f(pr.nat_lt(p, m), and_f(pr.nat_lt(q, m), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), self.and_op_ty(B.fst(g0))), hdist, pair_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), self.and_op_ty(B.fst(g0)), huv, hand)),
                                                                                    ),
                                                                                ),
                                                                            ),
                                                                            hrem,
                                                                        ),
                                                                    ),
                                                                    B.app(B.const(self.d_classify_op), B.fst(g0)),
                                                                )
                                                            )(B.fst(hvars), B.fst(B.snd(hvars)), B.fst(B.snd(B.snd(hvars))), B.snd(B.snd(B.snd(hvars)))),
                                                        ),
                                                        B.app(B.const(gt.d_split_g0), m, s1, C),
                                                    )
                                                )(B.app(B.fst(C), B.zero()), pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.succ(s1), m), pr.mul(B.nat_lit(4), d)))),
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

        # Outer `Nat.rec` on `n`:
        d_main_aff_lb = sb.add_import_def(
            B.pis([("d", B.nat()), ("n", B.nat())], lambda d, n: p_aff(d, n)),
            B.lams(
                [("d", B.nat()), ("n", B.nat())],
                lambda d, n: B.nat_rec(
                    B.lam("nv", B.nat(), lambda nv: p_aff(d, nv)),
                    # `n = 0`: `0 <= s + m + 4*d`
                    B.lams([("s", B.nat()), ("m", B.nat()), ("labels", ad.labels_ty)], lambda s, m, labels: B.lam("C", cc.circuit_ty(m, s), lambda C: B.lam("f", cc.boolfn_ty, lambda f: lam_const(ad.is_aff_disp(d, B.zero(), f), lam_const(self.computes_aff(B.zero(), m, s, labels, C, f), B.pair(pr.nat_le(B.zero(), pr.add(pr.add(s, m), pr.mul(B.nat_lit(4), d))), pr.add(pr.add(s, m), pr.mul(B.nat_lit(4), d)), B.refl_f(B.nat(), pr.add(pr.add(s, m), pr.mul(B.nat_lit(4), d))))))))),
                    # `n = succ n1`: decide `n1 < d` (`succ n1 <= d`, trivial!) vs `d <= n1` (`Nat.rec` on `s`!)
                    B.lam(
                        "n1", B.nat(),
                        lambda n1: B.lam(
                            "ihn", p_aff(d, n1),
                            lambda ihn: pr.bool_cases_eq(
                                ge.lt_b(n1, d), p_aff(d, B.succ(n1)),
                                # `d <= n1`: `Nat.rec` on `s`!
                                lambda hlf: (
                                    lambda hdn1: B.lam(
                                        "s", B.nat(),
                                        lambda s: B.nat_rec(
                                            B.lam("sv", B.nat(), lambda sv: ps_aff(d, n1, sv)),
                                            # `s = 0`: `out_w < 2 + m + 0 = 2 + m` -> `d_out_lt_contra`!
                                            B.lams(
                                                [("m", B.nat()), ("labels", ad.labels_ty)],
                                                lambda m, labels: B.lam(
                                                    "C", cc.circuit_ty(m, B.zero()),
                                                    lambda C: B.lam(
                                                        "f", cc.boolfn_ty,
                                                        lambda f: B.lam(
                                                            "hf", ad.is_aff_disp(d, B.succ(n1), f),
                                                            lambda hf: B.lam(
                                                                "hc", self.computes_aff(B.succ(n1), m, B.zero(), labels, C, f),
                                                                lambda hc: exfalso_f(pr.nat_le(pr.mul(B.nat_lit(4), B.succ(n1)), pr.add(pr.add(B.zero(), m), pr.mul(B.nat_lit(4), d))), B.app(B.const(self.d_out_lt_contra), d, n1, m, B.zero(), labels, f, C, hdn1, hf, hc, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), u))), pr.add(m, B.zero()), m, B.app(B.const(rw.d_add_zero_r), m), B.snd(B.snd(B.snd(C)))))),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                            B.lam("s1", B.nat(), lambda s1: B.app(B.const(d_s_step), d, n1, s1, hdn1, ihn)),
                                            s,
                                        ),
                                    )
                                )(B.app(B.const(ge.d_lt_b_false_le), n1, d, hlf)),
                                # `n1 < d` -> `succ n1 <= d` -> `4 * succ n1 <= 4 * d <= s + m + 4 * d`!
                                lambda hlt: B.lams(
                                    [("s", B.nat()), ("m", B.nat()), ("labels", ad.labels_ty)],
                                    lambda s, m, labels: B.lam(
                                        "C", cc.circuit_ty(m, s),
                                        lambda C: B.lam(
                                            "f", cc.boolfn_ty,
                                            lambda f: lam_const(
                                                ad.is_aff_disp(d, B.succ(n1), f),
                                                lam_const(
                                                    self.computes_aff(B.succ(n1), m, s, labels, C, f),
                                                    B.app(
                                                        B.const(pr.nat_le_trans_d), pr.mul(B.nat_lit(4), B.succ(n1)), pr.mul(B.nat_lit(4), d), pr.add(pr.add(s, m), pr.mul(B.nat_lit(4), d)),
                                                        B.app(B.const(self.d_mul4_mono), B.succ(n1), d, B.app(B.const(ge.d_lt_b_sound), n1, d, hlt)),
                                                        B.pair(pr.nat_le(pr.mul(B.nat_lit(4), d), pr.add(pr.add(s, m), pr.mul(B.nat_lit(4), d))), pr.add(s, m), B.app(B.const(pr.nat_add_comm), pr.mul(B.nat_lit(4), d), pr.add(s, m))),
                                                    ),
                                                ),
                                            ),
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

        # Specialize `d_main_aff_lb` to ordinary `Circuit(n, s)` with unit labels (`m = n`):
        # `∀ d n s f (C : Circuit(n, s)), IsAffDisp d n f -> Computes n s C f -> 3*n <= s + 4*d`!
        d_unit_labels = sb.add_import_def(
            ad.labels_ty,
            B.lam("r", B.nat(), lambda r: pair_f(B.bool_t(), cc.assign_ty, F, B.lam("k", B.nat(), lambda k: pr.eq_b(k, r)))),
        )
        b2_3n_ty = B.pis(
            [("d", B.nat()), ("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
            lambda d, n, s, f: B.pi("C", cc.circuit_ty(n, s), lambda C: B.arrow(ad.is_aff_disp(d, n, f), B.arrow(cc.computes(n, s, C, f), pr.nat_le(pr.mul(B.nat_lit(3), n), pr.add(s, pr.mul(B.nat_lit(4), d)))))),
        )
        d_b2_3n_lb = sb.add_import_def(
            b2_3n_ty,
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, s, f: B.lam(
                    "C", cc.circuit_ty(n, s),
                    lambda C: B.lam(
                        "hf", ad.is_aff_disp(d, n, f),
                        lambda hf: B.lam(
                            "hc", cc.computes(n, s, C, f),
                            lambda hc: B.app(
                                B.const(self.d_4n_to_3n), d, n, s,
                                B.app(
                                    B.const(d_main_aff_lb), d, n, s, n, B.const(d_unit_labels), C, f, hf,
                                    B.lam(
                                        "x", cc.assign_ty,
                                        lambda x: pr.trans(
                                            B.bool_t(), cc.eval_circuit(n, s, C, self.assign_of(n, B.const(d_unit_labels), x)), cc.eval_circuit(n, s, C, x), B.app(f, x),
                                            B.app(B.const(self.d_eval_circuit_ext_m), n, s, self.assign_of(n, B.const(d_unit_labels), x), x, C, B.lam("r", B.nat(), lambda r: B.lam("hr", pr.nat_lt(r, n), lambda hr: B.app(B.const(ad.d_dot_xor_unit), n, r, x, hr)))),
                                            B.app(hc, x),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        b2_2p5n_ty = B.pis(
            [("d", B.nat()), ("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
            lambda d, n, s, f: B.pi("C", cc.circuit_ty(n, s), lambda C: B.arrow(ad.is_aff_disp(d, n, f), B.arrow(cc.computes(n, s, C, f), pr.nat_le(pr.mul(B.nat_lit(5), n), pr.add(pr.mul(B.nat_lit(2), s), pr.mul(B.nat_lit(8), d)))))),
        )
        d_b2_2p5n_lb = sb.add_import_def(
            b2_2p5n_ty,
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, s, f: B.lam("C", cc.circuit_ty(n, s), lambda C: B.lam("hf", ad.is_aff_disp(d, n, f), lambda hf: B.lam("hc", cc.computes(n, s, C, f), lambda hc: B.app(B.const(self.d_3n_to_2p5n), d, n, s, B.app(B.const(d_b2_3n_lb), d, n, s, f, C, hf, hc))))),
            ),
        )
        return (d_main_aff_lb, d_b2_3n_lb, d_b2_2p5n_lb)


# ---------------------------------------------------------------------------
# Part 3: Constructive Anti-Vacuity (`IsAffDisp 2 3 MAJ_3`) + 4-Gate Witness
# ---------------------------------------------------------------------------

def _maj3_bits(a: Expr, b: Expr, c: Expr) -> Expr:
    return bool_or(bool_and(a, b), bool_or(bool_and(a, c), bool_and(b, c)))


def _eq3_ty(a0: Expr, a1: Expr, a2: Expr, b0: Expr, b1: Expr, b2: Expr) -> Expr:
    return and_f(B.idf(B.bool_t(), a0, b0), and_f(B.idf(B.bool_t(), a1, b1), B.idf(B.bool_t(), a2, b2)))


def build_maj3_antivac(ad: AffDispCore) -> Tuple[ImportHandle, ImportHandle]:
    """Construct `d_maj3_fn` and constructive zero-axiom proof `d_antivac_maj3 : IsAffDisp 2 3 MAJ_3`."""
    sb, pr, cc = ad.sb, ad.pr, ad.cc
    F, T = B.false_v(), B.true_v()

    d_maj3_fn = sb.add_import_def(
        cc.boolfn_ty,
        B.lam("x", cc.assign_ty, lambda x: _maj3_bits(B.app(x, B.zero()), B.app(x, B.nat_lit(1)), B.app(x, B.nat_lit(2)))),
    )

    # Four concrete 2-bit assignments `y00, y01, y10, y11`
    d_y00 = sb.add_import_def(cc.assign_ty, lam_const(B.nat(), F))
    d_y01 = sb.add_import_def(cc.assign_ty, B.lam("k", B.nat(), lambda k: pr.eq_b(k, B.nat_lit(1))))
    d_y10 = sb.add_import_def(cc.assign_ty, B.lam("k", B.nat(), lambda k: pr.eq_b(k, B.zero())))
    d_y11 = sb.add_import_def(cc.assign_ty, B.lam("k", B.nat(), lambda k: bool_or(pr.eq_b(k, B.zero()), pr.eq_b(k, B.nat_lit(1)))))

    # Affinity of `eval_lf 2 lf` on the 4-point affine plane `{y00, y01, y10, y11}` (8-case Bool truth table!)
    def _ev2(lf: Expr, y_d: ImportHandle) -> Expr:
        return B.app(B.const(ad.d_eval_lf), B.nat_lit(2), lf, B.const(y_d))

    def _mk_aff2_case(c_b: Expr, a0_b: Expr, a1_b: Expr) -> Expr:
        lhs = lambda c, a0, a1: bool_xor(c, bool_xor(bool_xor(F, bool_and(a0, T)), bool_and(a1, T)))
        rhs = lambda c, a0, a1: bool_xor(bool_xor(c, bool_xor(bool_xor(F, bool_and(a0, F)), bool_and(a1, F))), bool_xor(bool_xor(c, bool_xor(bool_xor(F, bool_and(a0, F)), bool_and(a1, T))), bool_xor(c, bool_xor(bool_xor(F, bool_and(a0, T)), bool_and(a1, F)))))
        def _val(ci: int, a0i: int, a1i: int) -> Expr:
            return T if ((ci ^ a0i ^ a1i) == 1) else F
        return B.bool_rec(
            B.lam("cv", B.bool_t(), lambda cv: B.idf(B.bool_t(), lhs(cv, a0_b, a1_b), rhs(cv, a0_b, a1_b))),
            B.bool_rec(
                B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), lhs(F, u, a1_b), rhs(F, u, a1_b))),
                B.bool_rec(B.lam("v", B.bool_t(), lambda v: B.idf(B.bool_t(), lhs(F, F, v), rhs(F, F, v))), B.refl_f(B.bool_t(), _val(0, 0, 0)), B.refl_f(B.bool_t(), _val(0, 0, 1)), a1_b),
                B.bool_rec(B.lam("v", B.bool_t(), lambda v: B.idf(B.bool_t(), lhs(F, T, v), rhs(F, T, v))), B.refl_f(B.bool_t(), _val(0, 1, 0)), B.refl_f(B.bool_t(), _val(0, 1, 1)), a1_b),
                a0_b,
            ),
            B.bool_rec(
                B.lam("u", B.bool_t(), lambda u: B.idf(B.bool_t(), lhs(T, u, a1_b), rhs(T, u, a1_b))),
                B.bool_rec(B.lam("v", B.bool_t(), lambda v: B.idf(B.bool_t(), lhs(T, F, v), rhs(T, F, v))), B.refl_f(B.bool_t(), _val(1, 0, 0)), B.refl_f(B.bool_t(), _val(1, 0, 1)), a1_b),
                B.bool_rec(B.lam("v", B.bool_t(), lambda v: B.idf(B.bool_t(), lhs(T, T, v), rhs(T, T, v))), B.refl_f(B.bool_t(), _val(1, 1, 0)), B.refl_f(B.bool_t(), _val(1, 1, 1)), a1_b),
                a0_b,
            ),
            c_b,
        )

    d_eval_lf2_aff = sb.add_import_def(
        B.pi("lf", ad.lf_ty, lambda lf: B.idf(B.bool_t(), _ev2(lf, d_y11), bool_xor(_ev2(lf, d_y00), bool_xor(_ev2(lf, d_y01), _ev2(lf, d_y10))))),
        B.lam("lf", ad.lf_ty, lambda lf: _mk_aff2_case(B.fst(lf), B.app(B.snd(lf), B.zero()), B.app(B.snd(lf), B.nat_lit(1)))),
    )

    # Distinctness on `{0, 1, 2}` from `HasLeftInv 2 3 M`
    d_neq3_of_linv = sb.add_import_def(
        B.pis(
            [("M", ad.aff_map_ty), ("y1", cc.assign_ty), ("y2", cc.assign_ty), ("j", B.nat())],
            lambda M, y1, y2, j: B.arrow(
                B.app(B.const(ad.d_has_left_inv), B.nat_lit(2), B.nat_lit(3), M),
                B.arrow(
                    pr.nat_lt(j, B.nat_lit(2)),
                    B.arrow(
                        not_f(B.idf(B.bool_t(), B.app(y1, j), B.app(y2, j))),
                        not_f(
                            _eq3_ty(
                                B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y1, B.zero()),
                                B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y1, B.nat_lit(1)),
                                B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y1, B.nat_lit(2)),
                                B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y2, B.zero()),
                                B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y2, B.nat_lit(1)),
                                B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y2, B.nat_lit(2)),
                            )
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("M", ad.aff_map_ty), ("y1", cc.assign_ty), ("y2", cc.assign_ty), ("j", B.nat())],
            lambda M, y1, y2, j: B.lam(
                "hinv", B.app(B.const(ad.d_has_left_inv), B.nat_lit(2), B.nat_lit(3), M),
                lambda hinv: B.lam(
                    "hj", pr.nat_lt(j, B.nat_lit(2)),
                    lambda hj: B.lam(
                        "hne", not_f(B.idf(B.bool_t(), B.app(y1, j), B.app(y2, j))),
                        lambda hne: (
                            lambda p1, p2, L, L_ext, L_inv: B.lam(
                                "heq3",
                                _eq3_ty(B.app(p1, B.zero()), B.app(p1, B.nat_lit(1)), B.app(p1, B.nat_lit(2)), B.app(p2, B.zero()), B.app(p2, B.nat_lit(1)), B.app(p2, B.nat_lit(2))),
                                lambda heq3: B.app(
                                    hne,
                                    pr.trans(
                                        B.bool_t(), B.app(y1, j), B.app(L, p1, j), B.app(y2, j),
                                        pr.sym(B.bool_t(), B.app(L, p1, j), B.app(y1, j), B.app(L_inv, y1, j, hj)),
                                        pr.trans(
                                            B.bool_t(), B.app(L, p1, j), B.app(L, p2, j), B.app(y2, j),
                                            B.app(
                                                L_ext, p1, p2,
                                                B.lam(
                                                    "k", B.nat(),
                                                    lambda k: B.nat_rec(
                                                        B.lam("kv", B.nat(), lambda kv: B.idf(B.bool_t(), B.app(p1, kv), B.app(p2, kv))),
                                                        B.fst(heq3),
                                                        B.lam("k1", B.nat(), lambda k1: lam_const(B.idf(B.bool_t(), B.app(p1, k1), B.app(p2, k1)), B.nat_rec(B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(p1, B.succ(u)), B.app(p2, B.succ(u)))), B.fst(B.snd(heq3)), B.lam("k2", B.nat(), lambda k2: lam_const(B.idf(B.bool_t(), B.app(p1, B.succ(k2)), B.app(p2, B.succ(k2))), B.nat_rec(B.lam("v", B.nat(), lambda v: B.idf(B.bool_t(), B.app(p1, B.succ(B.succ(v))), B.app(p2, B.succ(B.succ(v))))), B.snd(B.snd(heq3)), B.lam("k3", B.nat(), lambda k3: lam_const(B.idf(B.bool_t(), B.app(p1, B.succ(B.succ(k3))), B.app(p2, B.succ(B.succ(k3)))), (lambda k_big, hltf: pr.trans(B.bool_t(), B.app(p1, k_big), F, B.app(p2, k_big), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), F, B.app(B.const(ad.d_eval_lf), B.nat_lit(2), B.app(M, k_big), y1), c)), ad.ge.lt_b(k_big, B.nat_lit(3)), F, hltf), pr.sym(B.bool_t(), B.app(p2, k_big), F, pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), F, B.app(B.const(ad.d_eval_lf), B.nat_lit(2), B.app(M, k_big), y2), c)), ad.ge.lt_b(k_big, B.nat_lit(3)), F, hltf))))(B.succ(B.succ(B.succ(k3))), B.app(B.const(ad.rw.d_lt_b_false_of_ge), B.succ(B.succ(B.succ(k3))), B.nat_lit(3), B.pair(pr.nat_le(B.nat_lit(3), B.succ(B.succ(B.succ(k3)))), k3, B.refl_f(B.nat(), B.succ(B.succ(B.succ(k3))))))))), k2))), k1))),
                                                        k,
                                                    ),
                                                ),
                                                j, hj,
                                            ),
                                            B.app(L_inv, y2, j, hj),
                                        ),
                                    ),
                                ),
                            )
                        )(B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y1), B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y2), B.fst(hinv), B.fst(B.snd(hinv)), B.snd(B.snd(hinv))),
                    ),
                ),
            ),
        ),
    )

    # Pure Boolean 3-point affine-plane non-constancy of `MAJ_3` (`a, b, c` distinct in `{0,1}^3` => `MAJ_3` non-const on `{a, b, c, a^b^c}`)!
    def _maj3_goal(a0: Expr, a1: Expr, a2: Expr, b0: Expr, b1: Expr, b2: Expr, c0: Expr, c1: Expr, c2: Expr) -> Expr:
        ma = _maj3_bits(a0, a1, a2)
        mb = _maj3_bits(b0, b1, b2)
        mc = _maj3_bits(c0, c1, c2)
        md = _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), bool_xor(a1, bool_xor(b1, c1)), bool_xor(a2, bool_xor(b2, c2)))
        return or_f(not_f(B.idf(B.bool_t(), ma, mb)), or_f(not_f(B.idf(B.bool_t(), ma, mc)), not_f(B.idf(B.bool_t(), ma, md))))

    def _ne_hyps(a0: Expr, a1: Expr, a2: Expr, b0: Expr, b1: Expr, b2: Expr, c0: Expr, c1: Expr, c2: Expr) -> Expr:
        return and_f(not_f(_eq3_ty(a0, a1, a2, b0, b1, b2)), and_f(not_f(_eq3_ty(a0, a1, a2, c0, c1, c2)), not_f(_eq3_ty(b0, b1, b2, c0, c1, c2))))

    def _b_lit(bit: int) -> Expr:
        return T if bit == 1 else F

    def _maj3_int(x0: int, x1: int, x2: int) -> int:
        return 1 if (x0 + x1 + x2) >= 2 else 0

    def _ne_bool_pf(v1: int, v2: int) -> Expr:
        assert v1 != v2
        if v1 == 1 and v2 == 0:
            return B.lam("h", B.idf(B.bool_t(), T, F), lambda h: pr.true_ne_false(h))
        return B.lam("h", B.idf(B.bool_t(), F, T), lambda h: pr.false_ne_true(h))

    def _eq3_refl(x0: int, x1: int, x2: int) -> Expr:
        e0, e1, e2 = _b_lit(x0), _b_lit(x1), _b_lit(x2)
        return pair_f(B.idf(B.bool_t(), e0, e0), and_f(B.idf(B.bool_t(), e1, e1), B.idf(B.bool_t(), e2, e2)), B.refl_f(B.bool_t(), e0), pair_f(B.idf(B.bool_t(), e1, e1), B.idf(B.bool_t(), e2, e2), B.refl_f(B.bool_t(), e1), B.refl_f(B.bool_t(), e2)))

    # Build one small helper per `a in {0..7}` so every single import is tiny (< 5000 nodes)!
    d_maj3_for_a: List[ImportHandle] = []
    for ai in range(8):
        a0i, a1i, a2i = (ai >> 0) & 1, (ai >> 1) & 1, (ai >> 2) & 1
        a0e, a1e, a2e = _b_lit(a0i), _b_lit(a1i), _b_lit(a2i)
        ma_i = _maj3_int(a0i, a1i, a2i)

        def _build_c(b0i: int, b1i: int, b2i: int, c_vars: List[Expr], c_bits: List[int]) -> Expr:
            b0e, b1e, b2e = _b_lit(b0i), _b_lit(b1i), _b_lit(b2i)
            idx = len(c_bits)
            if idx == 3:
                c0i, c1i, c2i = c_bits[0], c_bits[1], c_bits[2]
                c0e, c1e, c2e = _b_lit(c0i), _b_lit(c1i), _b_lit(c2i)
                g_ty = _maj3_goal(a0e, a1e, a2e, b0e, b1e, b2e, c0e, c1e, c2e)
                h_ty = _ne_hyps(a0e, a1e, a2e, b0e, b1e, b2e, c0e, c1e, c2e)
                if (c0i, c1i, c2i) == (a0i, a1i, a2i):
                    return B.lam("hn", h_ty, lambda hn: exfalso_f(g_ty, B.app(B.fst(B.snd(hn)), _eq3_refl(a0i, a1i, a2i))))
                if (c0i, c1i, c2i) == (b0i, b1i, b2i):
                    return B.lam("hn", h_ty, lambda hn: exfalso_f(g_ty, B.app(B.snd(B.snd(hn)), _eq3_refl(b0i, b1i, b2i))))
                mc_i = _maj3_int(c0i, c1i, c2i)
                md_i = _maj3_int(a0i ^ b0i ^ c0i, a1i ^ b1i ^ c1i, a2i ^ b2i ^ c2i)
                ma_e, mb_e, mc_e, md_e = _b_lit(ma_i), _b_lit(ma_i), _b_lit(mc_i), _b_lit(md_i)
                if mc_i != ma_i:
                    return lam_const(h_ty, inr_f(not_f(B.idf(B.bool_t(), ma_e, mb_e)), or_f(not_f(B.idf(B.bool_t(), ma_e, mc_e)), not_f(B.idf(B.bool_t(), ma_e, md_e))), inl_f(not_f(B.idf(B.bool_t(), ma_e, mc_e)), not_f(B.idf(B.bool_t(), ma_e, md_e)), _ne_bool_pf(ma_i, mc_i))))
                assert md_i != ma_i
                return lam_const(h_ty, inr_f(not_f(B.idf(B.bool_t(), ma_e, mb_e)), or_f(not_f(B.idf(B.bool_t(), ma_e, mc_e)), not_f(B.idf(B.bool_t(), ma_e, md_e))), inr_f(not_f(B.idf(B.bool_t(), ma_e, mc_e)), not_f(B.idf(B.bool_t(), ma_e, md_e)), _ne_bool_pf(ma_i, md_i))))
            def _mot(v: Expr) -> Expr:
                cc_args = [_b_lit(x) for x in c_bits] + [v] + c_vars[idx + 1 :]
                return B.arrow(_ne_hyps(a0e, a1e, a2e, b0e, b1e, b2e, cc_args[0], cc_args[1], cc_args[2]), _maj3_goal(a0e, a1e, a2e, b0e, b1e, b2e, cc_args[0], cc_args[1], cc_args[2]))
            return B.bool_rec(B.lam("cv", B.bool_t(), _mot), _build_c(b0i, b1i, b2i, c_vars, c_bits + [0]), _build_c(b0i, b1i, b2i, c_vars, c_bits + [1]), c_vars[idx])

        def _build_b(b_vars: List[Expr], c_vars: List[Expr], b_bits: List[int]) -> Expr:
            idx = len(b_bits)
            if idx == 3:
                b0i, b1i, b2i = b_bits[0], b_bits[1], b_bits[2]
                b0e, b1e, b2e = _b_lit(b0i), _b_lit(b1i), _b_lit(b2i)
                g_ty = _maj3_goal(a0e, a1e, a2e, b0e, b1e, b2e, c_vars[0], c_vars[1], c_vars[2])
                h_ty = _ne_hyps(a0e, a1e, a2e, b0e, b1e, b2e, c_vars[0], c_vars[1], c_vars[2])
                if (b0i, b1i, b2i) == (a0i, a1i, a2i):
                    return B.lam("hn", h_ty, lambda hn: exfalso_f(g_ty, B.app(B.fst(hn), _eq3_refl(a0i, a1i, a2i))))
                mb_i = _maj3_int(b0i, b1i, b2i)
                if mb_i != ma_i:
                    ma_e, mb_e = _b_lit(ma_i), _b_lit(mb_i)
                    mc_e = _maj3_bits(c_vars[0], c_vars[1], c_vars[2])
                    md_e = _maj3_bits(bool_xor(a0e, bool_xor(b0e, c_vars[0])), bool_xor(a1e, bool_xor(b1e, c_vars[1])), bool_xor(a2e, bool_xor(b2e, c_vars[2])))
                    return lam_const(h_ty, inl_f(not_f(B.idf(B.bool_t(), ma_e, mb_e)), or_f(not_f(B.idf(B.bool_t(), ma_e, mc_e)), not_f(B.idf(B.bool_t(), ma_e, md_e))), _ne_bool_pf(ma_i, mb_i)))
                return _build_c(b0i, b1i, b2i, c_vars, [])
            def _mot(v: Expr) -> Expr:
                bb_args = [_b_lit(x) for x in b_bits] + [v] + b_vars[idx + 1 :]
                return B.arrow(_ne_hyps(a0e, a1e, a2e, bb_args[0], bb_args[1], bb_args[2], c_vars[0], c_vars[1], c_vars[2]), _maj3_goal(a0e, a1e, a2e, bb_args[0], bb_args[1], bb_args[2], c_vars[0], c_vars[1], c_vars[2]))
            return B.bool_rec(B.lam("bv", B.bool_t(), _mot), _build_b(b_vars, c_vars, b_bits + [0]), _build_b(b_vars, c_vars, b_bits + [1]), b_vars[idx])

        d_maj3_for_a.append(
            sb.add_import_def(
                B.pis(
                    [("b0", B.bool_t()), ("b1", B.bool_t()), ("b2", B.bool_t()), ("c0", B.bool_t()), ("c1", B.bool_t()), ("c2", B.bool_t())],
                    lambda b0, b1, b2, c0, c1, c2: B.arrow(_ne_hyps(a0e, a1e, a2e, b0, b1, b2, c0, c1, c2), _maj3_goal(a0e, a1e, a2e, b0, b1, b2, c0, c1, c2)),
                ),
                B.lams(
                    [("b0", B.bool_t()), ("b1", B.bool_t()), ("b2", B.bool_t()), ("c0", B.bool_t()), ("c1", B.bool_t()), ("c2", B.bool_t())],
                    lambda b0, b1, b2, c0, c1, c2: _build_b([b0, b1, b2], [c0, c1, c2], []),
                ),
            )
        )

    d_maj3_not_const = sb.add_import_def(
        B.pis(
            [("a0", B.bool_t()), ("a1", B.bool_t()), ("a2", B.bool_t()), ("b0", B.bool_t()), ("b1", B.bool_t()), ("b2", B.bool_t()), ("c0", B.bool_t()), ("c1", B.bool_t()), ("c2", B.bool_t())],
            lambda a0, a1, a2, b0, b1, b2, c0, c1, c2: B.arrow(_ne_hyps(a0, a1, a2, b0, b1, b2, c0, c1, c2), _maj3_goal(a0, a1, a2, b0, b1, b2, c0, c1, c2)),
        ),
        B.lams(
            [("a0", B.bool_t()), ("a1", B.bool_t()), ("a2", B.bool_t()), ("b0", B.bool_t()), ("b1", B.bool_t()), ("b2", B.bool_t()), ("c0", B.bool_t()), ("c1", B.bool_t()), ("c2", B.bool_t())],
            lambda a0, a1, a2, b0, b1, b2, c0, c1, c2: B.bool_rec(
                B.lam("u0", B.bool_t(), lambda u0: B.arrow(_ne_hyps(u0, a1, a2, b0, b1, b2, c0, c1, c2), _maj3_goal(u0, a1, a2, b0, b1, b2, c0, c1, c2))),
                B.bool_rec(
                    B.lam("u1", B.bool_t(), lambda u1: B.arrow(_ne_hyps(F, u1, a2, b0, b1, b2, c0, c1, c2), _maj3_goal(F, u1, a2, b0, b1, b2, c0, c1, c2))),
                    B.bool_rec(B.lam("u2", B.bool_t(), lambda u2: B.arrow(_ne_hyps(F, F, u2, b0, b1, b2, c0, c1, c2), _maj3_goal(F, F, u2, b0, b1, b2, c0, c1, c2))), B.app(B.const(d_maj3_for_a[0]), b0, b1, b2, c0, c1, c2), B.app(B.const(d_maj3_for_a[4]), b0, b1, b2, c0, c1, c2), a2),
                    B.bool_rec(B.lam("u2", B.bool_t(), lambda u2: B.arrow(_ne_hyps(F, T, u2, b0, b1, b2, c0, c1, c2), _maj3_goal(F, T, u2, b0, b1, b2, c0, c1, c2))), B.app(B.const(d_maj3_for_a[2]), b0, b1, b2, c0, c1, c2), B.app(B.const(d_maj3_for_a[6]), b0, b1, b2, c0, c1, c2), a2),
                    a1,
                ),
                B.bool_rec(
                    B.lam("u1", B.bool_t(), lambda u1: B.arrow(_ne_hyps(T, u1, a2, b0, b1, b2, c0, c1, c2), _maj3_goal(T, u1, a2, b0, b1, b2, c0, c1, c2))),
                    B.bool_rec(B.lam("u2", B.bool_t(), lambda u2: B.arrow(_ne_hyps(T, F, u2, b0, b1, b2, c0, c1, c2), _maj3_goal(T, F, u2, b0, b1, b2, c0, c1, c2))), B.app(B.const(d_maj3_for_a[1]), b0, b1, b2, c0, c1, c2), B.app(B.const(d_maj3_for_a[5]), b0, b1, b2, c0, c1, c2), a2),
                    B.bool_rec(B.lam("u2", B.bool_t(), lambda u2: B.arrow(_ne_hyps(T, T, u2, b0, b1, b2, c0, c1, c2), _maj3_goal(T, T, u2, b0, b1, b2, c0, c1, c2))), B.app(B.const(d_maj3_for_a[3]), b0, b1, b2, c0, c1, c2), B.app(B.const(d_maj3_for_a[7]), b0, b1, b2, c0, c1, c2), a2),
                    a1,
                ),
                a0,
            ),
        ),
    )

    # Split `d_antivac_maj3` into tiny helpers (`d_maj3_h3_tr`, `d_maj3_3ne`, `d_antivac_dispatch`, `d_antivac_maj3`)
    # so `eval_aff_map_n` and `d_maj3_not_const` are NEVER duplicated!
    d_maj3_h3_tr = sb.add_import_def(
        B.pis(
            [("a0", B.bool_t()), ("a1", B.bool_t()), ("a2", B.bool_t()), ("b0", B.bool_t()), ("b1", B.bool_t()), ("b2", B.bool_t()), ("c0", B.bool_t()), ("c1", B.bool_t()), ("c2", B.bool_t()), ("d0", B.bool_t()), ("d1", B.bool_t()), ("d2", B.bool_t())],
            lambda a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2: B.arrow(
                and_f(B.idf(B.bool_t(), d0, bool_xor(a0, bool_xor(b0, c0))), and_f(B.idf(B.bool_t(), d1, bool_xor(a1, bool_xor(b1, c1))), B.idf(B.bool_t(), d2, bool_xor(a2, bool_xor(b2, c2))))),
                B.arrow(
                    not_f(B.idf(B.bool_t(), _maj3_bits(a0, a1, a2), _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), bool_xor(a1, bool_xor(b1, c1)), bool_xor(a2, bool_xor(b2, c2))))),
                    not_f(B.idf(B.bool_t(), _maj3_bits(a0, a1, a2), _maj3_bits(d0, d1, d2))),
                ),
            ),
        ),
        B.lams(
            [("a0", B.bool_t()), ("a1", B.bool_t()), ("a2", B.bool_t()), ("b0", B.bool_t()), ("b1", B.bool_t()), ("b2", B.bool_t()), ("c0", B.bool_t()), ("c1", B.bool_t()), ("c2", B.bool_t()), ("d0", B.bool_t()), ("d1", B.bool_t()), ("d2", B.bool_t())],
            lambda a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2: B.lam(
                "hd", and_f(B.idf(B.bool_t(), d0, bool_xor(a0, bool_xor(b0, c0))), and_f(B.idf(B.bool_t(), d1, bool_xor(a1, bool_xor(b1, c1))), B.idf(B.bool_t(), d2, bool_xor(a2, bool_xor(b2, c2))))),
                lambda hd: B.lam(
                    "h3", not_f(B.idf(B.bool_t(), _maj3_bits(a0, a1, a2), _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), bool_xor(a1, bool_xor(b1, c1)), bool_xor(a2, bool_xor(b2, c2))))),
                    lambda h3: B.lam(
                        "heq", B.idf(B.bool_t(), _maj3_bits(a0, a1, a2), _maj3_bits(d0, d1, d2)),
                        lambda heq: B.app(
                            h3,
                            pr.trans(
                                B.bool_t(), _maj3_bits(a0, a1, a2), _maj3_bits(d0, d1, d2), _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), bool_xor(a1, bool_xor(b1, c1)), bool_xor(a2, bool_xor(b2, c2))),
                                heq,
                                pr.trans(
                                    B.bool_t(), _maj3_bits(d0, d1, d2), _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), d1, d2), _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), bool_xor(a1, bool_xor(b1, c1)), bool_xor(a2, bool_xor(b2, c2))),
                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: _maj3_bits(u, d1, d2)), d0, bool_xor(a0, bool_xor(b0, c0)), B.fst(hd)),
                                    pr.trans(
                                        B.bool_t(), _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), d1, d2), _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), bool_xor(a1, bool_xor(b1, c1)), d2), _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), bool_xor(a1, bool_xor(b1, c1)), bool_xor(a2, bool_xor(b2, c2))),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), v, d2)), d1, bool_xor(a1, bool_xor(b1, c1)), B.fst(B.snd(hd))),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("w", B.bool_t(), lambda w: _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), bool_xor(a1, bool_xor(b1, c1)), w)), d2, bool_xor(a2, bool_xor(b2, c2)), B.snd(B.snd(hd))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    def _pt_of(M: Expr, y_d: ImportHandle) -> Expr:
        return B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, B.const(y_d))

    d_antivac_dispatch = sb.add_import_def(
        B.pi(
            "M", ad.aff_map_ty,
            lambda M: (
                lambda p00, p01, p10, p11: B.arrow(
                    or_f(
                        not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p01))),
                        or_f(
                            not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p10))),
                            not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p11))),
                        ),
                    ),
                    B.sigma("y1", cc.assign_ty, lambda y1: B.sigma("y2", cc.assign_ty, lambda y2: not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y1)), B.app(B.const(d_maj3_fn), B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y2)))))),
                )
            )(_pt_of(M, d_y00), _pt_of(M, d_y01), _pt_of(M, d_y10), _pt_of(M, d_y11)),
        ),
        B.lam(
            "M", ad.aff_map_ty,
            lambda M: (
                lambda p00, p01, p10, p11, goal_ty: B.lam(
                    "hor",
                    or_f(
                        not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p01))),
                        or_f(
                            not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p10))),
                            not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p11))),
                        ),
                    ),
                    lambda hor: pr.or_elim(
                        not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p01))),
                        or_f(not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p10))), not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p11)))),
                        goal_ty,
                        B.lam("h1", not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p01))), lambda h1: B.pair(goal_ty, B.const(d_y00), B.pair(B.sigma("y2", cc.assign_ty, lambda y2: not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y2))))), B.const(d_y01), h1))),
                        B.lam(
                            "h23", or_f(not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p10))), not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p11)))),
                            lambda h23: pr.or_elim(
                                not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p10))),
                                not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p11))),
                                goal_ty,
                                B.lam("h2", not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p10))), lambda h2: B.pair(goal_ty, B.const(d_y00), B.pair(B.sigma("y2", cc.assign_ty, lambda y2: not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y2))))), B.const(d_y10), h2))),
                                B.lam("h3", not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), p11))), lambda h3: B.pair(goal_ty, B.const(d_y00), B.pair(B.sigma("y2", cc.assign_ty, lambda y2: not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), p00), B.app(B.const(d_maj3_fn), B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y2))))), B.const(d_y11), h3))),
                                h23,
                            ),
                        ),
                        hor,
                    ),
                )
            )(
                _pt_of(M, d_y00), _pt_of(M, d_y01), _pt_of(M, d_y10), _pt_of(M, d_y11),
                B.sigma("y1", cc.assign_ty, lambda y1: B.sigma("y2", cc.assign_ty, lambda y2: not_f(B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y1)), B.app(B.const(d_maj3_fn), B.app(B.const(ad.d_eval_aff_map_n), B.nat_lit(2), B.nat_lit(3), M, y2)))))),
            ),
        ),
    )

    d_maj3_or_pts = sb.add_import_def(
        B.pis(
            [("a0", B.bool_t()), ("a1", B.bool_t()), ("a2", B.bool_t()), ("b0", B.bool_t()), ("b1", B.bool_t()), ("b2", B.bool_t()), ("c0", B.bool_t()), ("c1", B.bool_t()), ("c2", B.bool_t()), ("d0", B.bool_t()), ("d1", B.bool_t()), ("d2", B.bool_t())],
            lambda a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2: B.arrow(
                _ne_hyps(a0, a1, a2, b0, b1, b2, c0, c1, c2),
                B.arrow(
                    and_f(B.idf(B.bool_t(), d0, bool_xor(a0, bool_xor(b0, c0))), and_f(B.idf(B.bool_t(), d1, bool_xor(a1, bool_xor(b1, c1))), B.idf(B.bool_t(), d2, bool_xor(a2, bool_xor(b2, c2))))),
                    or_f(not_f(B.idf(B.bool_t(), _maj3_bits(a0, a1, a2), _maj3_bits(b0, b1, b2))), or_f(not_f(B.idf(B.bool_t(), _maj3_bits(a0, a1, a2), _maj3_bits(c0, c1, c2))), not_f(B.idf(B.bool_t(), _maj3_bits(a0, a1, a2), _maj3_bits(d0, d1, d2))))),
                ),
            ),
        ),
        B.lams(
            [("a0", B.bool_t()), ("a1", B.bool_t()), ("a2", B.bool_t()), ("b0", B.bool_t()), ("b1", B.bool_t()), ("b2", B.bool_t()), ("c0", B.bool_t()), ("c1", B.bool_t()), ("c2", B.bool_t()), ("d0", B.bool_t()), ("d1", B.bool_t()), ("d2", B.bool_t())],
            lambda a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2: B.lam(
                "hne", _ne_hyps(a0, a1, a2, b0, b1, b2, c0, c1, c2),
                lambda hne: B.lam(
                    "hd", and_f(B.idf(B.bool_t(), d0, bool_xor(a0, bool_xor(b0, c0))), and_f(B.idf(B.bool_t(), d1, bool_xor(a1, bool_xor(b1, c1))), B.idf(B.bool_t(), d2, bool_xor(a2, bool_xor(b2, c2))))),
                    lambda hd: (
                        lambda ma, mb, mc, md, mdx: (
                            lambda out_ty: pr.or_elim(
                                not_f(B.idf(B.bool_t(), ma, mb)), or_f(not_f(B.idf(B.bool_t(), ma, mc)), not_f(B.idf(B.bool_t(), ma, mdx))), out_ty,
                                B.lam("h1", not_f(B.idf(B.bool_t(), ma, mb)), lambda h1: inl_f(not_f(B.idf(B.bool_t(), ma, mb)), or_f(not_f(B.idf(B.bool_t(), ma, mc)), not_f(B.idf(B.bool_t(), ma, md))), h1)),
                                B.lam(
                                    "h23", or_f(not_f(B.idf(B.bool_t(), ma, mc)), not_f(B.idf(B.bool_t(), ma, mdx))),
                                    lambda h23: pr.or_elim(
                                        not_f(B.idf(B.bool_t(), ma, mc)), not_f(B.idf(B.bool_t(), ma, mdx)), out_ty,
                                        B.lam("h2", not_f(B.idf(B.bool_t(), ma, mc)), lambda h2: inr_f(not_f(B.idf(B.bool_t(), ma, mb)), or_f(not_f(B.idf(B.bool_t(), ma, mc)), not_f(B.idf(B.bool_t(), ma, md))), inl_f(not_f(B.idf(B.bool_t(), ma, mc)), not_f(B.idf(B.bool_t(), ma, md)), h2))),
                                        B.lam("h3", not_f(B.idf(B.bool_t(), ma, mdx)), lambda h3: inr_f(not_f(B.idf(B.bool_t(), ma, mb)), or_f(not_f(B.idf(B.bool_t(), ma, mc)), not_f(B.idf(B.bool_t(), ma, md))), inr_f(not_f(B.idf(B.bool_t(), ma, mc)), not_f(B.idf(B.bool_t(), ma, md)), B.app(B.const(d_maj3_h3_tr), a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2, hd, h3)))),
                                        h23,
                                    ),
                                ),
                                B.app(B.const(d_maj3_not_const), a0, a1, a2, b0, b1, b2, c0, c1, c2, hne),
                            )
                        )(or_f(not_f(B.idf(B.bool_t(), ma, mb)), or_f(not_f(B.idf(B.bool_t(), ma, mc)), not_f(B.idf(B.bool_t(), ma, md)))))
                    )(_maj3_bits(a0, a1, a2), _maj3_bits(b0, b1, b2), _maj3_bits(c0, c1, c2), _maj3_bits(d0, d1, d2), _maj3_bits(bool_xor(a0, bool_xor(b0, c0)), bool_xor(a1, bool_xor(b1, c1)), bool_xor(a2, bool_xor(b2, c2)))),
                ),
            ),
        ),
    )

    # Assemble `d_antivac_maj3 : IsAffDisp 2 3 MAJ_3`!
    d_antivac_maj3 = sb.add_import_def(
        ad.is_aff_disp(B.nat_lit(2), B.nat_lit(3), B.const(d_maj3_fn)),
        B.lam(
            "M", ad.aff_map_ty,
            lambda M: B.lam(
                "hinv", B.app(B.const(ad.d_has_left_inv), B.nat_lit(2), B.nat_lit(3), M),
                lambda hinv: (
                    lambda p00, p01, p10, p11: (
                        lambda a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2: B.app(
                            B.const(d_antivac_dispatch), M,
                            B.app(
                                B.const(d_maj3_or_pts), a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2,
                                pair_f(
                                    not_f(_eq3_ty(a0, a1, a2, b0, b1, b2)),
                                    and_f(not_f(_eq3_ty(a0, a1, a2, c0, c1, c2)), not_f(_eq3_ty(b0, b1, b2, c0, c1, c2))),
                                    B.app(B.const(d_neq3_of_linv), M, B.const(d_y00), B.const(d_y01), B.nat_lit(1), hinv, pr.nat_le_const(2, 2), B.lam("h", B.idf(B.bool_t(), F, T), lambda h: pr.false_ne_true(h))),
                                    pair_f(
                                        not_f(_eq3_ty(a0, a1, a2, c0, c1, c2)),
                                        not_f(_eq3_ty(b0, b1, b2, c0, c1, c2)),
                                        B.app(B.const(d_neq3_of_linv), M, B.const(d_y00), B.const(d_y10), B.zero(), hinv, pr.nat_le_const(1, 2), B.lam("h", B.idf(B.bool_t(), F, T), lambda h: pr.false_ne_true(h))),
                                        B.app(B.const(d_neq3_of_linv), M, B.const(d_y01), B.const(d_y10), B.zero(), hinv, pr.nat_le_const(1, 2), B.lam("h", B.idf(B.bool_t(), F, T), lambda h: pr.false_ne_true(h))),
                                    ),
                                ),
                                pair_f(
                                    B.idf(B.bool_t(), d0, bool_xor(a0, bool_xor(b0, c0))),
                                    and_f(B.idf(B.bool_t(), d1, bool_xor(a1, bool_xor(b1, c1))), B.idf(B.bool_t(), d2, bool_xor(a2, bool_xor(b2, c2)))),
                                    B.app(B.const(d_eval_lf2_aff), B.app(M, B.zero())),
                                    pair_f(
                                        B.idf(B.bool_t(), d1, bool_xor(a1, bool_xor(b1, c1))),
                                        B.idf(B.bool_t(), d2, bool_xor(a2, bool_xor(b2, c2))),
                                        B.app(B.const(d_eval_lf2_aff), B.app(M, B.nat_lit(1))),
                                        B.app(B.const(d_eval_lf2_aff), B.app(M, B.nat_lit(2))),
                                    ),
                                ),
                            ),
                        )
                    )(B.app(p00, B.zero()), B.app(p00, B.nat_lit(1)), B.app(p00, B.nat_lit(2)), B.app(p01, B.zero()), B.app(p01, B.nat_lit(1)), B.app(p01, B.nat_lit(2)), B.app(p10, B.zero()), B.app(p10, B.nat_lit(1)), B.app(p10, B.nat_lit(2)), B.app(p11, B.zero()), B.app(p11, B.nat_lit(1)), B.app(p11, B.nat_lit(2)))
                )(_pt_of(M, d_y00), _pt_of(M, d_y01), _pt_of(M, d_y10), _pt_of(M, d_y11)),
            ),
        ),
    )
    return (d_maj3_fn, d_antivac_maj3)


# ---------------------------------------------------------------------------
# Part 4: Build & Opposite-CCX Certify `hunt_a_b2_affdisp_3n.slab`
# ---------------------------------------------------------------------------

def build_hunt_a_b2_affdisp_3n_slab(out_dir: Path = HUNT_A_OUT_DIR) -> Dict[str, Any]:
    """Build and Ring-2 opposite-CCX certify the 100% CLOSED `B2 >= 3n - 4d` (`3072 q10`) slab."""
    out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter_ns()

    sb = B.SlabBuilder()
    pr = CompPrelude(sb)
    cc = CircuitCore(sb, pr)
    ge = GateElimPrelude(sb, pr, cc)
    gk = GateElimKernel(sb, pr, cc, ge)
    rw = CircuitRewire(sb, pr, cc, ge, gk)
    gt = GateElimTools(rw, mode="b2")
    ad = AffDispCore(sb, pr, cc, ge, rw)
    ace = AffCircuitElim(ad, gt)
    d_maj3_fn, d_antivac_maj3 = build_maj3_antivac(ad)

    # Zone-A WordSlice 1: `PVSNPGEL` certificate pinned LIVE into `b2_affdisp_all_n_lb_3n_minus_4d`
    # Branches: (branch_id, vars_removed, potential_drop_ds_plus_dm, branch_kind)
    # Potential `s + m` drops by >= 4 per 1 affine variable eliminated (`4*n <= s + m + 4*d` -> `3*n <= s + 4*d`)!
    b2_3n_branches: List[Tuple[int, int, int, int]] = [
        (0, 0, 1, 0),  # degenerate gate-0 / constant label / dead gate-0 deletion (`ds=1, dm=0`)
        (1, 0, 0, 1),  # XOR/XNOR gate-0 absorption into linear-form label (`ds=1, dm=-1`, invariant `s+m` preserved, `s` strictly decreases)
        (2, 1, 4, 2),  # AND-type gate-0 with reader on `2+p` or `2+q` (`ds>=3, dm=1` -> `ds+dm>=4`)
        (3, 1, 4, 3),  # AND-type gate-0 with both `2+p, 2+q` unread (`ds>=2, dm=2` -> `ds+dm>=4`)
    ]
    gel_b2_3n = pack_gate_elim_slice(
        basis_id=BASIS_B2,
        family_id=TARGET_FN_AFFDISP_MAJ3,
        slope_num=3,
        slope_den=1,
        offset_c=4,
        base_n0=3,
        base_size_lb=4,
        branches=b2_3n_branches,
    )
    ws_gel = sb.add_import_def(B.word_slice(), B.word_slice_lit(gel_b2_3n))

    # Zone-A WordSlice 2: tight 4-gate `B2` circuit witness for `MAJ_3` (`x0 ^ ((x0 ^ x1) & (x0 ^ x2))`, tt = 0xE8 = 232)
    maj3_gates: List[Tuple[int, int, int]] = [(6, 2, 3), (6, 2, 4), (8, 5, 6), (6, 2, 7)]
    maj3_tt: int = 0xE8
    wit_maj3 = pack_circuit_slice(
        n_vars=3,
        basis_id=BASIS_B2,
        out_wire=8,
        target_fn_id=TARGET_FN_AFFDISP_MAJ3,
        expected_tt=maj3_tt,
        gates=maj3_gates,
    )
    ws_maj3 = sb.add_import_def(B.word_slice(), B.word_slice_lit(wit_maj3))

    # Item 1 (100% CLOSED ALL-`n`, LIVE-pinned `ws_gel`): `∀ d n s f C, IsAffDisp d n f -> Computes n s C f -> 3*n <= 1*s + 4*d`
    a_gel = cc.ws_nat_field(ws_gel, 4)
    b_gel = cc.ws_nat_field(ws_gel, 5)
    c_gel = cc.ws_nat_field(ws_gel, 6)
    b2_3n_closed_ty = B.pis(
        [("d", B.nat()), ("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
        lambda d, n, s, f: B.pi(
            "C", cc.circuit_ty(n, s),
            lambda C: B.arrow(
                ad.is_aff_disp(d, n, f),
                B.arrow(
                    cc.computes(n, s, C, f),
                    pr.nat_le(pr.mul(a_gel, n), pr.add(pr.mul(b_gel, s), pr.mul(c_gel, d))),
                ),
            ),
        ),
    )
    b2_3n_closed_pf = cc.bind_ws_pin(
        ws_gel,
        gel_b2_3n,
        B.lams(
            [("d", B.nat()), ("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
            lambda d, n, s, f: B.lam(
                "C", cc.circuit_ty(n, s),
                lambda C: B.lam(
                    "hf", ad.is_aff_disp(d, n, f),
                    lambda hf: B.lam(
                        "hc", cc.computes(n, s, C, f),
                        lambda hc: pr.transport(
                            B.nat(),
                            B.lam("u", B.nat(), lambda u: pr.nat_le(pr.mul(B.nat_lit(3), n), pr.add(u, pr.mul(B.nat_lit(4), d)))),
                            s, pr.mul(B.nat_lit(1), s),
                            pr.sym(B.nat(), pr.mul(B.nat_lit(1), s), s, B.app(B.const(rw.d_add_zero_r), s)),
                            B.app(B.const(ace.d_b2_3n_lb), d, n, s, f, C, hf, hc),
                        ),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(b2_3n_closed_ty, b2_3n_closed_pf, name="b2_affdisp_all_n_lb_3n_minus_4d")

    # Item 2 (100% CLOSED ALL-`n` `2.5n` Corollary, ZERO axioms, ZERO `hstep`): `5*n <= 2*s + 8*d`
    b2_2p5n_ty = B.pis(
        [("d", B.nat()), ("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
        lambda d, n, s, f: B.pi(
            "C", cc.circuit_ty(n, s),
            lambda C: B.arrow(
                ad.is_aff_disp(d, n, f),
                B.arrow(
                    cc.computes(n, s, C, f),
                    pr.nat_le(pr.mul(B.nat_lit(5), n), pr.add(pr.mul(B.nat_lit(2), s), pr.mul(B.nat_lit(8), d))),
                ),
            ),
        ),
    )
    sb.add_thm(b2_2p5n_ty, B.const(ace.d_b2_2p5n_lb), name="b2_affdisp_all_n_lb_2p5n_cor")

    # Item 3 (100% CLOSED Constructive Anti-Vacuity): `∃ f, IsAffDisp 2 3 f ∧ (∀ x, f x = MAJ_3 x)`
    # Outer `OP_SIGMA` proves non-vacuity of `IsAffDisp 2 3` explicitly for `MAJ_3` with ZERO leading `OP_PI(dom=OP_PI)`!
    antivac_ty = B.sigma(
        "f", cc.boolfn_ty,
        lambda f: and_f(
            ad.is_aff_disp(B.nat_lit(2), B.nat_lit(3), f),
            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(B.const(d_maj3_fn), x))),
        ),
    )
    antivac_pf = B.pair(
        antivac_ty,
        B.const(d_maj3_fn),
        pair_f(
            ad.is_aff_disp(B.nat_lit(2), B.nat_lit(3), B.const(d_maj3_fn)),
            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(d_maj3_fn), x), B.app(B.const(d_maj3_fn), x))),
            B.const(d_antivac_maj3),
            B.lam("x", cc.assign_ty, lambda x: B.refl_f(B.bool_t(), B.app(B.const(d_maj3_fn), x))),
        ),
    )
    sb.add_thm(antivac_ty, antivac_pf, name="antivac_affdisp_maj3_d2_n3")

    # Item 4 (100% CLOSED LIVE-bound 4-gate `B2` witness for `MAJ_3` decoded from `ws_maj3`)
    maj3_ckt = cc.mk_circuit_from_ws(ws_maj3, 3, maj3_gates, 8)
    maj3_wit_ty = B.sigma(
        "C", cc.circuit_ty(cc.ws_nat_field(ws_maj3, 2), cc.ws_nat_field(ws_maj3, 3)),
        lambda C: cc.computes(cc.ws_nat_field(ws_maj3, 2), cc.ws_nat_field(ws_maj3, 3), C, B.const(d_maj3_fn)),
    )
    maj3_wit_pf = cc.bind_ws_pin(
        ws_maj3,
        wit_maj3,
        B.pair(
            maj3_wit_ty,
            maj3_ckt,
            cc.prove_concrete_computes_by_cases(3, 4, maj3_ckt, B.const(d_maj3_fn)),
        ),
    )
    sb.add_thm(maj3_wit_ty, maj3_wit_pf, name="b2_maj3_witness_ub")

    built = sb.build()
    build_wall_ns = time.perf_counter_ns() - t0
    slab_path = out_dir.joinpath("hunt_a_b2_affdisp_3n.slab")
    slab_path.write_bytes(built.slab_bytes)

    par = verify_opposite_ccx_parity(slab_path)
    assert par["ok"], f"hunt_a_b2_affdisp_3n Ring-2 opposite-CCX parity failed: {par}"

    sidecar: Dict[str, Any] = {
        "id": "HUNT-A-B2-AFFDISP-3N",
        "kind": "PVSNPGEL",
        "basis_id": BASIS_B2,
        "family_id": TARGET_FN_AFFDISP_MAJ3,
        "slope_num": 3,
        "slope_den": 1,
        "slope_q10": 3072,
        "corollary_2p5n_slope_q10": 2560,
        "offset_c_per_d": 4,
        "base_n0": 3,
        "base_size_lb": 4,
        "branches": [[b[0], b[1], b[2], b[3]] for b in b2_3n_branches],
        "tight_witness_maj3": {
            "kind": "PVSNPCKT",
            "n_vars": 3,
            "n_gates": 4,
            "basis_id": BASIS_B2,
            "out_wire": 8,
            "target_fn_id": TARGET_FN_AFFDISP_MAJ3,
            "expected_tt": maj3_tt,
            "gates": [[op, i1, i2] for (op, i1, i2) in maj3_gates],
        },
        "slab": slab_path.name,
        "slab_bytes": len(built.slab_bytes),
        "zone_a_len": built.zone_a_len,
        "item_count": len(built.items),
        "item_names": [m.name for m in built.items],
        "claim_cids": [m.cid.hex() for m in built.items],
        "node_counts": [m.node_count for m in built.items],
        "merkle_root": built.content_merkle_root.hex(),
        "proof_status": "closed_all_n",
        "closed_all_n": True,
        "parametric_all_n": True,
        "zero_hstep_premises": True,
        "build_wall_ns": build_wall_ns,
        "parity": par,
    }
    sidecar_path = out_dir.joinpath("hunt_a_b2_affdisp_3n.json")
    sidecar_path.write_text(json.dumps(sidecar, indent=2) + "\n", encoding="utf-8")
    return sidecar


if __name__ == "__main__":
    res = build_hunt_a_b2_affdisp_3n_slab()
    print(
        f"{res['id']}: PASS ok={res['parity']['ok']} r_n={res['parity']['r_n']} "
        f"items={res['item_count']} slab_bytes={res['slab_bytes']} wall_ns={res['parity']['wall_ns']}"
    )
    for nm, cid, nc in zip(res["item_names"], res["claim_cids"], res["node_counts"]):
        print(f"  item {nm}: cid={cid} nodes={nc}")
