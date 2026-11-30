r"""Closed All-`n` Constructive Gate-Elimination `hstep` Discharges in Pure Module A.

Discharges `gk.hstep_ty` constructively (ZERO undischarged `hstep` premises, `axiom_mask = 0x0000`,
`caps = 0`, ZERO `SilVM-0` inside any `Spec`, strictly zero floats) for:
  1. `MON Th_2^n >= 2n - 3` (`build_hstep_mon_th2`, `slope_q10 = 2048`, `n0 = 3`, `gt.mode == "mon"`);
  2. `B2 MOD_{3, r}^n >= 2n - 3` (`build_hstep_b2_mod3`, `slope_q10 = 2048`, `n0 = 3`, `gt.mode == "b2"`);
  3. `U2 PARITY_n >= 3n - 3` (`build_hstep_u2_par`, `slope_q10 = 3072`, `n0 = 3`, `gt.mode == "u2"`).

All proofs build strictly on `CircuitRewire` + `GateElimTools` from `units/complexity/rung2_classical.py`,
using lazy `KIND_DEF` predicates and continuation `KIND_DEF`s (ZERO `B.app(B.lam(...), def_call)` redexes
so `CLO_LAM_COD` never re-infers bodies over unfolded `Val`s).
"""

from __future__ import annotations

from typing import Tuple

from units import builder_v3 as B
from units.builder_v3 import Expr, ImportHandle
from units.complexity.circuit_mod_a import (
    and_f,
    bool_if,
    bool_not,
    bool_xor,
    exfalso_f,
    inl_f,
    inr_f,
    lam_const,
    not_f,
    or_f,
    pair_f,
)
from units.complexity.rung2_classical import GateElimTools


# ---------------------------------------------------------------------------
# Shared Pure Module-A Helper Lemmas (Lazy KIND_DEFs, Zero Redex Blowup)
# ---------------------------------------------------------------------------

class _ClosedHelpers:
    """Shared tiny arithmetic, lazy predicates, assignment-agreement, and top-gate helpers."""

    def __init__(self, gt: GateElimTools) -> None:
        self.gt = gt
        self.rw = gt.rw
        self.sb = gt.sb
        self.pr = gt.pr
        self.cc = gt.cc
        self.ge = gt.ge
        self.gk = gt.gk
        pr, cc, rw = self.pr, self.cc, self.rw

        self.diff_only = lambda v, x, y: B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, v)), B.idf(B.bool_t(), B.app(x, k), B.app(y, k))))
        self.ess_var = lambda f, v: B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(self.diff_only(v, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y))))))
        self.ne12 = lambda w, w1, w2: and_f(not_f(B.idf(B.nat(), w, w1)), not_f(B.idf(B.nat(), w, w2)))

        # Lazy KIND_DEF predicates (definitionally equal to GateElimTools types!)
        self.d_geom3 = self.sb.add_import_def(
            B.pis([("n", B.nat()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())], lambda *_a: B.sort_f(0)),
            B.lams(
                [("n", B.nat()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())],
                lambda n, i, j, m: and_f(
                    and_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), pr.nat_lt(m, n))),
                    and_f(not_f(B.idf(B.nat(), i, j)), and_f(not_f(B.idf(B.nat(), i, m)), not_f(B.idf(B.nat(), j, m)))),
                ),
            ),
        )
        self.geom3 = lambda n, i, j, m: B.app(B.const(self.d_geom3), n, i, j, m)

        self.d_third_sig = self.sb.add_import_def(
            B.pis([("n", B.nat()), ("i", B.nat()), ("j", B.nat())], lambda *_a: B.sort_f(0)),
            B.lams(
                [("n", B.nat()), ("i", B.nat()), ("j", B.nat())],
                lambda n, i, j: B.sigma("m", B.nat(), lambda m: and_f(pr.nat_lt(m, n), and_f(not_f(B.idf(B.nat(), m, i)), not_f(B.idf(B.nat(), m, j))))),
            ),
        )
        self.third_sig = lambda n, i, j: B.app(B.const(self.d_third_sig), n, i, j)

        self.d_no_read1 = self.sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("hi", B.nat()), ("w1", B.nat())], lambda *_a: B.sort_f(0)),
            B.lams(
                [("gates", rw.gates_ty), ("hi", B.nat()), ("w1", B.nat())],
                lambda gates, hi, w1: B.pi(
                    "g", B.nat(),
                    lambda g: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, hi)),
                        and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, g))), w1)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, g))), w1))),
                    ),
                ),
            ),
        )
        self.no_read1 = lambda gates, hi, w1: B.app(B.const(self.d_no_read1), gates, hi, w1)

        self.d_no_read2 = self.sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("hi", B.nat()), ("w1", B.nat()), ("w2", B.nat())], lambda *_a: B.sort_f(0)),
            B.lams(
                [("gates", rw.gates_ty), ("hi", B.nat()), ("w1", B.nat()), ("w2", B.nat())],
                lambda gates, hi, w1, w2: B.pi(
                    "g", B.nat(),
                    lambda g: B.arrow(
                        and_f(pr.nat_lt(B.zero(), g), pr.nat_lt(g, hi)),
                        and_f(self.ne12(B.fst(B.snd(B.app(gates, g))), w1, w2), self.ne12(B.snd(B.snd(B.app(gates, g))), w1, w2)),
                    ),
                ),
            ),
        )
        self.no_read2 = lambda gates, hi, w1, w2: B.app(B.const(self.d_no_read2), gates, hi, w1, w2)

        self.d_deg_c = self.sb.add_import_def(
            B.arrow(cc.gate_ty, B.sort_f(0)),
            B.lam("gt", cc.gate_ty, lambda g: or_f(pr.nat_lt(B.fst(B.snd(g)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g)), B.snd(B.snd(g)))))),
        )
        self.deg_c = lambda g: B.app(B.const(self.d_deg_c), g)

        self.d_reads_w = self.sb.add_import_def(
            B.arrow(cc.gate_ty, B.arrow(B.nat(), B.sort_f(0))),
            B.lams([("gt", cc.gate_ty), ("tw", B.nat())], lambda g, tw: or_f(B.idf(B.nat(), B.fst(B.snd(g)), tw), B.idf(B.nat(), B.snd(B.snd(g)), tw))),
        )
        self.reads_w = lambda g, tw: B.app(B.const(self.d_reads_w), g, tw)

        self.d_has_reader1 = self.sb.add_import_def(
            B.pis([("gates", rw.gates_ty), ("hi", B.nat()), ("tw", B.nat())], lambda *_a: B.sort_f(0)),
            B.lams(
                [("gates", rw.gates_ty), ("hi", B.nat()), ("tw", B.nat())],
                lambda gates, hi, tw: B.sigma("k", B.nat(), lambda k: and_f(and_f(pr.nat_le(B.nat_lit(1), k), pr.nat_lt(k, hi)), self.reads_w(B.app(gates, k), tw))),
            ),
        )
        self.has_reader1 = lambda gates, hi, tw: B.app(B.const(self.d_has_reader1), gates, hi, tw)

        self.d_g0_vars = self.sb.add_import_def(
            B.pis([("g0", cc.gate_ty), ("i", B.nat()), ("j", B.nat())], lambda *_a: B.sort_f(0)),
            B.lams([("g0", cc.gate_ty), ("i", B.nat()), ("j", B.nat())], lambda g0, i, j: and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), i)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), j)))),
        )
        self.g0_vars = lambda g0, i, j: B.app(B.const(self.d_g0_vars), g0, i, j)

        # 1. `n1 + 1 = succ n1`
        self.d_add1_r = self.sb.add_import_def(
            B.pi("n", B.nat(), lambda n: B.idf(B.nat(), pr.add(n, B.nat_lit(1)), B.succ(n))),
            B.lam("n", B.nat(), lambda n: pr.trans(B.nat(), pr.add(n, B.nat_lit(1)), B.succ(pr.add(n, B.zero())), B.succ(n), B.app(B.const(rw.d_add_succ_r), n, B.zero()), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)))),
        )
        # 2. `s2 + 2 <= succ (succ s2)`
        self.d_add2_le = self.sb.add_import_def(
            B.pi("s", B.nat(), lambda s: pr.nat_le(pr.add(s, B.nat_lit(2)), B.succ(B.succ(s)))),
            B.lam(
                "s", B.nat(),
                lambda s: pr.transport(
                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.succ(B.succ(s)))),
                    B.succ(B.succ(s)), pr.add(s, B.nat_lit(2)),
                    pr.sym(B.nat(), pr.add(s, B.nat_lit(2)), B.succ(B.succ(s)), pr.trans(B.nat(), pr.add(s, B.nat_lit(2)), B.succ(pr.add(s, B.nat_lit(1))), B.succ(B.succ(s)), B.app(B.const(rw.d_add_succ_r), s, B.nat_lit(1)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(s, B.nat_lit(1)), B.succ(s), B.app(B.const(self.d_add1_r), s)))),
                    B.app(B.const(pr.nat_le_refl_d), B.succ(B.succ(s))),
                ),
            ),
        )
        # 3. `s3 + 3 <= succ (succ (succ s3))`
        self.d_add3_le = self.sb.add_import_def(
            B.pi("s", B.nat(), lambda s: pr.nat_le(pr.add(s, B.nat_lit(3)), B.succ(B.succ(B.succ(s))))),
            B.lam(
                "s", B.nat(),
                lambda s: pr.transport(
                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.succ(B.succ(B.succ(s))))),
                    B.succ(B.succ(B.succ(s))), pr.add(s, B.nat_lit(3)),
                    pr.sym(B.nat(), pr.add(s, B.nat_lit(3)), B.succ(B.succ(B.succ(s))), pr.trans(B.nat(), pr.add(s, B.nat_lit(3)), B.succ(pr.add(s, B.nat_lit(2))), B.succ(B.succ(B.succ(s))), B.app(B.const(rw.d_add_succ_r), s, B.nat_lit(2)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(s, B.nat_lit(2)), B.succ(B.succ(s)), pr.trans(B.nat(), pr.add(s, B.nat_lit(2)), B.succ(pr.add(s, B.nat_lit(1))), B.succ(B.succ(s)), B.app(B.const(rw.d_add_succ_r), s, B.nat_lit(1)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(s, B.nat_lit(1)), B.succ(s), B.app(B.const(self.d_add1_r), s)))))),
                    B.app(B.const(pr.nat_le_refl_d), B.succ(B.succ(B.succ(s)))),
                ),
            ),
        )
        # 4. `assign3` agreement off `{i}`
        self.d_a3_off_i = self.sb.add_import_def(
            B.pis(
                [("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("b1", B.bool_t()), ("b2", B.bool_t()), ("bj", B.bool_t()), ("bm", B.bool_t())],
                lambda i, j, m, b1, b2, bj, bm: self.diff_only(i, B.app(B.const(gt.d_assign3), i, j, m, b1, bj, bm), B.app(B.const(gt.d_assign3), i, j, m, b2, bj, bm)),
            ),
            B.lams(
                [("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("b1", B.bool_t()), ("b2", B.bool_t()), ("bj", B.bool_t()), ("bm", B.bool_t()), ("k", B.nat())],
                lambda i, j, m, b1, b2, bj, bm, k: B.lam(
                    "hne", not_f(B.idf(B.nat(), k, i)),
                    lambda hne: (
                        lambda rest, hki: pr.trans(
                            B.bool_t(),
                            bool_if(B.bool_t(), rest, b1, pr.eq_b(k, i)),
                            rest,
                            bool_if(B.bool_t(), rest, b2, pr.eq_b(k, i)),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), rest, b1, c)), pr.eq_b(k, i), B.false_v(), hki),
                            pr.sym(B.bool_t(), bool_if(B.bool_t(), rest, b2, pr.eq_b(k, i)), rest, pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), rest, b2, c)), pr.eq_b(k, i), B.false_v(), hki)),
                        )
                    )(bool_if(B.bool_t(), bool_if(B.bool_t(), B.false_v(), bm, pr.eq_b(k, m)), bj, pr.eq_b(k, j)), B.app(B.const(rw.d_eq_b_false_of_ne), k, i, hne)),
                ),
            ),
        )
        # 5. `assign3` agreement off `{i, j}`
        self.d_a3_off_ij = self.sb.add_import_def(
            B.pis(
                [("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("b1i", B.bool_t()), ("b1j", B.bool_t()), ("b2i", B.bool_t()), ("b2j", B.bool_t()), ("bm", B.bool_t())],
                lambda i, j, m, b1i, b1j, b2i, b2j, bm: B.pi("k", B.nat(), lambda k: B.arrow(self.ne12(k, i, j), B.idf(B.bool_t(), B.app(B.const(gt.d_assign3), i, j, m, b1i, b1j, bm, k), B.app(B.const(gt.d_assign3), i, j, m, b2i, b2j, bm, k)))),
            ),
            B.lams(
                [("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("b1i", B.bool_t()), ("b1j", B.bool_t()), ("b2i", B.bool_t()), ("b2j", B.bool_t()), ("bm", B.bool_t()), ("k", B.nat())],
                lambda i, j, m, b1i, b1j, b2i, b2j, bm, k: B.lam(
                    "hne", self.ne12(k, i, j),
                    lambda hne: (
                        lambda tail, hki, hkj: (
                            lambda to_tail: pr.trans(
                                B.bool_t(),
                                B.app(B.const(gt.d_assign3), i, j, m, b1i, b1j, bm, k),
                                tail,
                                B.app(B.const(gt.d_assign3), i, j, m, b2i, b2j, bm, k),
                                to_tail(b1i, b1j),
                                pr.sym(B.bool_t(), B.app(B.const(gt.d_assign3), i, j, m, b2i, b2j, bm, k), tail, to_tail(b2i, b2j)),
                            )
                        )(lambda bi, bj: pr.trans(B.bool_t(), bool_if(B.bool_t(), bool_if(B.bool_t(), tail, bj, pr.eq_b(k, j)), bi, pr.eq_b(k, i)), bool_if(B.bool_t(), tail, bj, pr.eq_b(k, j)), tail, pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), tail, bj, pr.eq_b(k, j)), bi, c)), pr.eq_b(k, i), B.false_v(), hki), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), tail, bj, c)), pr.eq_b(k, j), B.false_v(), hkj)))
                    )(bool_if(B.bool_t(), B.false_v(), bm, pr.eq_b(k, m)), B.app(B.const(rw.d_eq_b_false_of_ne), k, i, B.fst(hne)), B.app(B.const(rw.d_eq_b_false_of_ne), k, j, B.snd(hne))),
                ),
            ),
        )
        # 6. `d_g0_eval_eq` (curried)
        self.d_g0_eval_eq = self.sb.add_import_def(
            B.pis(
                [("g0", cc.gate_ty), ("i", B.nat()), ("j", B.nat()), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                lambda g0, i, j, x1, x2, a1, b1, a2, b2: B.arrow(
                    self.g0_vars(g0, i, j),
                    B.arrow(
                        and_f(B.idf(B.bool_t(), B.app(x1, i), a1), B.idf(B.bool_t(), B.app(x1, j), b1)),
                        B.arrow(
                            and_f(B.idf(B.bool_t(), B.app(x2, i), a2), B.idf(B.bool_t(), B.app(x2, j), b2)),
                            B.arrow(
                                B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), a1, b1), B.app(B.const(cc.eval_b2), B.fst(g0), a2, b2)),
                                B.idf(
                                    B.bool_t(),
                                    B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x1, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x1, B.snd(B.snd(g0)))),
                                    B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0)))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("g0", cc.gate_ty), ("i", B.nat()), ("j", B.nat()), ("x1", cc.assign_ty), ("x2", cc.assign_ty), ("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                lambda g0, i, j, x1, x2, a1, b1, a2, b2: B.lam(
                    "huv", self.g0_vars(g0, i, j),
                    lambda huv: B.lam(
                        "h1", and_f(B.idf(B.bool_t(), B.app(x1, i), a1), B.idf(B.bool_t(), B.app(x1, j), b1)),
                        lambda h1: B.lam(
                            "h2", and_f(B.idf(B.bool_t(), B.app(x2, i), a2), B.idf(B.bool_t(), B.app(x2, j), b2)),
                            lambda h2: B.lam(
                                "hop", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), a1, b1), B.app(B.const(cc.eval_b2), B.fst(g0), a2, b2)),
                                lambda hop: (
                                    lambda op, u0, v0, hu, hv: (
                                        lambda eval_side: pr.trans(
                                            B.bool_t(),
                                            B.app(B.const(cc.eval_b2), op, B.app(B.const(cc.eval_init_d), x1, u0), B.app(B.const(cc.eval_init_d), x1, v0)),
                                            B.app(B.const(cc.eval_b2), op, a2, b2),
                                            B.app(B.const(cc.eval_b2), op, B.app(B.const(cc.eval_init_d), x2, u0), B.app(B.const(cc.eval_init_d), x2, v0)),
                                            pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), op, B.app(B.const(cc.eval_init_d), x1, u0), B.app(B.const(cc.eval_init_d), x1, v0)), B.app(B.const(cc.eval_b2), op, a1, b1), B.app(B.const(cc.eval_b2), op, a2, b2), eval_side(x1, a1, b1, B.fst(h1), B.snd(h1)), hop),
                                            pr.sym(B.bool_t(), B.app(B.const(cc.eval_b2), op, B.app(B.const(cc.eval_init_d), x2, u0), B.app(B.const(cc.eval_init_d), x2, v0)), B.app(B.const(cc.eval_b2), op, a2, b2), eval_side(x2, a2, b2, B.fst(h2), B.snd(h2))),
                                        )
                                    )(lambda xv, av, bv, ha, hb: pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), op, B.app(B.const(cc.eval_init_d), xv, u0), B.app(B.const(cc.eval_init_d), xv, v0)), B.app(B.const(cc.eval_b2), op, av, B.app(B.const(cc.eval_init_d), xv, v0)), B.app(B.const(cc.eval_b2), op, av, bv), pr.cong(B.bool_t(), B.bool_t(), B.lam("p", B.bool_t(), lambda p: B.app(B.const(cc.eval_b2), op, p, B.app(B.const(cc.eval_init_d), xv, v0))), B.app(B.const(cc.eval_init_d), xv, u0), av, pr.trans(B.bool_t(), B.app(B.const(cc.eval_init_d), xv, u0), B.app(xv, i), av, pr.cong(B.nat(), B.bool_t(), B.lam("w", B.nat(), lambda w: B.app(B.const(cc.eval_init_d), xv, w)), u0, pr.add(B.nat_lit(2), i), hu), ha)), pr.cong(B.bool_t(), B.bool_t(), B.lam("q", B.bool_t(), lambda q: B.app(B.const(cc.eval_b2), op, av, q)), B.app(B.const(cc.eval_init_d), xv, v0), bv, pr.trans(B.bool_t(), B.app(B.const(cc.eval_init_d), xv, v0), B.app(xv, j), bv, pr.cong(B.nat(), B.bool_t(), B.lam("w", B.nat(), lambda w: B.app(B.const(cc.eval_init_d), xv, w)), v0, pr.add(B.nat_lit(2), j), hv), hb))))
                                )(B.fst(g0), B.fst(B.snd(g0)), B.snd(B.snd(g0)), B.fst(huv), B.snd(huv)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # 7. Constant inequalities `0..2`
        self.ne_01 = B.lam("h", B.idf(B.nat(), B.zero(), B.nat_lit(1)), lambda h: B.app(B.const(pr.nat_zero_ne_succ), B.zero(), h))
        self.ne_02 = B.lam("h", B.idf(B.nat(), B.zero(), B.nat_lit(2)), lambda h: B.app(B.const(pr.nat_zero_ne_succ), B.nat_lit(1), h))
        self.ne_12 = B.lam("h", B.idf(B.nat(), B.nat_lit(1), B.nat_lit(2)), lambda h: B.app(B.const(pr.nat_zero_ne_succ), B.zero(), B.app(B.const(pr.nat_succ_inj), B.zero(), B.nat_lit(1), h)))
        self.ne_10 = B.lam("h", B.idf(B.nat(), B.nat_lit(1), B.zero()), lambda h: B.app(B.const(pr.nat_zero_ne_succ), B.zero(), pr.sym(B.nat(), B.nat_lit(1), B.zero(), h)))
        self.ne_20 = B.lam("h", B.idf(B.nat(), B.nat_lit(2), B.zero()), lambda h: B.app(B.const(pr.nat_zero_ne_succ), B.nat_lit(1), pr.sym(B.nat(), B.nat_lit(2), B.zero(), h)))
        self.ne_21 = B.lam("h", B.idf(B.nat(), B.nat_lit(2), B.nat_lit(1)), lambda h: B.app(B.const(pr.nat_zero_ne_succ), B.zero(), pr.sym(B.nat(), B.nat_lit(1), B.zero(), B.app(B.const(pr.nat_succ_inj), B.nat_lit(1), B.zero(), h))))

        # 8. Convert `no_read1 w1` + `no_read1 w2` -> `no_read2 w1 w2`
        self.d_nr1_to_nr2 = self.sb.add_import_def(
            B.pis(
                [("gates", rw.gates_ty), ("hi", B.nat()), ("w1", B.nat()), ("w2", B.nat())],
                lambda gates, hi, w1, w2: B.arrow(self.no_read1(gates, hi, w1), B.arrow(self.no_read1(gates, hi, w2), self.no_read2(gates, hi, w1, w2))),
            ),
            B.lams(
                [("gates", rw.gates_ty), ("hi", B.nat()), ("w1", B.nat()), ("w2", B.nat())],
                lambda gates, hi, w1, w2: B.lam(
                    "h1", self.no_read1(gates, hi, w1),
                    lambda h1: B.lam(
                        "h2", self.no_read1(gates, hi, w2),
                        lambda h2: B.lam(
                            "g", B.nat(),
                            lambda g: B.lam(
                                "hg", and_f(pr.nat_lt(B.zero(), g), pr.nat_lt(g, hi)),
                                lambda hg: (
                                    lambda u, v, p1, p2: pair_f(
                                        self.ne12(u, w1, w2), self.ne12(v, w1, w2),
                                        pair_f(not_f(B.idf(B.nat(), u, w1)), not_f(B.idf(B.nat(), u, w2)), B.fst(p1), B.fst(p2)),
                                        pair_f(not_f(B.idf(B.nat(), v, w1)), not_f(B.idf(B.nat(), v, w2)), B.snd(p1), B.snd(p2)),
                                    )
                                )(B.fst(B.snd(B.app(gates, g))), B.snd(B.snd(B.app(gates, g))), B.app(h1, g, hg), B.app(h2, g, hg)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # 9. `th2_of_wt` & `mod3_of_wt`
        self.ge2_fn = B.lam("w", B.nat(), lambda w: B.nat_rec(lam_const(B.nat(), B.bool_t()), B.false_v(), B.lam("w1", B.nat(), lambda w1: lam_const(B.bool_t(), B.nat_rec(lam_const(B.nat(), B.bool_t()), B.false_v(), lam_const(B.nat(), lam_const(B.bool_t(), B.true_v())), w1))), w))
        self.d_th2_of_wt = self.sb.add_import_def(
            B.pis([("n", B.nat()), ("x", cc.assign_ty), ("w", B.nat())], lambda n, x, w: B.arrow(B.idf(B.nat(), B.app(B.const(cc.hamming_wt_d), n, x), w), B.idf(B.bool_t(), B.app(B.const(cc.th2_fn_d), n, x), B.app(self.ge2_fn, w)))),
            B.lams([("n", B.nat()), ("x", cc.assign_ty), ("w", B.nat())], lambda n, x, w: B.lam("h", B.idf(B.nat(), B.app(B.const(cc.hamming_wt_d), n, x), w), lambda h: pr.cong(B.nat(), B.bool_t(), self.ge2_fn, B.app(B.const(cc.hamming_wt_d), n, x), w, h))),
        )
        self.d_mod3_of_wt = self.sb.add_import_def(
            B.pis([("n", B.nat()), ("r", B.nat()), ("x", cc.assign_ty), ("w", B.nat()), ("rem", B.nat())], lambda n, r, x, w, rem: B.arrow(B.idf(B.nat(), B.app(B.const(cc.hamming_wt_d), n, x), w), B.arrow(B.idf(B.nat(), pr.mod3(r), rem), B.idf(B.bool_t(), B.app(B.const(cc.mod3_fn_d), n, r, x), pr.eq_b(pr.mod3(w), rem))))),
            B.lams(
                [("n", B.nat()), ("r", B.nat()), ("x", cc.assign_ty), ("w", B.nat()), ("rem", B.nat())],
                lambda n, r, x, w, rem: B.lam(
                    "hw", B.idf(B.nat(), B.app(B.const(cc.hamming_wt_d), n, x), w),
                    lambda hw: B.lam(
                        "hr", B.idf(B.nat(), pr.mod3(r), rem),
                        lambda hr: pr.trans(
                            B.bool_t(),
                            B.app(B.const(cc.mod3_fn_d), n, r, x),
                            pr.eq_b(pr.mod3(w), pr.mod3(r)),
                            pr.eq_b(pr.mod3(w), rem),
                            pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: pr.eq_b(pr.mod3(u), pr.mod3(r))), B.app(B.const(cc.hamming_wt_d), n, x), w, hw),
                            pr.cong(B.nat(), B.bool_t(), B.lam("v", B.nat(), lambda v: pr.eq_b(pr.mod3(w), v)), pr.mod3(r), rem, hr),
                        ),
                    ),
                ),
            ),
        )
        # 10. `d_mk_geom3`: build `geom3 n i j m` cleanly!
        self.d_mk_geom3 = self.sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())],
                lambda n, i, j, m: B.arrow(
                    pr.nat_lt(i, n),
                    B.arrow(
                        pr.nat_lt(j, n),
                        B.arrow(
                            pr.nat_lt(m, n),
                            B.arrow(
                                not_f(B.idf(B.nat(), i, j)),
                                B.arrow(not_f(B.idf(B.nat(), m, i)), B.arrow(not_f(B.idf(B.nat(), m, j)), self.geom3(n, i, j, m))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())],
                lambda n, i, j, m: B.lam(
                    "hi", pr.nat_lt(i, n),
                    lambda hi: B.lam(
                        "hj", pr.nat_lt(j, n),
                        lambda hj: B.lam(
                            "hm", pr.nat_lt(m, n),
                            lambda hm: B.lam(
                                "hij", not_f(B.idf(B.nat(), i, j)),
                                lambda hij: B.lam(
                                    "hmi", not_f(B.idf(B.nat(), m, i)),
                                    lambda hmi: B.lam(
                                        "hmj", not_f(B.idf(B.nat(), m, j)),
                                        lambda hmj: pair_f(
                                            and_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), pr.nat_lt(m, n))),
                                            and_f(not_f(B.idf(B.nat(), i, j)), and_f(not_f(B.idf(B.nat(), i, m)), not_f(B.idf(B.nat(), j, m)))),
                                            pair_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), pr.nat_lt(m, n)), hi, pair_f(pr.nat_lt(j, n), pr.nat_lt(m, n), hj, hm)),
                                            pair_f(not_f(B.idf(B.nat(), i, j)), and_f(not_f(B.idf(B.nat(), i, m)), not_f(B.idf(B.nat(), j, m))), hij, pair_f(not_f(B.idf(B.nat(), i, m)), not_f(B.idf(B.nat(), j, m)), self.flip_ne(m, i, hmi), self.flip_ne(m, j, hmj))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # 11. `d_geom3_of_pm`: `third_sig n i j -> geom3 n i j (fst pm)` (tiny 4-line def!)
        self.d_geom3_of_pm = self.sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("i", B.nat()), ("j", B.nat())],
                lambda n, i, j: B.arrow(
                    pr.nat_lt(i, n),
                    B.arrow(pr.nat_lt(j, n), B.arrow(not_f(B.idf(B.nat(), i, j)), B.pi("pm", self.third_sig(n, i, j), lambda pm: self.geom3(n, i, j, B.fst(pm))))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("i", B.nat()), ("j", B.nat())],
                lambda n, i, j: B.lam(
                    "hi", pr.nat_lt(i, n),
                    lambda hi: B.lam(
                        "hj", pr.nat_lt(j, n),
                        lambda hj: B.lam(
                            "hij", not_f(B.idf(B.nat(), i, j)),
                            lambda hij: B.lam(
                                "pm", self.third_sig(n, i, j),
                                lambda pm: B.app(B.const(self.d_mk_geom3), n, i, j, B.fst(pm), hi, hj, B.fst(B.snd(pm)), hij, B.fst(B.snd(B.snd(pm))), B.snd(B.snd(B.snd(pm)))),
                            ),
                        ),
                    ),
                ),
            ),
        )

    def flip_ne(self, a: Expr, b: Expr, hab: Expr) -> Expr:
        return B.lam("h", B.idf(B.nat(), b, a), lambda h: B.app(hab, self.pr.sym(B.nat(), b, a, h)))


# ---------------------------------------------------------------------------
# 1. Closed All-`n` Discharge for Monotone `Th_2^n >= 2n - 3` (`MON`, `a=2, b=1, c=3, n0=3`)
# ---------------------------------------------------------------------------

def build_hstep_mon_th2(gt: GateElimTools, fam_th2: ImportHandle) -> ImportHandle:
    """Constructively prove `gk.hstep_ty(fam_th2, basis_mon_d, 2, 1, 3, 3)` with ZERO axioms!"""
    assert gt.mode == "mon", f"build_hstep_mon_th2 requires mode='mon', got {gt.mode}"
    H = _ClosedHelpers(gt)
    sb, pr, cc, ge, gk, rw = gt.sb, gt.pr, gt.cc, gt.ge, gt.gk, gt.rw
    F, T = B.false_v(), B.true_v()

    goal_r = lambda n, s: pr.nat_le(pr.mul(B.nat_lit(2), n), pr.add(pr.mul(B.nat_lit(1), s), B.nat_lit(3)))
    d_step_ty = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(B.nat(), B.sort_f(0))),
        B.lams([("n", B.nat()), ("s", B.nat())], lambda n, s: gk.step_cps(B.const(fam_th2), B.const(cc.basis_mon_d), B.nat_lit(2), B.nat_lit(1), n, s, goal_r(n, s))),
    )
    step_ty = lambda n, s: B.app(B.const(d_step_ty), n, s)
    kl_ty = lambda n, s: B.pis([("s1", B.nat()), ("f1", cc.boolfn_ty)], lambda s1, f1: B.pi("C1", cc.circuit_ty(n, s1), lambda C1: B.arrow(pr.nat_lt(s1, s), B.arrow(B.app(B.const(fam_th2), n, f1), B.arrow(cc.in_basis(n, s1, B.const(cc.basis_mon_d), C1), B.arrow(cc.computes(n, s1, C1, f1), goal_r(n, s)))))))
    kr_ty = lambda n, s: B.pis([("n1", B.nat()), ("dv", B.nat()), ("dg", B.nat()), ("s1", B.nat()), ("f1", cc.boolfn_ty)], lambda n1, dv, dg, s1, f1: B.pi("C1", cc.circuit_ty(n1, s1), lambda C1: B.arrow(pr.nat_lt(n1, n), B.arrow(B.idf(B.nat(), pr.add(n1, dv), n), B.arrow(pr.nat_le(pr.add(s1, dg), s), B.arrow(pr.nat_le(pr.mul(B.nat_lit(2), dv), pr.mul(B.nat_lit(1), dg)), B.arrow(B.app(B.const(fam_th2), n1, f1), B.arrow(cc.in_basis(n1, s1, B.const(cc.basis_mon_d), C1), B.arrow(cc.computes(n1, s1, C1, f1), goal_r(n, s))))))))))

    # A. Refute `s = 0` for `th2 n` whenever `3 <= n`!
    d_th2_refute_s0 = sb.add_import_def(
        B.pi("n", B.nat(), lambda n: B.pi("C", cc.circuit_ty(n, B.zero()), lambda C: B.arrow(pr.nat_le(B.nat_lit(3), n), B.arrow(cc.computes(n, B.zero(), C, B.app(B.const(cc.th2_fn_d), n)), B.empty())))),
        B.lam(
            "n", B.nat(),
            lambda n: B.lam(
                "C", cc.circuit_ty(n, B.zero()),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), n),
                    lambda hn3: B.lam(
                        "hc", cc.computes(n, B.zero(), C, B.app(B.const(cc.th2_fn_d), n)),
                        lambda hc: (
                            lambda h0, h1, h2: (
                                lambda hh012, hh102, f_th2: (
                                    lambda a01, a11, b01, b11: (
                                        lambda he0, he1: B.app(B.const(gk.d_size0_not_2essential), n, f_th2, B.zero(), B.nat_lit(1), C, H.ne_01, he0, he1, hc)
                                    )(
                                        B.pair(
                                            H.ess_var(f_th2, B.zero()), a01,
                                            B.pair(
                                                B.sigma("y", cc.assign_ty, lambda y: and_f(H.diff_only(B.zero(), a01, y), not_f(B.idf(B.bool_t(), B.app(f_th2, a01), B.app(f_th2, y))))),
                                                a11,
                                                pair_f(
                                                    H.diff_only(B.zero(), a01, a11), not_f(B.idf(B.bool_t(), B.app(f_th2, a01), B.app(f_th2, a11))),
                                                    B.app(B.const(H.d_a3_off_i), B.zero(), B.nat_lit(1), B.nat_lit(2), F, T, T, F),
                                                    B.lam("heq", B.idf(B.bool_t(), B.app(f_th2, a01), B.app(f_th2, a11)), lambda heq: pr.false_ne_true(pr.trans(B.bool_t(), F, B.app(f_th2, a01), T, pr.sym(B.bool_t(), B.app(f_th2, a01), F, B.app(B.const(H.d_th2_of_wt), n, a01, B.nat_lit(1), B.app(B.const(gt.d_wt_assign3), n, B.zero(), B.nat_lit(1), B.nat_lit(2), F, T, F, hh012))), pr.trans(B.bool_t(), B.app(f_th2, a01), B.app(f_th2, a11), T, heq, B.app(B.const(H.d_th2_of_wt), n, a11, B.nat_lit(2), B.app(B.const(gt.d_wt_assign3), n, B.zero(), B.nat_lit(1), B.nat_lit(2), T, T, F, hh012)))))),
                                                ),
                                            ),
                                        ),
                                        B.pair(
                                            H.ess_var(f_th2, B.nat_lit(1)), b01,
                                            B.pair(
                                                B.sigma("y", cc.assign_ty, lambda y: and_f(H.diff_only(B.nat_lit(1), b01, y), not_f(B.idf(B.bool_t(), B.app(f_th2, b01), B.app(f_th2, y))))),
                                                b11,
                                                pair_f(
                                                    H.diff_only(B.nat_lit(1), b01, b11), not_f(B.idf(B.bool_t(), B.app(f_th2, b01), B.app(f_th2, b11))),
                                                    B.app(B.const(H.d_a3_off_i), B.nat_lit(1), B.zero(), B.nat_lit(2), F, T, T, F),
                                                    B.lam("heq", B.idf(B.bool_t(), B.app(f_th2, b01), B.app(f_th2, b11)), lambda heq: pr.false_ne_true(pr.trans(B.bool_t(), F, B.app(f_th2, b01), T, pr.sym(B.bool_t(), B.app(f_th2, b01), F, B.app(B.const(H.d_th2_of_wt), n, b01, B.nat_lit(1), B.app(B.const(gt.d_wt_assign3), n, B.nat_lit(1), B.zero(), B.nat_lit(2), F, T, F, hh102))), pr.trans(B.bool_t(), B.app(f_th2, b01), B.app(f_th2, b11), T, heq, B.app(B.const(H.d_th2_of_wt), n, b11, B.nat_lit(2), B.app(B.const(gt.d_wt_assign3), n, B.nat_lit(1), B.zero(), B.nat_lit(2), T, T, F, hh102)))))),
                                                ),
                                            ),
                                        ),
                                    )
                                )(
                                    B.app(B.const(gt.d_assign3), B.zero(), B.nat_lit(1), B.nat_lit(2), F, T, F),
                                    B.app(B.const(gt.d_assign3), B.zero(), B.nat_lit(1), B.nat_lit(2), T, T, F),
                                    B.app(B.const(gt.d_assign3), B.nat_lit(1), B.zero(), B.nat_lit(2), F, T, F),
                                    B.app(B.const(gt.d_assign3), B.nat_lit(1), B.zero(), B.nat_lit(2), T, T, F),
                                )
                            )(
                                B.app(B.const(H.d_mk_geom3), n, B.zero(), B.nat_lit(1), B.nat_lit(2), h0, h1, h2, H.ne_01, H.ne_20, H.ne_21),
                                B.app(B.const(H.d_mk_geom3), n, B.nat_lit(1), B.zero(), B.nat_lit(2), h1, h0, h2, H.ne_10, H.ne_21, H.ne_20),
                                B.app(B.const(cc.th2_fn_d), n),
                            )
                        )(
                            B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.nat_lit(3), n, pr.nat_le_const(1, 3), hn3),
                            B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), B.nat_lit(3), n, pr.nat_le_const(2, 3), hn3),
                            hn3,
                        ),
                    ),
                ),
            ),
        ),
    )

    # A2. Refute `out_w < 2 + n` via continuation KIND_DEF (ZERO `B.app(B.lam, d_out_lt_to_s0)`!)
    d_th2_refute_p0 = sb.add_import_def(
        B.pi("n", B.nat(), lambda n: B.arrow(pr.nat_le(B.nat_lit(3), n), B.arrow(B.sigma("C0", cc.circuit_ty(n, B.zero()), lambda C0: cc.computes(n, B.zero(), C0, B.app(B.const(cc.th2_fn_d), n))), B.empty()))),
        B.lam("n", B.nat(), lambda n: B.lam("hn3", pr.nat_le(B.nat_lit(3), n), lambda hn3: B.lam("p0", B.sigma("C0", cc.circuit_ty(n, B.zero()), lambda C0: cc.computes(n, B.zero(), C0, B.app(B.const(cc.th2_fn_d), n))), lambda p0: B.app(B.const(d_th2_refute_s0), n, B.fst(p0), hn3, B.snd(p0))))),
    )

    # B. Contradiction when no gate `1..s1` reads `2 + i`
    d_th2_unread_pair = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("bj", B.bool_t()), ("bm", B.bool_t())],
            lambda n, s1, i, j, m, bj, bm: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    H.geom3(n, i, j, m),
                    B.arrow(
                        H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        B.arrow(
                            pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                            B.arrow(
                                H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                B.arrow(
                                    cc.computes(n, B.succ(s1), C, B.app(B.const(cc.th2_fn_d), n)),
                                    B.arrow(
                                        B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), F, bj), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), T, bj)),
                                        B.arrow(B.idf(B.nat(), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), bm), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.nat_lit(1)), B.empty()),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("bj", B.bool_t()), ("bm", B.bool_t())],
            lambda n, s1, i, j, m, bj, bm: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hgeom", H.geom3(n, i, j, m),
                    lambda hgeom: B.lam(
                        "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        lambda huv: B.lam(
                            "how", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                            lambda how: B.lam(
                                "hnr", H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                lambda hnr: B.lam(
                                    "hc", cc.computes(n, B.succ(s1), C, B.app(B.const(cc.th2_fn_d), n)),
                                    lambda hc: B.lam(
                                        "hop", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), F, bj), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), T, bj)),
                                        lambda hop: B.lam(
                                            "hsum1", B.idf(B.nat(), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), bm), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.nat_lit(1)),
                                            lambda hsum1: (
                                                lambda hdist, hi, x1, x2, g0: (
                                                    lambda at1, at2: (
                                                        lambda h_same, h_th1, h_th2: pr.false_ne_true(
                                                            pr.trans(
                                                                B.bool_t(), F, cc.eval_circuit(n, B.succ(s1), C, x1), T,
                                                                pr.sym(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x1), F, pr.trans(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x1), B.app(B.const(cc.th2_fn_d), n, x1), F, B.app(hc, x1), h_th1)),
                                                                pr.trans(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x1), cc.eval_circuit(n, B.succ(s1), C, x2), T, h_same, pr.trans(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x2), B.app(B.const(cc.th2_fn_d), n, x2), T, B.app(hc, x2), h_th2)),
                                                            )
                                                        )
                                                    )(
                                                        B.app(
                                                            B.const(gt.d_unread2_same_out), n, s1, i, i, x1, x2, C,
                                                            pair_f(
                                                                and_f(and_f(pr.nat_lt(i, n), pr.nat_lt(i, n)), pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C)))),
                                                                and_f(
                                                                    H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), i)),
                                                                    and_f(
                                                                        B.pi("k", B.nat(), lambda k: B.arrow(H.ne12(k, i, i), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                                                                        B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x1, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x1, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0))))),
                                                                    ),
                                                                ),
                                                                pair_f(and_f(pr.nat_lt(i, n), pr.nat_lt(i, n)), pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))), pair_f(pr.nat_lt(i, n), pr.nat_lt(i, n), hi, hi), how),
                                                                pair_f(
                                                                    H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), i)),
                                                                    and_f(
                                                                        B.pi("k", B.nat(), lambda k: B.arrow(H.ne12(k, i, i), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                                                                        B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x1, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x1, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0))))),
                                                                    ),
                                                                    B.app(B.const(H.d_nr1_to_nr2), B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), i), hnr, hnr),
                                                                    pair_f(
                                                                        B.pi("k", B.nat(), lambda k: B.arrow(H.ne12(k, i, i), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                                                                        B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x1, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x1, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0))))),
                                                                        B.lam("k", B.nat(), lambda k: B.lam("hk", H.ne12(k, i, i), lambda hk: B.app(B.const(H.d_a3_off_i), i, j, m, F, T, bj, bm, k, B.fst(hk)))),
                                                                        B.app(B.const(H.d_g0_eval_eq), g0, i, j, x1, x2, F, bj, T, bj, huv, B.fst(at1), B.fst(at2), hop),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                        B.app(B.const(H.d_th2_of_wt), n, x1, B.nat_lit(1), pr.trans(B.nat(), B.app(B.const(cc.hamming_wt_d), n, x1), pr.add(pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), bm), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.zero()), B.nat_lit(1), B.app(B.const(gt.d_wt_assign3), n, i, j, m, F, bj, bm, hgeom), pr.trans(B.nat(), pr.add(pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), bm), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.zero()), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), bm), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.nat_lit(1), B.app(B.const(rw.d_add_zero_r), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), bm), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj))), hsum1))),
                                                        B.app(B.const(H.d_th2_of_wt), n, x2, B.nat_lit(2), pr.trans(B.nat(), B.app(B.const(cc.hamming_wt_d), n, x2), pr.add(pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), bm), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.nat_lit(1)), B.nat_lit(2), B.app(B.const(gt.d_wt_assign3), n, i, j, m, T, bj, bm, hgeom), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, B.nat_lit(1))), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), bm), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.nat_lit(1), hsum1))),
                                                    )
                                                )(B.app(B.const(gt.d_assign3_at), i, j, m, F, bj, bm, hdist), B.app(B.const(gt.d_assign3_at), i, j, m, T, bj, bm, hdist))
                                            )(B.snd(hgeom), B.fst(B.fst(hgeom)), B.app(B.const(gt.d_assign3), i, j, m, F, bj, bm), B.app(B.const(gt.d_assign3), i, j, m, T, bj, bm), B.app(B.fst(C), B.zero())),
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

    # C1. Continuation taking `m` and `hgeom` directly (NO `B.app(B.lam, d_third_var)`!)
    d_th2_unread_m = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())],
            lambda n, s1, i, j, m: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    H.geom3(n, i, j, m),
                    B.arrow(
                        H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        B.arrow(
                            pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                            B.arrow(
                                H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                B.arrow(cc.in_basis(n, B.succ(s1), B.const(cc.basis_mon_d), C), B.arrow(cc.computes(n, B.succ(s1), C, B.app(B.const(cc.th2_fn_d), n)), B.empty())),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())],
            lambda n, s1, i, j, m: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hgeom", H.geom3(n, i, j, m),
                    lambda hgeom: B.lam(
                        "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        lambda huv: B.lam(
                            "how", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                            lambda how: B.lam(
                                "hnr", H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                lambda hnr: B.lam(
                                    "hb", cc.in_basis(n, B.succ(s1), B.const(cc.basis_mon_d), C),
                                    lambda hb: B.lam(
                                        "hc", cc.computes(n, B.succ(s1), C, B.app(B.const(cc.th2_fn_d), n)),
                                        lambda hc: (
                                            lambda op0: pr.or_elim(
                                                B.idf(cc.op_b2_ty, op0, cc.op_and), B.idf(cc.op_b2_ty, op0, cc.op_or), B.empty(),
                                                B.lam(
                                                    "hand", B.idf(cc.op_b2_ty, op0, cc.op_and),
                                                    lambda hand: B.app(
                                                        B.const(d_th2_unread_pair), n, s1, i, j, m, F, T, C, hgeom, huv, how, hnr, hc,
                                                        pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, F), F, B.app(B.const(cc.eval_b2), op0, T, F), pr.cong(cc.op_b2_ty, B.bool_t(), B.lam("o", cc.op_b2_ty, lambda o: B.app(B.const(cc.eval_b2), o, F, F)), op0, cc.op_and, hand), pr.sym(B.bool_t(), B.app(B.const(cc.eval_b2), op0, T, F), F, pr.cong(cc.op_b2_ty, B.bool_t(), B.lam("o", cc.op_b2_ty, lambda o: B.app(B.const(cc.eval_b2), o, T, F)), op0, cc.op_and, hand))),
                                                        B.refl_f(B.nat(), B.nat_lit(1)),
                                                    ),
                                                ),
                                                B.lam(
                                                    "hor", B.idf(cc.op_b2_ty, op0, cc.op_or),
                                                    lambda hor: B.app(
                                                        B.const(d_th2_unread_pair), n, s1, i, j, m, T, F, C, hgeom, huv, how, hnr, hc,
                                                        pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, T), T, B.app(B.const(cc.eval_b2), op0, T, T), pr.cong(cc.op_b2_ty, B.bool_t(), B.lam("o", cc.op_b2_ty, lambda o: B.app(B.const(cc.eval_b2), o, F, T)), op0, cc.op_or, hor), pr.sym(B.bool_t(), B.app(B.const(cc.eval_b2), op0, T, T), T, pr.cong(cc.op_b2_ty, B.bool_t(), B.lam("o", cc.op_b2_ty, lambda o: B.app(B.const(cc.eval_b2), o, T, T)), op0, cc.op_or, hor))),
                                                        B.refl_f(B.nat(), B.nat_lit(1)),
                                                    ),
                                                ),
                                                B.app(hb, B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1)))),
                                            )
                                        )(B.fst(B.app(B.fst(C), B.zero()))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # C2. Continuation unpacking `pm : third_sig n i j` (tiny!)
    d_th2_unread_pm = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("i", B.nat()), ("j", B.nat())],
            lambda n, s1, i, j: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_lt(i, n),
                    B.arrow(
                        pr.nat_lt(j, n),
                        B.arrow(
                            not_f(B.idf(B.nat(), i, j)),
                            B.arrow(
                                H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                B.arrow(
                                    pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                                    B.arrow(
                                        H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                        B.arrow(
                                            cc.in_basis(n, B.succ(s1), B.const(cc.basis_mon_d), C),
                                            B.arrow(cc.computes(n, B.succ(s1), C, B.app(B.const(cc.th2_fn_d), n)), B.arrow(H.third_sig(n, i, j), B.empty())),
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
            [("n", B.nat()), ("s1", B.nat()), ("i", B.nat()), ("j", B.nat())],
            lambda n, s1, i, j: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, n),
                    lambda hi: B.lam(
                        "hj", pr.nat_lt(j, n),
                        lambda hj: B.lam(
                            "hij", not_f(B.idf(B.nat(), i, j)),
                            lambda hij: B.lam(
                                "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                lambda huv: B.lam(
                                    "how", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                                    lambda how: B.lam(
                                        "hnr", H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                        lambda hnr: B.lam(
                                            "hb", cc.in_basis(n, B.succ(s1), B.const(cc.basis_mon_d), C),
                                            lambda hb: B.lam(
                                                "hc", cc.computes(n, B.succ(s1), C, B.app(B.const(cc.th2_fn_d), n)),
                                                lambda hc: B.lam(
                                                    "pm", H.third_sig(n, i, j),
                                                    lambda pm: B.app(B.const(d_th2_unread_m), n, s1, i, j, B.fst(pm), C, B.app(B.const(H.d_geom3_of_pm), n, i, j, hi, hj, hij, pm), huv, how, hnr, hb, hc),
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

    # D1. Degenerate gate-0 continuation -> `kL` (NO `B.app(B.lam, d_del_deg_ex)`!)
    d_th2_deg_m1 = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat()), ("on", B.bool_t())],
            lambda n1, s1, on: B.pi(
                "C1", cc.circuit_ty(B.succ(n1), s1),
                lambda C1: B.arrow(
                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(B.succ(n1), s1, C1, x), bool_xor(on, B.app(B.const(cc.th2_fn_d), B.succ(n1), x)))),
                    B.arrow(and_f(cc.in_basis(B.succ(n1), s1, B.const(cc.basis_mon_d), C1), B.idf(B.bool_t(), on, F)), step_ty(B.succ(n1), B.succ(s1))),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s1", B.nat()), ("on", B.bool_t())],
            lambda n1, s1, on: B.lam(
                "C1", cc.circuit_ty(B.succ(n1), s1),
                lambda C1: B.lam(
                    "ev1", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(B.succ(n1), s1, C1, x), bool_xor(on, B.app(B.const(cc.th2_fn_d), B.succ(n1), x)))),
                    lambda ev1: B.lam(
                        "m1", and_f(cc.in_basis(B.succ(n1), s1, B.const(cc.basis_mon_d), C1), B.idf(B.bool_t(), on, F)),
                        lambda m1: (
                            lambda n: B.lam(
                                "kL", kl_ty(n, B.succ(s1)),
                                lambda kL: B.lam(
                                    "_kR", kr_ty(n, B.succ(s1)),
                                    lambda _kR: B.app(
                                        kL, s1, B.app(B.const(cc.th2_fn_d), n), C1,
                                        B.pair(pr.nat_lt(s1, B.succ(s1)), B.zero(), B.app(B.const(rw.d_add_zero_r), B.succ(s1))),
                                        B.lam("x", cc.assign_ty, lambda x: B.refl_f(B.bool_t(), B.app(B.const(cc.th2_fn_d), n, x))),
                                        B.fst(m1),
                                        B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(n, s1, C1, x), bool_xor(on, B.app(B.const(cc.th2_fn_d), n, x)), B.app(B.const(cc.th2_fn_d), n, x), B.app(ev1, x), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: bool_xor(b, B.app(B.const(cc.th2_fn_d), n, x))), on, F, B.snd(m1)))),
                                    ),
                                ),
                            )
                        )(B.succ(n1)),
                    ),
                ),
            ),
        ),
    )

    d_th2_deg_res = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat())],
            lambda n1, s1: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.arrow(
                    cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_mon_d), C),
                    B.arrow(gt.del_ex_res_ty(B.succ(n1), s1, B.app(B.const(cc.th2_fn_d), B.succ(n1)), C), step_ty(B.succ(n1), B.succ(s1))),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s1", B.nat())],
            lambda n1, s1: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.lam(
                    "hb", cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_mon_d), C),
                    lambda hb: B.lam(
                        "res", gt.del_ex_res_ty(B.succ(n1), s1, B.app(B.const(cc.th2_fn_d), B.succ(n1)), C),
                        lambda res: B.app(B.const(d_th2_deg_m1), n1, s1, B.fst(B.snd(res)), B.fst(res), B.fst(B.snd(B.snd(res))), B.app(B.snd(B.snd(B.snd(res))), hb)),
                    ),
                ),
            ),
        ),
    )

    d_th2_on_deg = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat())],
            lambda n1, s1: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.arrow(
                    H.deg_c(B.app(B.fst(C), B.zero())),
                    B.arrow(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_mon_d), C), B.arrow(cc.computes(B.succ(n1), B.succ(s1), C, B.app(B.const(cc.th2_fn_d), B.succ(n1))), step_ty(B.succ(n1), B.succ(s1)))),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s1", B.nat())],
            lambda n1, s1: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.lam(
                    "hdeg", H.deg_c(B.app(B.fst(C), B.zero())),
                    lambda hdeg: B.lam(
                        "hb", cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_mon_d), C),
                        lambda hb: B.lam(
                            "hc", cc.computes(B.succ(n1), B.succ(s1), C, B.app(B.const(cc.th2_fn_d), B.succ(n1))),
                            lambda hc: (
                                lambda n: B.app(
                                    B.const(d_th2_deg_res), n1, s1, C, hb,
                                    B.app(B.const(gt.d_del_deg_ex), n, s1, B.zero(), B.app(B.const(cc.th2_fn_d), n), C, pair_f(cc.computes(n, B.succ(s1), C, B.app(B.const(cc.th2_fn_d), n)), and_f(pr.nat_le(B.zero(), s1), H.deg_c(B.app(B.fst(C), B.zero()))), hc, pair_f(pr.nat_le(B.zero(), s1), H.deg_c(B.app(B.fst(C), B.zero())), B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)), hdeg))),
                                )
                            )(B.succ(n1)),
                        ),
                    ),
                ),
            ),
        ),
    )

    # D2. Reader continuation -> `kR` (NO `B.app(B.lam, d_sub_del2_ex)`!)
    d_th2_reader_m3 = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s2", B.nat()), ("i", B.nat()), ("on", B.bool_t())],
            lambda n1, s2, i, on: B.pi(
                "C3", cc.circuit_ty(n1, s2),
                lambda C3: B.arrow(
                    pr.nat_lt(i, B.succ(n1)),
                    B.arrow(
                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(n1, s2, C3, x), bool_xor(on, B.app(B.const(cc.th2_fn_d), B.succ(n1), B.app(B.const(rw.d_insert_bit), x, i, F))))),
                        B.arrow(and_f(cc.in_basis(n1, s2, B.const(cc.basis_mon_d), C3), B.idf(B.bool_t(), on, F)), step_ty(B.succ(n1), B.succ(B.succ(s2)))),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s2", B.nat()), ("i", B.nat()), ("on", B.bool_t())],
            lambda n1, s2, i, on: B.lam(
                "C3", cc.circuit_ty(n1, s2),
                lambda C3: B.lam(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.lam(
                        "ev3", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(n1, s2, C3, x), bool_xor(on, B.app(B.const(cc.th2_fn_d), B.succ(n1), B.app(B.const(rw.d_insert_bit), x, i, F))))),
                        lambda ev3: B.lam(
                            "m3", and_f(cc.in_basis(n1, s2, B.const(cc.basis_mon_d), C3), B.idf(B.bool_t(), on, F)),
                            lambda m3: B.lam(
                                "_kL", kl_ty(B.succ(n1), B.succ(B.succ(s2))),
                                lambda _kL: B.lam(
                                    "kR", kr_ty(B.succ(n1), B.succ(B.succ(s2))),
                                    lambda kR: B.app(
                                        kR, n1, B.nat_lit(1), B.nat_lit(2), s2, B.app(B.const(cc.th2_fn_d), n1), C3,
                                        B.pair(pr.nat_lt(n1, B.succ(n1)), B.zero(), B.app(B.const(rw.d_add_zero_r), B.succ(n1))),
                                        B.app(B.const(H.d_add1_r), n1),
                                        B.app(B.const(H.d_add2_le), s2),
                                        B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)),
                                        B.lam("x", cc.assign_ty, lambda x: B.refl_f(B.bool_t(), B.app(B.const(cc.th2_fn_d), n1, x))),
                                        B.fst(m3),
                                        B.lam(
                                            "x", cc.assign_ty,
                                            lambda x: pr.trans(
                                                B.bool_t(), cc.eval_circuit(n1, s2, C3, x), B.app(B.const(cc.th2_fn_d), B.succ(n1), B.app(B.const(rw.d_insert_bit), x, i, F)), B.app(B.const(cc.th2_fn_d), n1, x),
                                                pr.trans(B.bool_t(), cc.eval_circuit(n1, s2, C3, x), bool_xor(on, B.app(B.const(cc.th2_fn_d), B.succ(n1), B.app(B.const(rw.d_insert_bit), x, i, F))), B.app(B.const(cc.th2_fn_d), B.succ(n1), B.app(B.const(rw.d_insert_bit), x, i, F)), B.app(ev3, x), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: bool_xor(b, B.app(B.const(cc.th2_fn_d), B.succ(n1), B.app(B.const(rw.d_insert_bit), x, i, F)))), on, F, B.snd(m3))),
                                                pr.cong(B.nat(), B.bool_t(), H.ge2_fn, B.app(B.const(cc.hamming_wt_d), B.succ(n1), B.app(B.const(rw.d_insert_bit), x, i, F)), B.app(B.const(cc.hamming_wt_d), n1, x), B.app(B.const(rw.d_wt_insert_bit), x, F, n1, i, hi)),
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

    d_th2_reader_res = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s2", B.nat()), ("i", B.nat())],
            lambda n1, s2, i: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                lambda C: B.arrow(
                    pr.nat_lt(i, B.succ(n1)),
                    B.arrow(
                        cc.in_basis(B.succ(n1), B.succ(B.succ(s2)), B.const(cc.basis_mon_d), C),
                        B.arrow(gt.sub_del2_res_ty(n1, s2, i, F, B.app(B.const(cc.th2_fn_d), B.succ(n1)), C), step_ty(B.succ(n1), B.succ(B.succ(s2)))),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s2", B.nat()), ("i", B.nat())],
            lambda n1, s2, i: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.lam(
                        "hb", cc.in_basis(B.succ(n1), B.succ(B.succ(s2)), B.const(cc.basis_mon_d), C),
                        lambda hb: B.lam(
                            "res", gt.sub_del2_res_ty(n1, s2, i, F, B.app(B.const(cc.th2_fn_d), B.succ(n1)), C),
                            lambda res: B.app(B.const(d_th2_reader_m3), n1, s2, i, B.fst(B.snd(res)), B.fst(res), hi, B.fst(B.snd(B.snd(res))), B.app(B.snd(B.snd(B.snd(res))), hb)),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_th2_on_reader = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat()), ("i", B.nat())],
            lambda n1, s1, i: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_lt(i, B.succ(n1)),
                    B.arrow(
                        H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), i)),
                        B.arrow(
                            cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_mon_d), C),
                            B.arrow(
                                cc.computes(B.succ(n1), B.succ(s1), C, B.app(B.const(cc.th2_fn_d), B.succ(n1))),
                                B.arrow(H.has_reader1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)), step_ty(B.succ(n1), B.succ(s1))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s1", B.nat()), ("i", B.nat())],
            lambda n1, s1, i: B.nat_rec(
                B.lam("sv", B.nat(), lambda sv: B.pi("C", cc.circuit_ty(B.succ(n1), B.succ(sv)), lambda C: B.arrow(pr.nat_lt(i, B.succ(n1)), B.arrow(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), i)), B.arrow(cc.in_basis(B.succ(n1), B.succ(sv), B.const(cc.basis_mon_d), C), B.arrow(cc.computes(B.succ(n1), B.succ(sv), C, B.app(B.const(cc.th2_fn_d), B.succ(n1))), B.arrow(H.has_reader1(B.fst(C), B.succ(sv), pr.add(B.nat_lit(2), i)), step_ty(B.succ(n1), B.succ(sv))))))))),
                B.lam("C", cc.circuit_ty(B.succ(n1), B.nat_lit(1)), lambda C: lam_const(pr.nat_lt(i, B.succ(n1)), lam_const(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), i)), lam_const(cc.in_basis(B.succ(n1), B.nat_lit(1), B.const(cc.basis_mon_d), C), lam_const(cc.computes(B.succ(n1), B.nat_lit(1), C, B.app(B.const(cc.th2_fn_d), B.succ(n1))), B.lam("pk", H.has_reader1(B.fst(C), B.nat_lit(1), pr.add(B.nat_lit(2), i)), lambda pk: exfalso_f(step_ty(B.succ(n1), B.nat_lit(1)), B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), B.zero(), B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), B.succ(B.fst(pk)), B.nat_lit(1), B.pair(pr.nat_le(B.nat_lit(2), B.succ(B.fst(pk))), B.fst(B.fst(B.fst(B.snd(pk)))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(B.nat_lit(1), B.fst(B.fst(B.fst(B.snd(pk))))), B.fst(pk), B.snd(B.fst(B.fst(B.snd(pk)))))), B.snd(B.fst(B.snd(pk))))))))))))),
                B.lam(
                    "s2", B.nat(),
                    lambda s2: lam_const(
                        B.pi("C", cc.circuit_ty(B.succ(n1), B.succ(s2)), lambda C: B.arrow(pr.nat_lt(i, B.succ(n1)), B.arrow(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), i)), B.arrow(cc.in_basis(B.succ(n1), B.succ(s2), B.const(cc.basis_mon_d), C), B.arrow(cc.computes(B.succ(n1), B.succ(s2), C, B.app(B.const(cc.th2_fn_d), B.succ(n1))), B.arrow(H.has_reader1(B.fst(C), B.succ(s2), pr.add(B.nat_lit(2), i)), step_ty(B.succ(n1), B.succ(s2)))))))),
                        B.lam(
                            "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                            lambda C: B.lam(
                                "hi", pr.nat_lt(i, B.succ(n1)),
                                lambda hi: B.lam(
                                    "hr0", H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), i)),
                                    lambda hr0: B.lam(
                                        "hb", cc.in_basis(B.succ(n1), B.succ(B.succ(s2)), B.const(cc.basis_mon_d), C),
                                        lambda hb: B.lam(
                                            "hc", cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, B.app(B.const(cc.th2_fn_d), B.succ(n1))),
                                            lambda hc: B.lam(
                                                "pk", H.has_reader1(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), i)),
                                                lambda pk: B.app(
                                                    B.nat_rec(
                                                        B.lam("kv", B.nat(), lambda kv: B.arrow(and_f(and_f(pr.nat_le(B.nat_lit(1), kv), pr.nat_lt(kv, B.succ(B.succ(s2)))), H.reads_w(B.app(B.fst(C), kv), pr.add(B.nat_lit(2), i))), step_ty(B.succ(n1), B.succ(B.succ(s2))))),
                                                        B.lam("h0", and_f(and_f(pr.nat_le(B.nat_lit(1), B.zero()), pr.nat_lt(B.zero(), B.succ(B.succ(s2)))), H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), i))), lambda h0: exfalso_f(step_ty(B.succ(n1), B.succ(B.succ(s2))), B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.fst(B.fst(h0))))),
                                                        B.lam(
                                                            "k0", B.nat(),
                                                            lambda k0: lam_const(
                                                                B.arrow(and_f(and_f(pr.nat_le(B.nat_lit(1), k0), pr.nat_lt(k0, B.succ(B.succ(s2)))), H.reads_w(B.app(B.fst(C), k0), pr.add(B.nat_lit(2), i))), step_ty(B.succ(n1), B.succ(B.succ(s2)))),
                                                                B.lam(
                                                                    "hks", and_f(and_f(pr.nat_le(B.nat_lit(1), B.succ(k0)), pr.nat_lt(B.succ(k0), B.succ(B.succ(s2)))), H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i))),
                                                                    lambda hks: B.app(
                                                                        B.const(d_th2_reader_res), n1, s2, i, C, hi, hb,
                                                                        B.app(
                                                                            B.const(gt.d_sub_del2_ex), n1, s2, i, k0, F, B.app(B.const(cc.th2_fn_d), B.succ(n1)), C,
                                                                            pair_f(
                                                                                cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, B.app(B.const(cc.th2_fn_d), B.succ(n1))),
                                                                                and_f(and_f(pr.nat_lt(i, B.succ(n1)), pr.nat_le(k0, s2)), and_f(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), i)), H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)))),
                                                                                hc,
                                                                                pair_f(and_f(pr.nat_lt(i, B.succ(n1)), pr.nat_le(k0, s2)), and_f(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), i)), H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i))), pair_f(pr.nat_lt(i, B.succ(n1)), pr.nat_le(k0, s2), hi, B.app(B.const(pr.nat_le_pred_both_d), k0, s2, B.app(B.const(pr.nat_le_pred_both_d), B.succ(k0), B.succ(s2), B.snd(B.fst(hks))))), pair_f(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), i)), H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)), hr0, B.snd(hks))),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                        B.fst(pk),
                                                    ),
                                                    B.snd(pk),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
                s1,
            ),
        ),
    )

    # E. Main step for `n = succ n1`, `s = succ s1` (ZERO redexes!)
    d_th2_step_ss = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat())],
            lambda n1, s1: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    B.arrow(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_mon_d), C), B.arrow(cc.computes(B.succ(n1), B.succ(s1), C, B.app(B.const(cc.th2_fn_d), B.succ(n1))), step_ty(B.succ(n1), B.succ(s1)))),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s1", B.nat())],
            lambda n1, s1: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    lambda hn3: B.lam(
                        "hb", cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_mon_d), C),
                        lambda hb: B.lam(
                            "hc", cc.computes(B.succ(n1), B.succ(s1), C, B.app(B.const(cc.th2_fn_d), B.succ(n1))),
                            lambda hc: (
                                lambda n: pr.or_elim(
                                    H.deg_c(B.app(B.fst(C), B.zero())),
                                    B.sigma("i", B.nat(), lambda i: B.sigma("j", B.nat(), lambda j: and_f(and_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), i, j)))), H.g0_vars(B.app(B.fst(C), B.zero()), i, j)))),
                                    step_ty(n, B.succ(s1)),
                                    B.lam("hdeg", H.deg_c(B.app(B.fst(C), B.zero())), lambda hdeg: B.app(B.const(d_th2_on_deg), n1, s1, C, hdeg, hb, hc)),
                                    B.lam(
                                        "pij", B.sigma("i", B.nat(), lambda i: B.sigma("j", B.nat(), lambda j: and_f(and_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), i, j)))), H.g0_vars(B.app(B.fst(C), B.zero()), i, j)))),
                                        lambda pij: (
                                            lambda i, j, hi, hj, hij, huv, hu0: pr.or_elim(
                                                pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)), pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))), step_ty(n, B.succ(s1)),
                                                B.lam("how_lt", pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)), lambda how_lt: exfalso_f(step_ty(n, B.succ(s1)), B.app(B.const(d_th2_refute_p0), n, hn3, B.app(B.const(gt.d_out_lt_to_s0), n, B.succ(s1), B.app(B.const(cc.th2_fn_d), n), C, pair_f(cc.computes(n, B.succ(s1), C, B.app(B.const(cc.th2_fn_d), n)), pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)), hc, how_lt))))),
                                                B.lam(
                                                    "how_ge", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                                                    lambda how_ge: pr.or_elim(
                                                        H.has_reader1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                                        H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                                        step_ty(n, B.succ(s1)),
                                                        B.lam("hex", H.has_reader1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)), lambda hex: B.app(B.const(d_th2_on_reader), n1, s1, i, C, hi, inl_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), hu0), hb, hc, hex)),
                                                        B.lam("hnr", H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)), lambda hnr: exfalso_f(step_ty(n, B.succ(s1)), B.app(B.const(d_th2_unread_pm), n, s1, i, j, C, hi, hj, hij, huv, how_ge, hnr, hb, hc, B.app(B.const(gt.d_third_var), n, i, j, hn3)))),
                                                        B.app(B.const(gt.d_find_reader), B.fst(C), B.nat_lit(1), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                                    ),
                                                ),
                                                B.app(B.const(ge.d_lt_or_ge), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)),
                                            )
                                        )(B.fst(pij), B.fst(B.snd(pij)), B.fst(B.fst(B.snd(B.snd(pij)))), B.fst(B.snd(B.fst(B.snd(B.snd(pij))))), B.snd(B.snd(B.fst(B.snd(B.snd(pij))))), B.snd(B.snd(B.snd(pij))), B.fst(B.snd(B.snd(B.snd(pij))))),
                                    ),
                                    B.app(B.const(gt.d_split_g0), n, s1, C),
                                )
                            )(B.succ(n1)),
                        ),
                    ),
                ),
            ),
        ),
    )

    # F. Assemble final `d_hstep_mon_th2 : gk.hstep_ty(fam_th2, basis_mon_d, 2, 1, 3, 3)`!
    hstep_ty = gk.hstep_ty(B.const(fam_th2), B.const(cc.basis_mon_d), B.nat_lit(2), B.nat_lit(1), B.nat_lit(3), B.nat_lit(3))
    return sb.add_import_def(
        hstep_ty,
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
            lambda n, s, f: B.lam(
                "C", cc.circuit_ty(n, s),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), n),
                    lambda hn3: B.lam(
                        "hf", B.app(B.const(fam_th2), n, f),
                        lambda hf: B.lam(
                            "hb", cc.in_basis(n, s, B.const(cc.basis_mon_d), C),
                            lambda hb: B.lam(
                                "hc", cc.computes(n, s, C, f),
                                lambda hc: B.app(
                                    B.nat_rec(
                                        B.lam("nv", B.nat(), lambda nv: B.pi("sv", B.nat(), lambda sv: B.pi("Cv", cc.circuit_ty(nv, sv), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), nv), B.arrow(cc.in_basis(nv, sv, B.const(cc.basis_mon_d), Cv), B.arrow(cc.computes(nv, sv, Cv, B.app(B.const(cc.th2_fn_d), nv)), step_ty(nv, sv))))))),
                                        B.lam("sv", B.nat(), lambda sv: B.lam("Cv", cc.circuit_ty(B.zero(), sv), lambda Cv: B.lam("h0", pr.nat_le(B.nat_lit(3), B.zero()), lambda h0: lam_const(cc.in_basis(B.zero(), sv, B.const(cc.basis_mon_d), Cv), lam_const(cc.computes(B.zero(), sv, Cv, B.app(B.const(cc.th2_fn_d), B.zero())), exfalso_f(step_ty(B.zero(), sv), B.app(B.const(pr.nat_not_succ_le_zero_d), B.nat_lit(2), h0))))))),
                                        B.lam(
                                            "n1", B.nat(),
                                            lambda n1: lam_const(
                                                B.pi("sv", B.nat(), lambda sv: B.pi("Cv", cc.circuit_ty(n1, sv), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), n1), B.arrow(cc.in_basis(n1, sv, B.const(cc.basis_mon_d), Cv), B.arrow(cc.computes(n1, sv, Cv, B.app(B.const(cc.th2_fn_d), n1)), step_ty(n1, sv)))))),
                                                B.lam(
                                                    "sv", B.nat(),
                                                    lambda sv: B.nat_rec(
                                                        B.lam("s_i", B.nat(), lambda s_i: B.pi("Cv", cc.circuit_ty(B.succ(n1), s_i), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), B.succ(n1)), B.arrow(cc.in_basis(B.succ(n1), s_i, B.const(cc.basis_mon_d), Cv), B.arrow(cc.computes(B.succ(n1), s_i, Cv, B.app(B.const(cc.th2_fn_d), B.succ(n1))), step_ty(B.succ(n1), s_i)))))),
                                                        B.lam("Cv", cc.circuit_ty(B.succ(n1), B.zero()), lambda Cv: B.lam("h3", pr.nat_le(B.nat_lit(3), B.succ(n1)), lambda h3: lam_const(cc.in_basis(B.succ(n1), B.zero(), B.const(cc.basis_mon_d), Cv), B.lam("hc0", cc.computes(B.succ(n1), B.zero(), Cv, B.app(B.const(cc.th2_fn_d), B.succ(n1))), lambda hc0: exfalso_f(step_ty(B.succ(n1), B.zero()), B.app(B.const(d_th2_refute_s0), B.succ(n1), Cv, h3, hc0)))))),
                                                        B.lam("s1", B.nat(), lambda s1: lam_const(B.pi("Cv", cc.circuit_ty(B.succ(n1), s1), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), B.succ(n1)), B.arrow(cc.in_basis(B.succ(n1), s1, B.const(cc.basis_mon_d), Cv), B.arrow(cc.computes(B.succ(n1), s1, Cv, B.app(B.const(cc.th2_fn_d), B.succ(n1))), step_ty(B.succ(n1), s1))))), B.app(B.const(d_th2_step_ss), n1, s1))),
                                                        sv,
                                                    ),
                                                ),
                                            ),
                                        ),
                                        n,
                                    ),
                                    s, C, hn3, hb,
                                    B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(n, s, C, x), B.app(f, x), B.app(B.const(cc.th2_fn_d), n, x), B.app(hc, x), B.app(hf, x))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )


# ---------------------------------------------------------------------------
# 2. Closed All-`n` Discharge for Full-`B2` `MOD_{3, r}^n >= 2n - 3` (`B2`, `a=2, b=1, c=3, n0=3`)
# ---------------------------------------------------------------------------

def build_hstep_b2_mod3(
    gt: GateElimTools,
    fam_mod3: ImportHandle,
    d_mod3_cases: ImportHandle,
    d_xor_inj: ImportHandle,
    d_3wt_pigeon: ImportHandle,
) -> ImportHandle:
    """Constructively prove `gk.hstep_ty(fam_mod3, basis_b2_d, 2, 1, 3, 3)` with ZERO axioms!"""
    assert gt.mode == "b2", f"build_hstep_b2_mod3 requires mode='b2', got {gt.mode}"
    H = _ClosedHelpers(gt)
    sb, pr, cc, ge, gk, rw = gt.sb, gt.pr, gt.cc, gt.ge, gt.gk, gt.rw
    F, T = B.false_v(), B.true_v()
    fn_m3 = lambda n, r, neg: B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x)))
    mk_fam_m3 = lambda n, r, neg: B.pair(
        B.app(B.const(fam_mod3), n, fn_m3(n, r, neg)), r,
        B.pair(
            B.sigma("ng", B.bool_t(), lambda ng: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x)), bool_xor(ng, B.app(B.const(cc.mod3_fn_d), n, r, x))))),
            neg,
            B.lam("x", cc.assign_ty, lambda x: B.refl_f(B.bool_t(), bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x)))),
        ),
    )

    goal_r = lambda n, s: pr.nat_le(pr.mul(B.nat_lit(2), n), pr.add(pr.mul(B.nat_lit(1), s), B.nat_lit(3)))
    d_step_ty = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(B.nat(), B.sort_f(0))),
        B.lams([("n", B.nat()), ("s", B.nat())], lambda n, s: gk.step_cps(B.const(fam_mod3), B.const(cc.basis_b2_d), B.nat_lit(2), B.nat_lit(1), n, s, goal_r(n, s))),
    )
    step_ty = lambda n, s: B.app(B.const(d_step_ty), n, s)
    kl_ty = lambda n, s: B.pis([("s1", B.nat()), ("f1", cc.boolfn_ty)], lambda s1, f1: B.pi("C1", cc.circuit_ty(n, s1), lambda C1: B.arrow(pr.nat_lt(s1, s), B.arrow(B.app(B.const(fam_mod3), n, f1), B.arrow(cc.in_basis(n, s1, B.const(cc.basis_b2_d), C1), B.arrow(cc.computes(n, s1, C1, f1), goal_r(n, s)))))))
    kr_ty = lambda n, s: B.pis([("n1", B.nat()), ("dv", B.nat()), ("dg", B.nat()), ("s1", B.nat()), ("f1", cc.boolfn_ty)], lambda n1, dv, dg, s1, f1: B.pi("C1", cc.circuit_ty(n1, s1), lambda C1: B.arrow(pr.nat_lt(n1, n), B.arrow(B.idf(B.nat(), pr.add(n1, dv), n), B.arrow(pr.nat_le(pr.add(s1, dg), s), B.arrow(pr.nat_le(pr.mul(B.nat_lit(2), dv), pr.mul(B.nat_lit(1), dg)), B.arrow(B.app(B.const(fam_mod3), n1, f1), B.arrow(cc.in_basis(n1, s1, B.const(cc.basis_b2_d), C1), B.arrow(cc.computes(n1, s1, C1, f1), goal_r(n, s))))))))))

    # A. Refute `s = 0` for `neg ^ MOD_{3, r}^n` whenever `3 <= n`!
    def _mk_s0_rem(n: Expr, r: Expr, neg: Expr, C: Expr, hn3: Expr, hc: Expr, rem_i: int, hrem: Expr) -> Expr:
        fm = fn_m3(n, r, neg)
        h0 = B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.nat_lit(3), n, pr.nat_le_const(1, 3), hn3)
        h1 = B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), B.nat_lit(3), n, pr.nat_le_const(2, 3), hn3)
        hh012 = B.app(B.const(H.d_mk_geom3), n, B.zero(), B.nat_lit(1), B.nat_lit(2), h0, h1, hn3, H.ne_01, H.ne_20, H.ne_21)
        hh102 = B.app(B.const(H.d_mk_geom3), n, B.nat_lit(1), B.zero(), B.nat_lit(2), h1, h0, hn3, H.ne_10, H.ne_21, H.ne_20)

        def _mk_ess(var_e: Expr, v0: Expr, v1: Expr, hgm: Expr, bj: Expr, w1_i: int, w2_i: int, b1_is_t: bool) -> Expr:
            xa = B.app(B.const(gt.d_assign3), v0, v1, B.nat_lit(2), F, bj, F)
            xb = B.app(B.const(gt.d_assign3), v0, v1, B.nat_lit(2), T, bj, F)
            ba = T if b1_is_t else F
            bb = F if b1_is_t else T
            hm_a = B.app(B.const(H.d_mod3_of_wt), n, r, xa, B.nat_lit(w1_i), B.nat_lit(rem_i), B.app(B.const(gt.d_wt_assign3), n, v0, v1, B.nat_lit(2), F, bj, F, hgm), hrem)
            hm_b = B.app(B.const(H.d_mod3_of_wt), n, r, xb, B.nat_lit(w2_i), B.nat_lit(rem_i), B.app(B.const(gt.d_wt_assign3), n, v0, v1, B.nat_lit(2), T, bj, F, hgm), hrem)
            hne = B.lam(
                "heq", B.idf(B.bool_t(), B.app(fm, xa), B.app(fm, xb)),
                lambda heq: (pr.true_ne_false if b1_is_t else pr.false_ne_true)(
                    pr.trans(
                        B.bool_t(), ba, B.app(B.const(cc.mod3_fn_d), n, r, xa), bb,
                        pr.sym(B.bool_t(), B.app(B.const(cc.mod3_fn_d), n, r, xa), ba, hm_a),
                        pr.trans(B.bool_t(), B.app(B.const(cc.mod3_fn_d), n, r, xa), B.app(B.const(cc.mod3_fn_d), n, r, xb), bb, B.app(B.const(d_xor_inj), neg, B.app(B.const(cc.mod3_fn_d), n, r, xa), B.app(B.const(cc.mod3_fn_d), n, r, xb), heq), hm_b),
                    )
                ),
            )
            return B.pair(
                H.ess_var(fm, var_e), xa,
                B.pair(
                    B.sigma("y", cc.assign_ty, lambda y: and_f(H.diff_only(var_e, xa, y), not_f(B.idf(B.bool_t(), B.app(fm, xa), B.app(fm, y))))),
                    xb,
                    pair_f(H.diff_only(var_e, xa, xb), not_f(B.idf(B.bool_t(), B.app(fm, xa), B.app(fm, xb))), B.app(B.const(H.d_a3_off_i), v0, v1, B.nat_lit(2), F, T, bj, F), hne),
                ),
            )

        if rem_i == 0:
            he0 = _mk_ess(B.zero(), B.zero(), B.nat_lit(1), hh012, F, 0, 1, True)
            he1 = _mk_ess(B.nat_lit(1), B.nat_lit(1), B.zero(), hh102, F, 0, 1, True)
        elif rem_i == 1:
            he0 = _mk_ess(B.zero(), B.zero(), B.nat_lit(1), hh012, F, 0, 1, False)
            he1 = _mk_ess(B.nat_lit(1), B.nat_lit(1), B.zero(), hh102, F, 0, 1, False)
        else:
            he0 = _mk_ess(B.zero(), B.zero(), B.nat_lit(1), hh012, T, 1, 2, False)
            he1 = _mk_ess(B.nat_lit(1), B.nat_lit(1), B.zero(), hh102, T, 1, 2, False)
        return B.app(B.const(gk.d_size0_not_2essential), n, fm, B.zero(), B.nat_lit(1), C, H.ne_01, he0, he1, hc)

    d_mod3_refute_s0 = sb.add_import_def(
        B.pis([("n", B.nat()), ("r", B.nat()), ("neg", B.bool_t())], lambda n, r, neg: B.pi("C", cc.circuit_ty(n, B.zero()), lambda C: B.arrow(pr.nat_le(B.nat_lit(3), n), B.arrow(cc.computes(n, B.zero(), C, fn_m3(n, r, neg)), B.empty())))),
        B.lams(
            [("n", B.nat()), ("r", B.nat()), ("neg", B.bool_t())],
            lambda n, r, neg: B.lam(
                "C", cc.circuit_ty(n, B.zero()),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), n),
                    lambda hn3: B.lam(
                        "hc", cc.computes(n, B.zero(), C, fn_m3(n, r, neg)),
                        lambda hc: pr.or_elim(
                            B.idf(B.nat(), pr.mod3(r), B.zero()), or_f(B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(r), B.nat_lit(2))), B.empty(),
                            B.lam("h0", B.idf(B.nat(), pr.mod3(r), B.zero()), lambda h0: _mk_s0_rem(n, r, neg, C, hn3, hc, 0, h0)),
                            B.lam("h12", or_f(B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(r), B.nat_lit(2))), lambda h12: pr.or_elim(B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(r), B.nat_lit(2)), B.empty(), B.lam("h1", B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), lambda h1: _mk_s0_rem(n, r, neg, C, hn3, hc, 1, h1)), B.lam("h2", B.idf(B.nat(), pr.mod3(r), B.nat_lit(2)), lambda h2: _mk_s0_rem(n, r, neg, C, hn3, hc, 2, h2)), h12)),
                            B.app(B.const(d_mod3_cases), r),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_mod3_refute_p0 = sb.add_import_def(
        B.pis([("n", B.nat()), ("r", B.nat()), ("neg", B.bool_t())], lambda n, r, neg: B.arrow(pr.nat_le(B.nat_lit(3), n), B.arrow(B.sigma("C0", cc.circuit_ty(n, B.zero()), lambda C0: cc.computes(n, B.zero(), C0, fn_m3(n, r, neg))), B.empty()))),
        B.lams([("n", B.nat()), ("r", B.nat()), ("neg", B.bool_t())], lambda n, r, neg: B.lam("hn3", pr.nat_le(B.nat_lit(3), n), lambda hn3: B.lam("p0", B.sigma("C0", cc.circuit_ty(n, B.zero()), lambda C0: cc.computes(n, B.zero(), C0, fn_m3(n, r, neg))), lambda p0: B.app(B.const(d_mod3_refute_s0), n, r, neg, B.fst(p0), hn3, B.snd(p0))))),
    )

    # B. Contradiction when NEITHER `2+i` NOR `2+j` is read by `1..s1`!
    b2n = lambda b: bool_if(B.nat(), B.zero(), B.nat_lit(1), b)
    wt3_e = lambda bi, bj, bm: pr.add(pr.add(b2n(bm), b2n(bj)), b2n(bi))
    d_mod3_unread_pair = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("b1i", B.bool_t()), ("b1j", B.bool_t()), ("b2i", B.bool_t()), ("b2j", B.bool_t()), ("bm", B.bool_t()), ("rem", B.nat())],
            lambda n, s1, r, neg, i, j, m, b1i, b1j, b2i, b2j, bm, rem: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    H.geom3(n, i, j, m),
                    B.arrow(
                        H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        B.arrow(
                            pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                            B.arrow(
                                H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), j)),
                                B.arrow(
                                    cc.computes(n, B.succ(s1), C, fn_m3(n, r, neg)),
                                    B.arrow(
                                        B.idf(B.nat(), pr.mod3(r), rem),
                                        B.arrow(
                                            B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), b1i, b1j), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), b2i, b2j)),
                                            B.arrow(not_f(B.idf(B.bool_t(), pr.eq_b(pr.mod3(wt3_e(b1i, b1j, bm)), rem), pr.eq_b(pr.mod3(wt3_e(b2i, b2j, bm)), rem))), B.empty()),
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
            [("n", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("b1i", B.bool_t()), ("b1j", B.bool_t()), ("b2i", B.bool_t()), ("b2j", B.bool_t()), ("bm", B.bool_t()), ("rem", B.nat())],
            lambda n, s1, r, neg, i, j, m, b1i, b1j, b2i, b2j, bm, rem: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hgeom", H.geom3(n, i, j, m),
                    lambda hgeom: B.lam(
                        "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        lambda huv: B.lam(
                            "how", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                            lambda how: B.lam(
                                "hnr2", H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), j)),
                                lambda hnr2: B.lam(
                                    "hc", cc.computes(n, B.succ(s1), C, fn_m3(n, r, neg)),
                                    lambda hc: B.lam(
                                        "hrem", B.idf(B.nat(), pr.mod3(r), rem),
                                        lambda hrem: B.lam(
                                            "hop", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), b1i, b1j), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), b2i, b2j)),
                                            lambda hop: B.lam(
                                                "hdiff", not_f(B.idf(B.bool_t(), pr.eq_b(pr.mod3(wt3_e(b1i, b1j, bm)), rem), pr.eq_b(pr.mod3(wt3_e(b2i, b2j, bm)), rem))),
                                                lambda hdiff: (
                                                    lambda hdist, hi, hj, x1, x2, g0: (
                                                        lambda at1, at2: (
                                                            lambda h_same: B.app(
                                                                hdiff,
                                                                pr.trans(
                                                                    B.bool_t(),
                                                                    pr.eq_b(pr.mod3(wt3_e(b1i, b1j, bm)), rem),
                                                                    B.app(B.const(cc.mod3_fn_d), n, r, x1),
                                                                    pr.eq_b(pr.mod3(wt3_e(b2i, b2j, bm)), rem),
                                                                    pr.sym(B.bool_t(), B.app(B.const(cc.mod3_fn_d), n, r, x1), pr.eq_b(pr.mod3(wt3_e(b1i, b1j, bm)), rem), B.app(B.const(H.d_mod3_of_wt), n, r, x1, wt3_e(b1i, b1j, bm), rem, B.app(B.const(gt.d_wt_assign3), n, i, j, m, b1i, b1j, bm, hgeom), hrem)),
                                                                    pr.trans(
                                                                        B.bool_t(),
                                                                        B.app(B.const(cc.mod3_fn_d), n, r, x1),
                                                                        B.app(B.const(cc.mod3_fn_d), n, r, x2),
                                                                        pr.eq_b(pr.mod3(wt3_e(b2i, b2j, bm)), rem),
                                                                        B.app(B.const(d_xor_inj), neg, B.app(B.const(cc.mod3_fn_d), n, r, x1), B.app(B.const(cc.mod3_fn_d), n, r, x2), pr.trans(B.bool_t(), bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x1)), cc.eval_circuit(n, B.succ(s1), C, x1), bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x2)), pr.sym(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x1), bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x1)), B.app(hc, x1)), pr.trans(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x1), cc.eval_circuit(n, B.succ(s1), C, x2), bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x2)), h_same, B.app(hc, x2)))),
                                                                        B.app(B.const(H.d_mod3_of_wt), n, r, x2, wt3_e(b2i, b2j, bm), rem, B.app(B.const(gt.d_wt_assign3), n, i, j, m, b2i, b2j, bm, hgeom), hrem),
                                                                    ),
                                                                ),
                                                            )
                                                        )(
                                                            B.app(
                                                                B.const(gt.d_unread2_same_out), n, s1, i, j, x1, x2, C,
                                                                pair_f(
                                                                    and_f(and_f(pr.nat_lt(i, n), pr.nat_lt(j, n)), pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C)))),
                                                                    and_f(
                                                                        H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), j)),
                                                                        and_f(
                                                                            B.pi("k", B.nat(), lambda k: B.arrow(H.ne12(k, i, j), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                                                                            B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x1, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x1, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0))))),
                                                                        ),
                                                                    ),
                                                                    pair_f(and_f(pr.nat_lt(i, n), pr.nat_lt(j, n)), pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))), pair_f(pr.nat_lt(i, n), pr.nat_lt(j, n), hi, hj), how),
                                                                    pair_f(
                                                                        H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), j)),
                                                                        and_f(
                                                                            B.pi("k", B.nat(), lambda k: B.arrow(H.ne12(k, i, j), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                                                                            B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x1, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x1, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0))))),
                                                                        ),
                                                                        hnr2,
                                                                        pair_f(
                                                                            B.pi("k", B.nat(), lambda k: B.arrow(H.ne12(k, i, j), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                                                                            B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x1, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x1, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0))))),
                                                                            B.app(B.const(H.d_a3_off_ij), i, j, m, b1i, b1j, b2i, b2j, bm),
                                                                            B.app(B.const(H.d_g0_eval_eq), g0, i, j, x1, x2, b1i, b1j, b2i, b2j, huv, B.fst(at1), B.fst(at2), hop),
                                                                        ),
                                                                    ),
                                                                ),
                                                            )
                                                        )
                                                    )(B.app(B.const(gt.d_assign3_at), i, j, m, b1i, b1j, bm, hdist), B.app(B.const(gt.d_assign3_at), i, j, m, b2i, b2j, bm, hdist))
                                                )(B.snd(hgeom), B.fst(B.fst(hgeom)), B.fst(B.snd(B.fst(hgeom))), B.app(B.const(gt.d_assign3), i, j, m, b1i, b1j, bm), B.app(B.const(gt.d_assign3), i, j, m, b2i, b2j, bm), B.app(B.fst(C), B.zero())),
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

    # C. 3 collision cases x 3 residues + continuation `d_mod3_unread_m` + `d_mod3_unread_pm`!
    def _mk_coll_case(b1i: Expr, b1j: Expr, b2i: Expr, b2j: Expr, bm_by_rem: Tuple[Tuple[Expr, bool], Tuple[Expr, bool], Tuple[Expr, bool]]) -> ImportHandle:
        return sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())],
                lambda n, s1, r, neg, i, j, m: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        H.geom3(n, i, j, m),
                        B.arrow(
                            H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                            B.arrow(
                                pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                                B.arrow(
                                    H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), j)),
                                    B.arrow(
                                        cc.computes(n, B.succ(s1), C, fn_m3(n, r, neg)),
                                        B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), b1i, b1j), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), b2i, b2j)), B.empty()),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())],
                lambda n, s1, r, neg, i, j, m: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hgeom", H.geom3(n, i, j, m),
                        lambda hgeom: B.lam(
                            "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                            lambda huv: B.lam(
                                "how", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                                lambda how: B.lam(
                                    "hnr2", H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), j)),
                                    lambda hnr2: B.lam(
                                        "hc", cc.computes(n, B.succ(s1), C, fn_m3(n, r, neg)),
                                        lambda hc: B.lam(
                                            "hop", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), b1i, b1j), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), b2i, b2j)),
                                            lambda hop: (
                                                lambda run_rem: pr.or_elim(
                                                    B.idf(B.nat(), pr.mod3(r), B.zero()), or_f(B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(r), B.nat_lit(2))), B.empty(),
                                                    B.lam("h0", B.idf(B.nat(), pr.mod3(r), B.zero()), lambda h0: run_rem(0, h0)),
                                                    B.lam("h12", or_f(B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(r), B.nat_lit(2))), lambda h12: pr.or_elim(B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(r), B.nat_lit(2)), B.empty(), B.lam("h1", B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), lambda h1: run_rem(1, h1)), B.lam("h2", B.idf(B.nat(), pr.mod3(r), B.nat_lit(2)), lambda h2: run_rem(2, h2)), h12)),
                                                    B.app(B.const(d_mod3_cases), r),
                                                )
                                            )(
                                                lambda rem_i, hrem: (
                                                    lambda bm_e, b1_t: B.app(
                                                        B.const(d_mod3_unread_pair), n, s1, r, neg, i, j, m, b1i, b1j, b2i, b2j, bm_e, B.nat_lit(rem_i), C,
                                                        hgeom, huv, how, hnr2, hc, hrem, hop,
                                                        (B.lam("h", B.idf(B.bool_t(), T, F), lambda h: pr.true_ne_false(h)) if b1_t else B.const(pr.d_false_ne_true)),
                                                    )
                                                )(bm_by_rem[rem_i][0], bm_by_rem[rem_i][1])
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

    d_coll_00_01 = _mk_coll_case(F, F, F, T, ((F, True), (F, False), (T, False)))
    d_coll_00_11 = _mk_coll_case(F, F, T, T, ((F, True), (T, True), (F, False)))
    d_coll_01_11 = _mk_coll_case(F, T, T, T, ((T, False), (F, True), (F, False)))

    d_mod3_unread_m = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())],
            lambda n, s1, r, neg, i, j, m: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    H.geom3(n, i, j, m),
                    B.arrow(
                        H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        B.arrow(
                            pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                            B.arrow(
                                H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), j)),
                                B.arrow(cc.computes(n, B.succ(s1), C, fn_m3(n, r, neg)), B.empty()),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat())],
            lambda n, s1, r, neg, i, j, m: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hgeom", H.geom3(n, i, j, m),
                    lambda hgeom: B.lam(
                        "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        lambda huv: B.lam(
                            "how", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                            lambda how: B.lam(
                                "hnr2", H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), j)),
                                lambda hnr2: B.lam(
                                    "hc", cc.computes(n, B.succ(s1), C, fn_m3(n, r, neg)),
                                    lambda hc: (
                                        lambda op0: pr.or_elim(
                                            B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, F), B.app(B.const(cc.eval_b2), op0, F, T)),
                                            or_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, F), B.app(B.const(cc.eval_b2), op0, T, T)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, T), B.app(B.const(cc.eval_b2), op0, T, T))),
                                            B.empty(),
                                            B.lam("h01", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, F), B.app(B.const(cc.eval_b2), op0, F, T)), lambda h01: B.app(B.const(d_coll_00_01), n, s1, r, neg, i, j, m, C, hgeom, huv, how, hnr2, hc, h01)),
                                            B.lam(
                                                "h_r", or_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, F), B.app(B.const(cc.eval_b2), op0, T, T)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, T), B.app(B.const(cc.eval_b2), op0, T, T))),
                                                lambda h_r: pr.or_elim(
                                                    B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, F), B.app(B.const(cc.eval_b2), op0, T, T)),
                                                    B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, T), B.app(B.const(cc.eval_b2), op0, T, T)),
                                                    B.empty(),
                                                    B.lam("h02", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, F), B.app(B.const(cc.eval_b2), op0, T, T)), lambda h02: B.app(B.const(d_coll_00_11), n, s1, r, neg, i, j, m, C, hgeom, huv, how, hnr2, hc, h02)),
                                                    B.lam("h12", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, F, T), B.app(B.const(cc.eval_b2), op0, T, T)), lambda h12: B.app(B.const(d_coll_01_11), n, s1, r, neg, i, j, m, C, hgeom, huv, how, hnr2, hc, h12)),
                                                    h_r,
                                                ),
                                            ),
                                            B.app(B.const(d_3wt_pigeon), op0),
                                        )
                                    )(B.fst(B.app(B.fst(C), B.zero()))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_mod3_unread_pm = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat())],
            lambda n, s1, r, neg, i, j: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_lt(i, n),
                    B.arrow(
                        pr.nat_lt(j, n),
                        B.arrow(
                            not_f(B.idf(B.nat(), i, j)),
                            B.arrow(
                                H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                B.arrow(
                                    pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                                    B.arrow(
                                        H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), j)),
                                        B.arrow(cc.computes(n, B.succ(s1), C, fn_m3(n, r, neg)), B.arrow(H.third_sig(n, i, j), B.empty())),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat())],
            lambda n, s1, r, neg, i, j: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, n),
                    lambda hi: B.lam(
                        "hj", pr.nat_lt(j, n),
                        lambda hj: B.lam(
                            "hij", not_f(B.idf(B.nat(), i, j)),
                            lambda hij: B.lam(
                                "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                lambda huv: B.lam(
                                    "how", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                                    lambda how: B.lam(
                                        "hnr2", H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), j)),
                                        lambda hnr2: B.lam(
                                            "hc", cc.computes(n, B.succ(s1), C, fn_m3(n, r, neg)),
                                            lambda hc: B.lam(
                                                "pm", H.third_sig(n, i, j),
                                                lambda pm: B.app(B.const(d_mod3_unread_m), n, s1, r, neg, i, j, B.fst(pm), C, B.app(B.const(H.d_geom3_of_pm), n, i, j, hi, hj, hij, pm), huv, how, hnr2, hc),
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

    # D1. Degenerate gate-0 continuation -> `kL` (ZERO `B.app(B.lam, d_del_deg_ex)`!)
    d_mod3_deg_res = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t())],
            lambda n1, s1, r, neg: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.arrow(gt.del_ex_res_ty(B.succ(n1), s1, fn_m3(B.succ(n1), r, neg), C), step_ty(B.succ(n1), B.succ(s1))),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t())],
            lambda n1, s1, r, neg: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.lam(
                    "res", gt.del_ex_res_ty(B.succ(n1), s1, fn_m3(B.succ(n1), r, neg), C),
                    lambda res: (
                        lambda n, C1, on, ev1: B.lam(
                            "kL", kl_ty(n, B.succ(s1)),
                            lambda kL: B.lam(
                                "_kR", kr_ty(n, B.succ(s1)),
                                lambda _kR: B.app(
                                    kL, s1, fn_m3(n, r, bool_xor(on, neg)), C1,
                                    B.pair(pr.nat_lt(s1, B.succ(s1)), B.zero(), B.app(B.const(rw.d_add_zero_r), B.succ(s1))),
                                    mk_fam_m3(n, r, bool_xor(on, neg)),
                                    B.lam("g", B.nat(), lambda g: lam_const(pr.nat_lt(g, s1), B.tt())),
                                    B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(n, s1, C1, x), bool_xor(on, bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x))), bool_xor(bool_xor(on, neg), B.app(B.const(cc.mod3_fn_d), n, r, x)), B.app(ev1, x), pr.sym(B.bool_t(), bool_xor(bool_xor(on, neg), B.app(B.const(cc.mod3_fn_d), n, r, x)), bool_xor(on, bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x))), B.app(B.const(rw.d_xor_assoc), on, neg, B.app(B.const(cc.mod3_fn_d), n, r, x))))),
                                ),
                            ),
                        )
                    )(B.succ(n1), B.fst(res), B.fst(B.snd(res)), B.fst(B.snd(B.snd(res)))),
                ),
            ),
        ),
    )

    d_mod3_on_deg = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t())],
            lambda n1, s1, r, neg: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.arrow(H.deg_c(B.app(B.fst(C), B.zero())), B.arrow(cc.computes(B.succ(n1), B.succ(s1), C, fn_m3(B.succ(n1), r, neg)), step_ty(B.succ(n1), B.succ(s1)))),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t())],
            lambda n1, s1, r, neg: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.lam(
                    "hdeg", H.deg_c(B.app(B.fst(C), B.zero())),
                    lambda hdeg: B.lam(
                        "hc", cc.computes(B.succ(n1), B.succ(s1), C, fn_m3(B.succ(n1), r, neg)),
                        lambda hc: (
                            lambda n: B.app(
                                B.const(d_mod3_deg_res), n1, s1, r, neg, C,
                                B.app(B.const(gt.d_del_deg_ex), n, s1, B.zero(), fn_m3(n, r, neg), C, pair_f(cc.computes(n, B.succ(s1), C, fn_m3(n, r, neg)), and_f(pr.nat_le(B.zero(), s1), H.deg_c(B.app(B.fst(C), B.zero()))), hc, pair_f(pr.nat_le(B.zero(), s1), H.deg_c(B.app(B.fst(C), B.zero())), B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)), hdeg))),
                            )
                        )(B.succ(n1)),
                    ),
                ),
            ),
        ),
    )

    # D2. Reader continuation -> `kR` (ZERO `B.app(B.lam, d_sub_del2_ex)`!)
    d_mod3_reader_res = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s2", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("v", B.nat())],
            lambda n1, s2, r, neg, v: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                lambda C: B.arrow(
                    pr.nat_lt(v, B.succ(n1)),
                    B.arrow(gt.sub_del2_res_ty(n1, s2, v, F, fn_m3(B.succ(n1), r, neg), C), step_ty(B.succ(n1), B.succ(B.succ(s2)))),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s2", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("v", B.nat())],
            lambda n1, s2, r, neg, v: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                lambda C: B.lam(
                    "hv", pr.nat_lt(v, B.succ(n1)),
                    lambda hv: B.lam(
                        "res", gt.sub_del2_res_ty(n1, s2, v, F, fn_m3(B.succ(n1), r, neg), C),
                        lambda res: (
                            lambda C3, on, ev3: B.lam(
                                "_kL", kl_ty(B.succ(n1), B.succ(B.succ(s2))),
                                lambda _kL: B.lam(
                                    "kR", kr_ty(B.succ(n1), B.succ(B.succ(s2))),
                                    lambda kR: B.app(
                                        kR, n1, B.nat_lit(1), B.nat_lit(2), s2, fn_m3(n1, r, bool_xor(on, neg)), C3,
                                        B.pair(pr.nat_lt(n1, B.succ(n1)), B.zero(), B.app(B.const(rw.d_add_zero_r), B.succ(n1))),
                                        B.app(B.const(H.d_add1_r), n1),
                                        B.app(B.const(H.d_add2_le), s2),
                                        B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)),
                                        mk_fam_m3(n1, r, bool_xor(on, neg)),
                                        B.lam("g", B.nat(), lambda g: lam_const(pr.nat_lt(g, s2), B.tt())),
                                        B.lam(
                                            "x", cc.assign_ty,
                                            lambda x: pr.trans(
                                                B.bool_t(),
                                                cc.eval_circuit(n1, s2, C3, x),
                                                bool_xor(on, bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n1, r, x))),
                                                bool_xor(bool_xor(on, neg), B.app(B.const(cc.mod3_fn_d), n1, r, x)),
                                                pr.trans(B.bool_t(), cc.eval_circuit(n1, s2, C3, x), bool_xor(on, bool_xor(neg, B.app(B.const(cc.mod3_fn_d), B.succ(n1), r, B.app(B.const(rw.d_insert_bit), x, v, F)))), bool_xor(on, bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n1, r, x))), B.app(ev3, x), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: bool_xor(on, bool_xor(neg, pr.eq_b(pr.mod3(u), pr.mod3(r))))), B.app(B.const(cc.hamming_wt_d), B.succ(n1), B.app(B.const(rw.d_insert_bit), x, v, F)), B.app(B.const(cc.hamming_wt_d), n1, x), B.app(B.const(rw.d_wt_insert_bit), x, F, n1, v, hv))),
                                                pr.sym(B.bool_t(), bool_xor(bool_xor(on, neg), B.app(B.const(cc.mod3_fn_d), n1, r, x)), bool_xor(on, bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n1, r, x))), B.app(B.const(rw.d_xor_assoc), on, neg, B.app(B.const(cc.mod3_fn_d), n1, r, x))),
                                            ),
                                        ),
                                    ),
                                ),
                            )
                        )(B.fst(res), B.fst(B.snd(res)), B.fst(B.snd(B.snd(res)))),
                    ),
                ),
            ),
        ),
    )

    d_mod3_on_reader = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("v", B.nat())],
            lambda n1, s1, r, neg, v: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_lt(v, B.succ(n1)),
                    B.arrow(
                        H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), v)),
                        B.arrow(
                            cc.computes(B.succ(n1), B.succ(s1), C, fn_m3(B.succ(n1), r, neg)),
                            B.arrow(H.has_reader1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), v)), step_ty(B.succ(n1), B.succ(s1))),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t()), ("v", B.nat())],
            lambda n1, s1, r, neg, v: B.nat_rec(
                B.lam("sv", B.nat(), lambda sv: B.pi("C", cc.circuit_ty(B.succ(n1), B.succ(sv)), lambda C: B.arrow(pr.nat_lt(v, B.succ(n1)), B.arrow(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), v)), B.arrow(cc.computes(B.succ(n1), B.succ(sv), C, fn_m3(B.succ(n1), r, neg)), B.arrow(H.has_reader1(B.fst(C), B.succ(sv), pr.add(B.nat_lit(2), v)), step_ty(B.succ(n1), B.succ(sv)))))))),
                B.lam("C", cc.circuit_ty(B.succ(n1), B.nat_lit(1)), lambda C: lam_const(pr.nat_lt(v, B.succ(n1)), lam_const(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), v)), lam_const(cc.computes(B.succ(n1), B.nat_lit(1), C, fn_m3(B.succ(n1), r, neg)), B.lam("pk", H.has_reader1(B.fst(C), B.nat_lit(1), pr.add(B.nat_lit(2), v)), lambda pk: exfalso_f(step_ty(B.succ(n1), B.nat_lit(1)), B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), B.zero(), B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), B.succ(B.fst(pk)), B.nat_lit(1), B.pair(pr.nat_le(B.nat_lit(2), B.succ(B.fst(pk))), B.fst(B.fst(B.fst(B.snd(pk)))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(B.nat_lit(1), B.fst(B.fst(B.fst(B.snd(pk))))), B.fst(pk), B.snd(B.fst(B.fst(B.snd(pk)))))), B.snd(B.fst(B.snd(pk)))))))))))),
                B.lam(
                    "s2", B.nat(),
                    lambda s2: lam_const(
                        B.pi("C", cc.circuit_ty(B.succ(n1), B.succ(s2)), lambda C: B.arrow(pr.nat_lt(v, B.succ(n1)), B.arrow(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), v)), B.arrow(cc.computes(B.succ(n1), B.succ(s2), C, fn_m3(B.succ(n1), r, neg)), B.arrow(H.has_reader1(B.fst(C), B.succ(s2), pr.add(B.nat_lit(2), v)), step_ty(B.succ(n1), B.succ(s2))))))),
                        B.lam(
                            "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                            lambda C: B.lam(
                                "hv", pr.nat_lt(v, B.succ(n1)),
                                lambda hv: B.lam(
                                    "hr0", H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), v)),
                                    lambda hr0: B.lam(
                                        "hc", cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, fn_m3(B.succ(n1), r, neg)),
                                        lambda hc: B.lam(
                                            "pk", H.has_reader1(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), v)),
                                            lambda pk: B.app(
                                                B.nat_rec(
                                                    B.lam("kv", B.nat(), lambda kv: B.arrow(and_f(and_f(pr.nat_le(B.nat_lit(1), kv), pr.nat_lt(kv, B.succ(B.succ(s2)))), H.reads_w(B.app(B.fst(C), kv), pr.add(B.nat_lit(2), v))), step_ty(B.succ(n1), B.succ(B.succ(s2))))),
                                                    B.lam("h0", and_f(and_f(pr.nat_le(B.nat_lit(1), B.zero()), pr.nat_lt(B.zero(), B.succ(B.succ(s2)))), H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), v))), lambda h0: exfalso_f(step_ty(B.succ(n1), B.succ(B.succ(s2))), B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.fst(B.fst(h0))))),
                                                    B.lam(
                                                        "k0", B.nat(),
                                                        lambda k0: lam_const(
                                                            B.arrow(and_f(and_f(pr.nat_le(B.nat_lit(1), k0), pr.nat_lt(k0, B.succ(B.succ(s2)))), H.reads_w(B.app(B.fst(C), k0), pr.add(B.nat_lit(2), v))), step_ty(B.succ(n1), B.succ(B.succ(s2)))),
                                                            B.lam(
                                                                "hks", and_f(and_f(pr.nat_le(B.nat_lit(1), B.succ(k0)), pr.nat_lt(B.succ(k0), B.succ(B.succ(s2)))), H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), v))),
                                                                lambda hks: B.app(
                                                                    B.const(d_mod3_reader_res), n1, s2, r, neg, v, C, hv,
                                                                    B.app(
                                                                        B.const(gt.d_sub_del2_ex), n1, s2, v, k0, F, fn_m3(B.succ(n1), r, neg), C,
                                                                        pair_f(
                                                                            cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, fn_m3(B.succ(n1), r, neg)),
                                                                            and_f(and_f(pr.nat_lt(v, B.succ(n1)), pr.nat_le(k0, s2)), and_f(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), v)), H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), v)))),
                                                                            hc,
                                                                            pair_f(and_f(pr.nat_lt(v, B.succ(n1)), pr.nat_le(k0, s2)), and_f(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), v)), H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), v))), pair_f(pr.nat_lt(v, B.succ(n1)), pr.nat_le(k0, s2), hv, B.app(B.const(pr.nat_le_pred_both_d), k0, s2, B.app(B.const(pr.nat_le_pred_both_d), B.succ(k0), B.succ(s2), B.snd(B.fst(hks))))), pair_f(H.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), v)), H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), v)), hr0, B.snd(hks))),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                    B.fst(pk),
                                                ),
                                                B.snd(pk),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
                s1,
            ),
        ),
    )

    # E. Main step for `n = succ n1`, `s = succ s1` (ZERO redexes!)
    d_mod3_step_ss = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t())],
            lambda n1, s1, r, neg: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.arrow(pr.nat_le(B.nat_lit(3), B.succ(n1)), B.arrow(cc.computes(B.succ(n1), B.succ(s1), C, fn_m3(B.succ(n1), r, neg)), step_ty(B.succ(n1), B.succ(s1)))),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s1", B.nat()), ("r", B.nat()), ("neg", B.bool_t())],
            lambda n1, s1, r, neg: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    lambda hn3: B.lam(
                        "hc", cc.computes(B.succ(n1), B.succ(s1), C, fn_m3(B.succ(n1), r, neg)),
                        lambda hc: (
                            lambda n: pr.or_elim(
                                H.deg_c(B.app(B.fst(C), B.zero())),
                                B.sigma("i", B.nat(), lambda i: B.sigma("j", B.nat(), lambda j: and_f(and_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), i, j)))), H.g0_vars(B.app(B.fst(C), B.zero()), i, j)))),
                                step_ty(n, B.succ(s1)),
                                B.lam("hdeg", H.deg_c(B.app(B.fst(C), B.zero())), lambda hdeg: B.app(B.const(d_mod3_on_deg), n1, s1, r, neg, C, hdeg, hc)),
                                B.lam(
                                    "pij", B.sigma("i", B.nat(), lambda i: B.sigma("j", B.nat(), lambda j: and_f(and_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), i, j)))), H.g0_vars(B.app(B.fst(C), B.zero()), i, j)))),
                                    lambda pij: (
                                        lambda i, j, hi, hj, hij, huv, hu0, hv0: pr.or_elim(
                                            pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)), pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))), step_ty(n, B.succ(s1)),
                                            B.lam("how_lt", pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)), lambda how_lt: exfalso_f(step_ty(n, B.succ(s1)), B.app(B.const(d_mod3_refute_p0), n, r, neg, hn3, B.app(B.const(gt.d_out_lt_to_s0), n, B.succ(s1), fn_m3(n, r, neg), C, pair_f(cc.computes(n, B.succ(s1), C, fn_m3(n, r, neg)), pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)), hc, how_lt))))),
                                            B.lam(
                                                "how_ge", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                                                lambda how_ge: pr.or_elim(
                                                    H.has_reader1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                                    H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                                    step_ty(n, B.succ(s1)),
                                                    B.lam("hex_i", H.has_reader1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)), lambda hex_i: B.app(B.const(d_mod3_on_reader), n1, s1, r, neg, i, C, hi, inl_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), hu0), hc, hex_i)),
                                                    B.lam(
                                                        "hnr_i", H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                                        lambda hnr_i: pr.or_elim(
                                                            H.has_reader1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), j)),
                                                            H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), j)),
                                                            step_ty(n, B.succ(s1)),
                                                            B.lam("hex_j", H.has_reader1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), j)), lambda hex_j: B.app(B.const(d_mod3_on_reader), n1, s1, r, neg, j, C, hj, inr_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), j)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), j)), hv0), hc, hex_j)),
                                                            B.lam("hnr_j", H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), j)), lambda hnr_j: exfalso_f(step_ty(n, B.succ(s1)), B.app(B.const(d_mod3_unread_pm), n, s1, r, neg, i, j, C, hi, hj, hij, huv, how_ge, B.app(B.const(H.d_nr1_to_nr2), B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), j), hnr_i, hnr_j), hc, B.app(B.const(gt.d_third_var), n, i, j, hn3)))),
                                                            B.app(B.const(gt.d_find_reader), B.fst(C), B.nat_lit(1), B.succ(s1), pr.add(B.nat_lit(2), j)),
                                                        ),
                                                    ),
                                                    B.app(B.const(gt.d_find_reader), B.fst(C), B.nat_lit(1), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                                ),
                                            ),
                                            B.app(B.const(ge.d_lt_or_ge), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)),
                                        )
                                    )(B.fst(pij), B.fst(B.snd(pij)), B.fst(B.fst(B.snd(B.snd(pij)))), B.fst(B.snd(B.fst(B.snd(B.snd(pij))))), B.snd(B.snd(B.fst(B.snd(B.snd(pij))))), B.snd(B.snd(B.snd(pij))), B.fst(B.snd(B.snd(B.snd(pij)))), B.snd(B.snd(B.snd(B.snd(pij))))),
                                ),
                                B.app(B.const(gt.d_split_g0), n, s1, C),
                            )
                        )(B.succ(n1)),
                    ),
                ),
            ),
        ),
    )

    # F. Assemble final `d_hstep_b2_mod3 : gk.hstep_ty(fam_mod3, basis_b2_d, 2, 1, 3, 3)`!
    hstep_ty = gk.hstep_ty(B.const(fam_mod3), B.const(cc.basis_b2_d), B.nat_lit(2), B.nat_lit(1), B.nat_lit(3), B.nat_lit(3))
    return sb.add_import_def(
        hstep_ty,
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
            lambda n, s, f: B.lam(
                "C", cc.circuit_ty(n, s),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), n),
                    lambda hn3: B.lam(
                        "hf", B.app(B.const(fam_mod3), n, f),
                        lambda hf: lam_const(
                            cc.in_basis(n, s, B.const(cc.basis_b2_d), C),
                            B.lam(
                                "hc", cc.computes(n, s, C, f),
                                lambda hc: (
                                    lambda r, neg, hf_eq: B.app(
                                        B.nat_rec(
                                            B.lam("nv", B.nat(), lambda nv: B.pi("sv", B.nat(), lambda sv: B.pi("Cv", cc.circuit_ty(nv, sv), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), nv), B.arrow(cc.computes(nv, sv, Cv, fn_m3(nv, r, neg)), step_ty(nv, sv)))))),
                                            B.lam("sv", B.nat(), lambda sv: B.lam("Cv", cc.circuit_ty(B.zero(), sv), lambda Cv: B.lam("h0", pr.nat_le(B.nat_lit(3), B.zero()), lambda h0: lam_const(cc.computes(B.zero(), sv, Cv, fn_m3(B.zero(), r, neg)), exfalso_f(step_ty(B.zero(), sv), B.app(B.const(pr.nat_not_succ_le_zero_d), B.nat_lit(2), h0)))))),
                                            B.lam(
                                                "n1", B.nat(),
                                                lambda n1: lam_const(
                                                    B.pi("sv", B.nat(), lambda sv: B.pi("Cv", cc.circuit_ty(n1, sv), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), n1), B.arrow(cc.computes(n1, sv, Cv, fn_m3(n1, r, neg)), step_ty(n1, sv))))),
                                                    B.lam(
                                                        "sv", B.nat(),
                                                        lambda sv: B.nat_rec(
                                                            B.lam("s_i", B.nat(), lambda s_i: B.pi("Cv", cc.circuit_ty(B.succ(n1), s_i), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), B.succ(n1)), B.arrow(cc.computes(B.succ(n1), s_i, Cv, fn_m3(B.succ(n1), r, neg)), step_ty(B.succ(n1), s_i))))),
                                                            B.lam("Cv", cc.circuit_ty(B.succ(n1), B.zero()), lambda Cv: B.lam("h3", pr.nat_le(B.nat_lit(3), B.succ(n1)), lambda h3: B.lam("hc0", cc.computes(B.succ(n1), B.zero(), Cv, fn_m3(B.succ(n1), r, neg)), lambda hc0: exfalso_f(step_ty(B.succ(n1), B.zero()), B.app(B.const(d_mod3_refute_s0), B.succ(n1), r, neg, Cv, h3, hc0))))),
                                                            B.lam("s1", B.nat(), lambda s1: lam_const(B.pi("Cv", cc.circuit_ty(B.succ(n1), s1), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), B.succ(n1)), B.arrow(cc.computes(B.succ(n1), s1, Cv, fn_m3(B.succ(n1), r, neg)), step_ty(B.succ(n1), s1)))), B.app(B.const(d_mod3_step_ss), n1, s1, r, neg))),
                                                            sv,
                                                        ),
                                                    ),
                                                ),
                                            ),
                                            n,
                                        ),
                                        s, C, hn3,
                                        B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(n, s, C, x), B.app(f, x), bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x)), B.app(hc, x), B.app(hf_eq, x))),
                                    )
                                )(B.fst(hf), B.fst(B.snd(hf)), B.snd(B.snd(hf))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )


# ---------------------------------------------------------------------------
# 3. Closed All-`n` Discharge for Unate `U2` `PARITY_n >= 3n - 3` (`U2`, `a=3, b=1, c=3, n0=3`)
# ---------------------------------------------------------------------------

def build_hstep_u2_par(gt: GateElimTools, fam_par: ImportHandle) -> ImportHandle:
    """Constructively prove `gk.hstep_ty(fam_par, basis_u2_d, 3, 1, 3, 3)` with ZERO axioms!"""
    assert gt.mode == "u2", f"build_hstep_u2_par requires mode='u2', got {gt.mode}"
    H = _ClosedHelpers(gt)
    sb, pr, cc, ge, gk, rw = gt.sb, gt.pr, gt.cc, gt.ge, gt.gk, gt.rw
    F, T = B.false_v(), B.true_v()
    cw_of = lambda b: bool_if(B.nat(), B.zero(), B.nat_lit(1), b)
    fn_par = lambda n, neg: B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x)))
    mk_fam_par = lambda n, neg: B.pair(
        B.app(B.const(fam_par), n, fn_par(n, neg)), neg,
        B.lam("x", cc.assign_ty, lambda x: B.refl_f(B.bool_t(), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x)))),
    )

    goal_r = lambda n, s: pr.nat_le(pr.mul(B.nat_lit(3), n), pr.add(pr.mul(B.nat_lit(1), s), B.nat_lit(3)))
    d_step_ty = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(B.nat(), B.sort_f(0))),
        B.lams([("n", B.nat()), ("s", B.nat())], lambda n, s: gk.step_cps(B.const(fam_par), B.const(cc.basis_u2_d), B.nat_lit(3), B.nat_lit(1), n, s, goal_r(n, s))),
    )
    step_ty = lambda n, s: B.app(B.const(d_step_ty), n, s)
    kl_ty = lambda n, s: B.pis([("s1", B.nat()), ("f1", cc.boolfn_ty)], lambda s1, f1: B.pi("C1", cc.circuit_ty(n, s1), lambda C1: B.arrow(pr.nat_lt(s1, s), B.arrow(B.app(B.const(fam_par), n, f1), B.arrow(cc.in_basis(n, s1, B.const(cc.basis_u2_d), C1), B.arrow(cc.computes(n, s1, C1, f1), goal_r(n, s)))))))
    kr_ty = lambda n, s: B.pis([("n1", B.nat()), ("dv", B.nat()), ("dg", B.nat()), ("s1", B.nat()), ("f1", cc.boolfn_ty)], lambda n1, dv, dg, s1, f1: B.pi("C1", cc.circuit_ty(n1, s1), lambda C1: B.arrow(pr.nat_lt(n1, n), B.arrow(B.idf(B.nat(), pr.add(n1, dv), n), B.arrow(pr.nat_le(pr.add(s1, dg), s), B.arrow(pr.nat_le(pr.mul(B.nat_lit(3), dv), pr.mul(B.nat_lit(1), dg)), B.arrow(B.app(B.const(fam_par), n1, f1), B.arrow(cc.in_basis(n1, s1, B.const(cc.basis_u2_d), C1), B.arrow(cc.computes(n1, s1, C1, f1), goal_r(n, s))))))))))

    # 1. Tiny Bool / Nat / remap_w helpers
    d_xor_inj = sb.add_import_def(
        B.pis([("neg", B.bool_t()), ("a", B.bool_t()), ("b", B.bool_t())], lambda neg, a, b: B.arrow(B.idf(B.bool_t(), bool_xor(neg, a), bool_xor(neg, b)), B.idf(B.bool_t(), a, b))),
        B.lams(
            [("neg", B.bool_t()), ("a", B.bool_t()), ("b", B.bool_t())],
            lambda neg, a, b: B.bool_rec(
                B.lam("nv", B.bool_t(), lambda nv: B.arrow(B.idf(B.bool_t(), bool_xor(nv, a), bool_xor(nv, b)), B.idf(B.bool_t(), a, b))),
                B.lam("h", B.idf(B.bool_t(), a, b), lambda h: h),
                B.lam(
                    "h", B.idf(B.bool_t(), bool_not(a), bool_not(b)),
                    lambda h: B.app(
                        B.bool_rec(
                            B.lam("av", B.bool_t(), lambda av: B.arrow(B.idf(B.bool_t(), bool_not(av), bool_not(b)), B.idf(B.bool_t(), av, b))),
                            B.bool_rec(
                                B.lam("bv", B.bool_t(), lambda bv: B.arrow(B.idf(B.bool_t(), T, bool_not(bv)), B.idf(B.bool_t(), F, bv))),
                                lam_const(B.idf(B.bool_t(), T, T), B.refl_f(B.bool_t(), F)),
                                B.lam("htf", B.idf(B.bool_t(), T, F), lambda htf: exfalso_f(B.idf(B.bool_t(), F, T), pr.true_ne_false(htf))),
                                b,
                            ),
                            B.bool_rec(
                                B.lam("bv", B.bool_t(), lambda bv: B.arrow(B.idf(B.bool_t(), F, bool_not(bv)), B.idf(B.bool_t(), T, bv))),
                                B.lam("hft", B.idf(B.bool_t(), F, T), lambda hft: exfalso_f(B.idf(B.bool_t(), T, F), pr.false_ne_true(hft))),
                                lam_const(B.idf(B.bool_t(), F, F), B.refl_f(B.bool_t(), T)),
                                b,
                            ),
                            a,
                        ),
                        h,
                    ),
                ),
                neg,
            ),
        ),
    )

    d_xor_f_r = sb.add_import_def(
        B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), bool_xor(a, F), a)),
        B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), bool_xor(av, F), av)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T), a)),
    )
    d_xor_t_r = sb.add_import_def(
        B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), bool_xor(a, T), bool_not(a))),
        B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), bool_xor(av, T), bool_not(av))), B.refl_f(B.bool_t(), T), B.refl_f(B.bool_t(), F), a)),
    )
    d_bool_odd = sb.add_import_def(
        B.arrow(B.nat(), B.bool_t()),
        B.lam("w", B.nat(), lambda w: B.nat_rec(lam_const(B.nat(), B.bool_t()), F, B.lam("_k", B.nat(), lambda _: B.lam("acc", B.bool_t(), lambda acc: bool_not(acc))), w)),
    )
    d_par_of_wt = sb.add_import_def(
        B.pis([("n", B.nat()), ("x", cc.assign_ty)], lambda n, x: B.idf(B.bool_t(), B.app(B.const(cc.parity_fn_d), n, x), B.app(B.const(d_bool_odd), B.app(B.const(cc.hamming_wt_d), n, x)))),
        B.lams(
            [("n", B.nat()), ("x", cc.assign_ty)],
            lambda n, x: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(B.const(cc.parity_fn_d), k, x), B.app(B.const(d_bool_odd), B.app(B.const(cc.hamming_wt_d), k, x)))),
                B.refl_f(B.bool_t(), F),
                B.lam(
                    "k", B.nat(),
                    lambda k: B.lam(
                        "ih", B.idf(B.bool_t(), B.app(B.const(cc.parity_fn_d), k, x), B.app(B.const(d_bool_odd), B.app(B.const(cc.hamming_wt_d), k, x))),
                        lambda ih: pr.trans(
                            B.bool_t(),
                            bool_xor(B.app(B.const(cc.parity_fn_d), k, x), B.app(x, k)),
                            bool_xor(B.app(B.const(d_bool_odd), B.app(B.const(cc.hamming_wt_d), k, x)), B.app(x, k)),
                            B.app(B.const(d_bool_odd), bool_if(B.nat(), B.app(B.const(cc.hamming_wt_d), k, x), B.succ(B.app(B.const(cc.hamming_wt_d), k, x)), B.app(x, k))),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: bool_xor(a, B.app(x, k))), B.app(B.const(cc.parity_fn_d), k, x), B.app(B.const(d_bool_odd), B.app(B.const(cc.hamming_wt_d), k, x)), ih),
                            B.bool_rec(
                                B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), bool_xor(B.app(B.const(d_bool_odd), B.app(B.const(cc.hamming_wt_d), k, x)), b), B.app(B.const(d_bool_odd), bool_if(B.nat(), B.app(B.const(cc.hamming_wt_d), k, x), B.succ(B.app(B.const(cc.hamming_wt_d), k, x)), b)))),
                                B.app(B.const(d_xor_f_r), B.app(B.const(d_bool_odd), B.app(B.const(cc.hamming_wt_d), k, x))),
                                B.app(B.const(d_xor_t_r), B.app(B.const(d_bool_odd), B.app(B.const(cc.hamming_wt_d), k, x))),
                                B.app(x, k),
                            ),
                        ),
                    ),
                ),
                n,
            ),
        ),
    )

    # `d_par_eq_of_wt`: `hamming_wt n x = w -> parity n x = bool_odd w`
    d_par_eq_of_wt = sb.add_import_def(
        B.pis([("n", B.nat()), ("x", cc.assign_ty), ("w", B.nat())], lambda n, x, w: B.arrow(B.idf(B.nat(), B.app(B.const(cc.hamming_wt_d), n, x), w), B.idf(B.bool_t(), B.app(B.const(cc.parity_fn_d), n, x), B.app(B.const(d_bool_odd), w)))),
        B.lams([("n", B.nat()), ("x", cc.assign_ty), ("w", B.nat())], lambda n, x, w: B.lam("hw", B.idf(B.nat(), B.app(B.const(cc.hamming_wt_d), n, x), w), lambda hw: pr.trans(B.bool_t(), B.app(B.const(cc.parity_fn_d), n, x), B.app(B.const(d_bool_odd), B.app(B.const(cc.hamming_wt_d), n, x)), B.app(B.const(d_bool_odd), w), B.app(B.const(d_par_of_wt), n, x), pr.cong(B.nat(), B.bool_t(), B.const(d_bool_odd), B.app(B.const(cc.hamming_wt_d), n, x), w, hw)))),
    )

    # `d_par_refute_const`: for ANY `n1`, `neg`, `b`, `(∀ x, neg ^ parity (succ n1) x = b) -> Empty`!
    a_allF = sb.add_import_def(cc.assign_ty, lam_const(B.nat(), F))
    a_only0 = sb.add_import_def(cc.assign_ty, B.lam("k", B.nat(), lambda k: pr.eq_b(k, B.zero())))
    d_par_allF = sb.add_import_def(
        B.pi("n", B.nat(), lambda n: B.idf(B.bool_t(), B.app(B.const(cc.parity_fn_d), n, B.const(a_allF)), F)),
        B.lam("n", B.nat(), lambda n: B.nat_rec(B.lam("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(B.const(cc.parity_fn_d), k, B.const(a_allF)), F)), B.refl_f(B.bool_t(), F), B.lam("k", B.nat(), lambda k: B.lam("ih", B.idf(B.bool_t(), B.app(B.const(cc.parity_fn_d), k, B.const(a_allF)), F), lambda ih: pr.trans(B.bool_t(), bool_xor(B.app(B.const(cc.parity_fn_d), k, B.const(a_allF)), F), bool_xor(F, F), F, pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(u, F)), B.app(B.const(cc.parity_fn_d), k, B.const(a_allF)), F, ih), B.refl_f(B.bool_t(), F)))), n)),
    )
    d_par_only0 = sb.add_import_def(
        B.pi("n1", B.nat(), lambda n1: B.idf(B.bool_t(), B.app(B.const(cc.parity_fn_d), B.succ(n1), B.const(a_only0)), T)),
        B.lam("n1", B.nat(), lambda n1: B.nat_rec(B.lam("k", B.nat(), lambda k: B.idf(B.bool_t(), B.app(B.const(cc.parity_fn_d), B.succ(k), B.const(a_only0)), T)), B.refl_f(B.bool_t(), T), B.lam("k", B.nat(), lambda k: B.lam("ih", B.idf(B.bool_t(), B.app(B.const(cc.parity_fn_d), B.succ(k), B.const(a_only0)), T), lambda ih: pr.trans(B.bool_t(), bool_xor(B.app(B.const(cc.parity_fn_d), B.succ(k), B.const(a_only0)), F), bool_xor(T, F), T, pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(u, F)), B.app(B.const(cc.parity_fn_d), B.succ(k), B.const(a_only0)), T, ih), B.refl_f(B.bool_t(), T)))), n1)),
    )
    d_par_refute_const = sb.add_import_def(
        B.pis([("n1", B.nat()), ("neg", B.bool_t()), ("b", B.bool_t())], lambda n1, neg, b: B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.succ(n1), x)), b)), B.empty())),
        B.lams(
            [("n1", B.nat()), ("neg", B.bool_t()), ("b", B.bool_t())],
            lambda n1, neg, b: B.lam(
                "hconst", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.succ(n1), x)), b)),
                lambda hconst: pr.false_ne_true(
                    B.app(
                        B.const(d_xor_inj), neg, F, T,
                        pr.trans(
                            B.bool_t(), bool_xor(neg, F), b, bool_xor(neg, T),
                            pr.trans(B.bool_t(), bool_xor(neg, F), bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.succ(n1), B.const(a_allF))), b, pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(neg, u)), F, B.app(B.const(cc.parity_fn_d), B.succ(n1), B.const(a_allF)), pr.sym(B.bool_t(), B.app(B.const(cc.parity_fn_d), B.succ(n1), B.const(a_allF)), F, B.app(B.const(d_par_allF), B.succ(n1)))), B.app(hconst, B.const(a_allF))),
                            pr.trans(B.bool_t(), b, bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.succ(n1), B.const(a_only0))), bool_xor(neg, T), pr.sym(B.bool_t(), bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.succ(n1), B.const(a_only0))), b, B.app(hconst, B.const(a_only0))), pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(neg, u)), B.app(B.const(cc.parity_fn_d), B.succ(n1), B.const(a_only0)), T, B.app(B.const(d_par_only0), n1))),
                        ),
                    )
                ),
            ),
        ),
    )

    # 2. Refute `s = 0` for `fn_par n neg` whenever `3 <= n` (+ continuation for `out_w < 2 + n`)
    d_par_refute_s0 = sb.add_import_def(
        B.pis([("n", B.nat()), ("neg", B.bool_t())], lambda n, neg: B.pi("C", cc.circuit_ty(n, B.zero()), lambda C: B.arrow(pr.nat_le(B.nat_lit(3), n), B.arrow(cc.computes(n, B.zero(), C, fn_par(n, neg)), B.empty())))),
        B.lams(
            [("n", B.nat()), ("neg", B.bool_t())],
            lambda n, neg: B.lam(
                "C", cc.circuit_ty(n, B.zero()),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), n),
                    lambda hn3: B.lam(
                        "hc", cc.computes(n, B.zero(), C, fn_par(n, neg)),
                        lambda hc: (
                            lambda h0, h1: (
                                lambda hh012, hh102, fp: (
                                    lambda a0, a1, b0, b1: (
                                        lambda mk_e: B.app(B.const(gk.d_size0_not_2essential), n, fp, B.zero(), B.nat_lit(1), C, H.ne_01, mk_e(B.zero(), B.zero(), B.nat_lit(1), a0, a1, hh012), mk_e(B.nat_lit(1), B.nat_lit(1), B.zero(), b0, b1, hh102), hc)
                                    )(
                                        lambda ve, v0, v1, xa, xb, hgm: B.pair(
                                            H.ess_var(fp, ve), xa,
                                            B.pair(
                                                B.sigma("y", cc.assign_ty, lambda y: and_f(H.diff_only(ve, xa, y), not_f(B.idf(B.bool_t(), B.app(fp, xa), B.app(fp, y))))),
                                                xb,
                                                pair_f(
                                                    H.diff_only(ve, xa, xb), not_f(B.idf(B.bool_t(), B.app(fp, xa), B.app(fp, xb))),
                                                    B.app(B.const(H.d_a3_off_i), v0, v1, B.nat_lit(2), F, T, F, F),
                                                    B.lam("heq", B.idf(B.bool_t(), B.app(fp, xa), B.app(fp, xb)), lambda heq: pr.false_ne_true(pr.trans(B.bool_t(), F, B.app(B.const(cc.parity_fn_d), n, xa), T, pr.sym(B.bool_t(), B.app(B.const(cc.parity_fn_d), n, xa), F, B.app(B.const(d_par_eq_of_wt), n, xa, B.zero(), B.app(B.const(gt.d_wt_assign3), n, v0, v1, B.nat_lit(2), F, F, F, hgm))), pr.trans(B.bool_t(), B.app(B.const(cc.parity_fn_d), n, xa), B.app(B.const(cc.parity_fn_d), n, xb), T, B.app(B.const(d_xor_inj), neg, B.app(B.const(cc.parity_fn_d), n, xa), B.app(B.const(cc.parity_fn_d), n, xb), heq), B.app(B.const(d_par_eq_of_wt), n, xb, B.nat_lit(1), B.app(B.const(gt.d_wt_assign3), n, v0, v1, B.nat_lit(2), T, F, F, hgm)))))),
                                                ),
                                            ),
                                        )
                                    )
                                )(
                                    B.app(B.const(gt.d_assign3), B.zero(), B.nat_lit(1), B.nat_lit(2), F, F, F),
                                    B.app(B.const(gt.d_assign3), B.zero(), B.nat_lit(1), B.nat_lit(2), T, F, F),
                                    B.app(B.const(gt.d_assign3), B.nat_lit(1), B.zero(), B.nat_lit(2), F, F, F),
                                    B.app(B.const(gt.d_assign3), B.nat_lit(1), B.zero(), B.nat_lit(2), T, F, F),
                                )
                            )(
                                B.app(B.const(H.d_mk_geom3), n, B.zero(), B.nat_lit(1), B.nat_lit(2), h0, h1, hn3, H.ne_01, H.ne_20, H.ne_21),
                                B.app(B.const(H.d_mk_geom3), n, B.nat_lit(1), B.zero(), B.nat_lit(2), h1, h0, hn3, H.ne_10, H.ne_21, H.ne_20),
                                fn_par(n, neg),
                            )
                        )(
                            B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.nat_lit(3), n, pr.nat_le_const(1, 3), hn3),
                            B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), B.nat_lit(3), n, pr.nat_le_const(2, 3), hn3),
                        ),
                    ),
                ),
            ),
        ),
    )
    d_par_refute_p0 = sb.add_import_def(
        B.pis([("n", B.nat()), ("neg", B.bool_t())], lambda n, neg: B.arrow(pr.nat_le(B.nat_lit(3), n), B.arrow(B.sigma("C0", cc.circuit_ty(n, B.zero()), lambda C0: cc.computes(n, B.zero(), C0, fn_par(n, neg))), B.empty()))),
        B.lams([("n", B.nat()), ("neg", B.bool_t())], lambda n, neg: B.lam("hn3", pr.nat_le(B.nat_lit(3), n), lambda hn3: B.lam("p0", B.sigma("C0", cc.circuit_ty(n, B.zero()), lambda C0: cc.computes(n, B.zero(), C0, fn_par(n, neg))), lambda p0: B.app(B.const(d_par_refute_s0), n, neg, B.fst(p0), hn3, B.snd(p0))))),
    )

    # 3. `d_u2_op_split`: Classify every `op in BasisU2` into:
    #    - Left (unary/const): `Sigma (sel : Nat), Sigma (rn : Bool), (sel=0 -> const rn) \/ ...` -> EVEN SIMPLER:
    #      `(∀ a b, eval_b2 op a b = eval_b2 op F F) \/ (∀ a b, eval_b2 op a b = bool_xor (fst (fst op)) a) \/ (∀ a b, eval_b2 op a b = bool_xor (fst (fst op)) b)`
    #    - Right (8 genuine AND/OR-type U2 gates):
    #      `Sigma (bi ci bj cj : Bool), (∀ y, eval_b2 op bi y = ci) /\ (∀ x, eval_b2 op x bj = cj)`!
    un_ty = lambda op: or_f(
        B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, b), B.fst(B.fst(op)))),
        or_f(
            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, b), bool_xor(B.fst(B.fst(op)), a))),
            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, a, b), bool_xor(B.fst(B.fst(op)), b))),
        ),
    )
    gen_ty = lambda op: B.sigma(
        "bi", B.bool_t(),
        lambda bi: B.sigma(
            "ci", B.bool_t(),
            lambda ci: B.sigma(
                "bj", B.bool_t(),
                lambda bj: B.sigma(
                    "cj", B.bool_t(),
                    lambda cj: and_f(
                        B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bi, y), ci)),
                        B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, x, bj), cj)),
                    ),
                ),
            ),
        ),
    )
    d_un_ty = sb.add_import_def(B.arrow(cc.op_b2_ty, B.sort_f(0)), B.lam("op", cc.op_b2_ty, un_ty))
    d_gen_ty = sb.add_import_def(B.arrow(cc.op_b2_ty, B.sort_f(0)), B.lam("op", cc.op_b2_ty, gen_ty))

    def _mk_u2_op_split(op: Expr, hu2: Expr) -> Expr:
        t00, t01, t10, t11 = B.fst(B.fst(op)), B.snd(B.fst(op)), B.fst(B.snd(op)), B.snd(B.snd(op))
        mk_op = lambda a, b, c, d: pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), a, b), pair_f(B.bool_t(), B.bool_t(), c, d))
        bf = lambda bit: T if bit else F

        def leaf(a: int, b: int, c: int, d: int) -> Expr:
            ea, eb, ec, ed = bf(a), bf(b), bf(c), bf(d)
            oe = mk_op(ea, eb, ec, ed)
            ut = B.app(B.const(d_un_ty), oe)
            gt_ = B.app(B.const(d_gen_ty), oe)
            if (a, b, c, d) == (0, 1, 1, 0):
                return B.lam("hu", B.app(B.const(cc.basis_u2_d), oe), lambda hu: exfalso_f(or_f(ut, gt_), B.app(B.fst(hu), B.refl_f(cc.op_b2_ty, cc.op_xor))))
            if (a, b, c, d) == (1, 0, 0, 1):
                return B.lam("hu", B.app(B.const(cc.basis_u2_d), oe), lambda hu: exfalso_f(or_f(ut, gt_), B.app(B.snd(hu), B.refl_f(cc.op_b2_ty, cc.op_xnor))))
            u_const = B.pis([("x", B.bool_t()), ("y", B.bool_t())], lambda x, y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, x, y), ea))
            u_x = B.pis([("x", B.bool_t()), ("y", B.bool_t())], lambda x, y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, x, y), bool_xor(ea, x)))
            u_y = B.pis([("x", B.bool_t()), ("y", B.bool_t())], lambda x, y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, x, y), bool_xor(ea, y)))
            if a == b == c == d:
                pf = B.lams([("x", B.bool_t()), ("y", B.bool_t())], lambda x, y: B.bool_rec(B.lam("xv", B.bool_t(), lambda xv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, xv, y), ea)), B.bool_rec(B.lam("yv", B.bool_t(), lambda yv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, F, yv), ea)), B.refl_f(B.bool_t(), ea), B.refl_f(B.bool_t(), ea), y), B.bool_rec(B.lam("yv", B.bool_t(), lambda yv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, T, yv), ea)), B.refl_f(B.bool_t(), ea), B.refl_f(B.bool_t(), ea), y), x))
                return lam_const(B.app(B.const(cc.basis_u2_d), oe), inl_f(ut, gt_, inl_f(u_const, or_f(u_x, u_y), pf)))
            if a == b and c == d:
                pf = B.lams([("x", B.bool_t()), ("y", B.bool_t())], lambda x, y: B.bool_rec(B.lam("xv", B.bool_t(), lambda xv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, xv, y), bool_xor(ea, xv))), B.bool_rec(B.lam("yv", B.bool_t(), lambda yv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, F, yv), ea)), B.refl_f(B.bool_t(), ea), B.refl_f(B.bool_t(), ea), y), B.bool_rec(B.lam("yv", B.bool_t(), lambda yv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, T, yv), ec)), B.refl_f(B.bool_t(), ec), B.refl_f(B.bool_t(), ec), y), x))
                return lam_const(B.app(B.const(cc.basis_u2_d), oe), inl_f(ut, gt_, inr_f(u_const, or_f(u_x, u_y), inl_f(u_x, u_y, pf))))
            if a == c and b == d:
                pf = B.lams([("x", B.bool_t()), ("y", B.bool_t())], lambda x, y: B.bool_rec(B.lam("xv", B.bool_t(), lambda xv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, xv, y), bool_xor(ea, y))), B.bool_rec(B.lam("yv", B.bool_t(), lambda yv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, F, yv), bool_xor(ea, yv))), B.refl_f(B.bool_t(), ea), B.refl_f(B.bool_t(), eb), y), B.bool_rec(B.lam("yv", B.bool_t(), lambda yv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, T, yv), bool_xor(ea, yv))), B.refl_f(B.bool_t(), ea), B.refl_f(B.bool_t(), eb), y), x))
                return lam_const(B.app(B.const(cc.basis_u2_d), oe), inl_f(ut, gt_, inr_f(u_const, or_f(u_x, u_y), inr_f(u_x, u_y, pf))))
            # Genuine 8 AND/OR-type U2 gates: find constant row (bi, ci) and constant column (bj, cj)!
            if a == b:
                bi_v, ci_v = 0, a
            else:
                assert c == d
                bi_v, ci_v = 1, c
            if a == c:
                bj_v, cj_v = 0, a
            else:
                assert b == d
                bj_v, cj_v = 1, b
            bi_e, ci_e, bj_e, cj_e = bf(bi_v), bf(ci_v), bf(bj_v), bf(cj_v)
            p_row = B.lam("y", B.bool_t(), lambda y: B.bool_rec(B.lam("yv", B.bool_t(), lambda yv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, bi_e, yv), ci_e)), B.refl_f(B.bool_t(), ci_e), B.refl_f(B.bool_t(), ci_e), y))
            p_col = B.lam("x", B.bool_t(), lambda x: B.bool_rec(B.lam("xv", B.bool_t(), lambda xv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, xv, bj_e), cj_e)), B.refl_f(B.bool_t(), cj_e), B.refl_f(B.bool_t(), cj_e), x))
            p_body = pair_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, bi_e, y), ci_e)), B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, x, bj_e), cj_e)), p_row, p_col)
            s3 = B.pair(B.sigma("cj", B.bool_t(), lambda cj: and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, bi_e, y), ci_e)), B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, x, bj_e), cj)))), cj_e, p_body)
            s2 = B.pair(B.sigma("bj", B.bool_t(), lambda bj: B.sigma("cj", B.bool_t(), lambda cj: and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, bi_e, y), ci_e)), B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, x, bj), cj))))), bj_e, s3)
            s1 = B.pair(B.sigma("ci", B.bool_t(), lambda ci: B.sigma("bj", B.bool_t(), lambda bj: B.sigma("cj", B.bool_t(), lambda cj: and_f(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, bi_e, y), ci)), B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), oe, x, bj), cj)))))), ci_e, s2)
            s0 = B.pair(gen_ty(oe), bi_e, s1)
            return lam_const(B.app(B.const(cc.basis_u2_d), oe), inr_f(ut, gt_, s0))

        def rec4(depth: int, vals: list, bits: list) -> Expr:
            if depth == 4:
                return leaf(bits[0], bits[1], bits[2], bits[3])
            scrut = (t00, t01, t10, t11)[depth]
            def mot(xv: Expr) -> Expr:
                cur = vals + [xv] + list((t00, t01, t10, t11)[depth + 1 :])
                oc = mk_op(cur[0], cur[1], cur[2], cur[3])
                return B.arrow(B.app(B.const(cc.basis_u2_d), oc), or_f(B.app(B.const(d_un_ty), oc), B.app(B.const(d_gen_ty), oc)))
            return B.bool_rec(B.lam(f"b{depth}", B.bool_t(), mot), rec4(depth + 1, vals + [F], bits + [0]), rec4(depth + 1, vals + [T], bits + [1]), scrut)

        return B.app(rec4(0, [], []), hu2)

    d_u2_op_split = sb.add_import_def(
        B.pi("op", cc.op_b2_ty, lambda op: B.arrow(B.app(B.const(cc.basis_u2_d), op), or_f(B.app(B.const(d_un_ty), op), B.app(B.const(d_gen_ty), op)))),
        B.lam("op", cc.op_b2_ty, lambda op: B.lam("hu", B.app(B.const(cc.basis_u2_d), op), lambda hu: _mk_u2_op_split(op, hu))),
    )

    # 4. Continuations for `kL` (from `del_ex_res_ty` or dead gate!)
    d_u2_kl_res = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t())],
            lambda n, s1, neg: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), B.arrow(gt.del_ex_res_ty(n, s1, fn_par(n, neg), C), step_ty(n, B.succ(s1)))),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t())],
            lambda n, s1, neg: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hb", cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C),
                    lambda hb: B.lam(
                        "res", gt.del_ex_res_ty(n, s1, fn_par(n, neg), C),
                        lambda res: (
                            lambda C1, on, ev1, u2_1: B.lam(
                                "kL", kl_ty(n, B.succ(s1)),
                                lambda kL: B.lam(
                                    "_kR", kr_ty(n, B.succ(s1)),
                                    lambda _kR: B.app(
                                        kL, s1, fn_par(n, bool_xor(on, neg)), C1,
                                        B.pair(pr.nat_lt(s1, B.succ(s1)), B.zero(), B.app(B.const(rw.d_add_zero_r), B.succ(s1))),
                                        mk_fam_par(n, bool_xor(on, neg)),
                                        B.app(u2_1, hb),
                                        B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(n, s1, C1, x), bool_xor(on, bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x))), bool_xor(bool_xor(on, neg), B.app(B.const(cc.parity_fn_d), n, x)), B.app(ev1, x), pr.sym(B.bool_t(), bool_xor(bool_xor(on, neg), B.app(B.const(cc.parity_fn_d), n, x)), bool_xor(on, bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x))), B.app(B.const(rw.d_xor_assoc), on, neg, B.app(B.const(cc.parity_fn_d), n, x))))),
                                    ),
                                ),
                            )
                        )(B.fst(res), B.fst(B.snd(res)), B.fst(B.snd(B.snd(res))), B.snd(B.snd(B.snd(res)))),
                    ),
                ),
            ),
        ),
    )

    d_u2_on_deg = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t())],
            lambda n, s1, neg: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(H.deg_c(B.app(B.fst(C), B.zero())), B.arrow(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(n, B.succ(s1), C, fn_par(n, neg)), step_ty(n, B.succ(s1))))),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t())],
            lambda n, s1, neg: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hdeg", H.deg_c(B.app(B.fst(C), B.zero())),
                    lambda hdeg: B.lam(
                        "hb", cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C),
                        lambda hb: B.lam(
                            "hc", cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                            lambda hc: B.app(
                                B.const(d_u2_kl_res), n, s1, neg, C, hb,
                                B.app(B.const(gt.d_del_deg_ex), n, s1, B.zero(), fn_par(n, neg), C, pair_f(cc.computes(n, B.succ(s1), C, fn_par(n, neg)), and_f(pr.nat_le(B.zero(), s1), H.deg_c(B.app(B.fst(C), B.zero()))), hc, pair_f(pr.nat_le(B.zero(), s1), H.deg_c(B.app(B.fst(C), B.zero())), B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)), hdeg))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Handle unary/constant `op0` at gate 0 -> `gt.d_del_ex_core` -> `d_u2_kl_res`!
    d_eval_wn_f = sb.add_import_def(
        B.pis([("tbl", rw.tbl_ty), ("w", B.nat())], lambda tbl, w: B.idf(B.bool_t(), B.app(B.const(rw.d_eval_wn), tbl, w, F), B.app(tbl, w))),
        B.lams([("tbl", rw.tbl_ty), ("w", B.nat())], lambda tbl, w: B.refl_f(B.bool_t(), B.app(tbl, w))),
    )
    d_eval_wn_xor = sb.add_import_def(
        B.pis([("tbl", rw.tbl_ty), ("w", B.nat()), ("rn", B.bool_t())], lambda tbl, w, rn: B.idf(B.bool_t(), bool_xor(rn, B.app(tbl, w)), B.app(B.const(rw.d_eval_wn), tbl, w, rn))),
        B.lams([("tbl", rw.tbl_ty), ("w", B.nat()), ("rn", B.bool_t())], lambda tbl, w, rn: B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), bool_xor(b, B.app(tbl, w)), B.app(B.const(rw.d_eval_wn), tbl, w, b))), B.refl_f(B.bool_t(), B.app(tbl, w)), B.refl_f(B.bool_t(), bool_not(B.app(tbl, w))), rn)),
    )
    d_eval_init_cw = sb.add_import_def(
        B.pis([("x", cc.assign_ty), ("b", B.bool_t())], lambda x, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x, cw_of(b)), b)),
        B.lams([("x", cc.assign_ty), ("b", B.bool_t())], lambda x, b: B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x, cw_of(bv)), bv)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T), b)),
    )

    d_u2_del0_pack = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n, s1, neg, rw_w, rn: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, B.zero()))),
                    B.arrow(
                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.zero()), rw_w, rn))),
                        B.arrow(cc.computes(n, B.succ(s1), C, fn_par(n, neg)), gt.del_ex_res_ty(n, s1, fn_par(n, neg), C)),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n, s1, neg, rw_w, rn: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hrw", pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, B.zero()))),
                    lambda hrw: B.lam(
                        "hkeq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.zero()), rw_w, rn))),
                        lambda hkeq: B.lam(
                            "hc", cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                            lambda hc: (
                                lambda tw0, hh: B.app(
                                    B.const(gt.d_pack_del_ex), n, s1, fn_par(n, neg), C,
                                    B.app(B.const(gt.d_mk_del_ckt), n, s1, B.zero(), rw_w, rn, C, hh),
                                    B.snd(B.app(B.const(rw.d_remap_w), tw0, rw_w, rn, B.fst(B.snd(C)))),
                                    B.app(B.const(gt.d_del_ev_f), n, s1, B.zero(), rw_w, rn, fn_par(n, neg), C, hh, hkeq, hc),
                                    B.app(B.const(gt.d_del_bas_on_mk), n, s1, B.zero(), rw_w, rn, C, hh),
                                )
                            )(pr.add(B.nat_lit(2), pr.add(n, B.zero())), pair_f(pr.nat_le(B.zero(), s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)), hrw)),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_u2_del0_kl = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n, s1, neg, rw_w, rn: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, B.zero()))),
                    B.arrow(
                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.zero()), rw_w, rn))),
                        B.arrow(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(n, B.succ(s1), C, fn_par(n, neg)), step_ty(n, B.succ(s1)))),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n, s1, neg, rw_w, rn: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hrw", pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, B.zero()))),
                    lambda hrw: B.lam(
                        "hkeq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.zero()), rw_w, rn))),
                        lambda hkeq: B.lam(
                            "hb", cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C),
                            lambda hb: B.lam(
                                "hc", cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                lambda hc: B.app(B.const(d_u2_kl_res), n, s1, neg, C, hb, B.app(B.const(d_u2_del0_pack), n, s1, neg, rw_w, rn, C, hrw, hkeq, hc)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_u2_on_unary = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t())],
            lambda n, s1, neg: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    B.app(B.const(d_un_ty), B.fst(B.app(B.fst(C), B.zero()))),
                    B.arrow(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(n, B.succ(s1), C, fn_par(n, neg)), step_ty(n, B.succ(s1)))),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t())],
            lambda n, s1, neg: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hun", B.app(B.const(d_un_ty), B.fst(B.app(B.fst(C), B.zero()))),
                    lambda hun: B.lam(
                        "hb", cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C),
                        lambda hb: B.lam(
                            "hc", cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                            lambda hc: (
                                lambda g0, op0, u0, v0, tw0, hac0: (
                                    lambda call_core: pr.or_elim(
                                        B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, a, b), B.fst(B.fst(op0)))),
                                        or_f(B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, a, b), bool_xor(B.fst(B.fst(op0)), a))), B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, a, b), bool_xor(B.fst(B.fst(op0)), b)))),
                                        step_ty(n, B.succ(s1)),
                                        B.lam(
                                            "hcst", B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, a, b), B.fst(B.fst(op0)))),
                                            lambda hcst: call_core(
                                                cw_of(B.fst(B.fst(op0))), F,
                                                B.bool_rec(B.lam("b", B.bool_t(), lambda b: pr.nat_lt(cw_of(b), tw0)), B.pair(pr.nat_lt(B.zero(), tw0), B.succ(pr.add(n, B.zero())), B.refl_f(B.nat(), tw0)), B.pair(pr.nat_lt(B.nat_lit(1), tw0), pr.add(n, B.zero()), B.refl_f(B.nat(), tw0)), B.fst(B.fst(op0))),
                                                B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.fst(B.fst(op0)), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.zero()), cw_of(B.fst(B.fst(op0))), F), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), x, u0), B.app(B.const(cc.eval_init_d), x, v0)), B.fst(B.fst(op0)), B.app(B.const(rw.d_eval_table_at_g), n, B.fst(C), x, B.zero()), B.app(hcst, B.app(B.const(cc.eval_init_d), x, u0), B.app(B.const(cc.eval_init_d), x, v0))), pr.sym(B.bool_t(), B.app(B.const(cc.eval_init_d), x, cw_of(B.fst(B.fst(op0)))), B.fst(B.fst(op0)), B.app(B.const(d_eval_init_cw), x, B.fst(B.fst(op0)))))),
                                            ),
                                        ),
                                        B.lam(
                                            "huv_un", or_f(B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, a, b), bool_xor(B.fst(B.fst(op0)), a))), B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, a, b), bool_xor(B.fst(B.fst(op0)), b)))),
                                            lambda huv_un: pr.or_elim(
                                                B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, a, b), bool_xor(B.fst(B.fst(op0)), a))),
                                                B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, a, b), bool_xor(B.fst(B.fst(op0)), b))),
                                                step_ty(n, B.succ(s1)),
                                                B.lam("hx", B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, a, b), bool_xor(B.fst(B.fst(op0)), a))), lambda hx: call_core(u0, B.fst(B.fst(op0)), B.fst(hac0), B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), bool_xor(B.fst(B.fst(op0)), B.app(B.const(cc.eval_init_d), x, u0)), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.zero()), u0, B.fst(B.fst(op0))), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), x, u0), B.app(B.const(cc.eval_init_d), x, v0)), bool_xor(B.fst(B.fst(op0)), B.app(B.const(cc.eval_init_d), x, u0)), B.app(B.const(rw.d_eval_table_at_g), n, B.fst(C), x, B.zero()), B.app(hx, B.app(B.const(cc.eval_init_d), x, u0), B.app(B.const(cc.eval_init_d), x, v0))), B.app(B.const(d_eval_wn_xor), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.zero()), u0, B.fst(B.fst(op0))))))),
                                                B.lam("hy", B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op0, a, b), bool_xor(B.fst(B.fst(op0)), b))), lambda hy: call_core(v0, B.fst(B.fst(op0)), B.snd(hac0), B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), bool_xor(B.fst(B.fst(op0)), B.app(B.const(cc.eval_init_d), x, v0)), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.zero()), v0, B.fst(B.fst(op0))), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), x, u0), B.app(B.const(cc.eval_init_d), x, v0)), bool_xor(B.fst(B.fst(op0)), B.app(B.const(cc.eval_init_d), x, v0)), B.app(B.const(rw.d_eval_table_at_g), n, B.fst(C), x, B.zero()), B.app(hy, B.app(B.const(cc.eval_init_d), x, u0), B.app(B.const(cc.eval_init_d), x, v0))), B.app(B.const(d_eval_wn_xor), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.zero()), v0, B.fst(B.fst(op0))))))),
                                                huv_un,
                                            ),
                                        ),
                                        hun,
                                    )
                                )(lambda rw_w, rn, hrw, hkeq: B.app(B.const(d_u2_del0_kl), n, s1, neg, rw_w, rn, C, hrw, hkeq, hb, hc))
                            )(B.app(B.fst(C), B.zero()), B.fst(B.app(B.fst(C), B.zero())), B.fst(B.snd(B.app(B.fst(C), B.zero()))), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), pr.add(n, B.zero())), B.app(B.fst(B.snd(B.snd(C))), B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1))))),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Dead-gate deletion -> `kL` (for ANY dead gate `k <= s1` in `U2`!)
    d_unread_after = sb.add_import_def(
        B.pis([("n", B.nat()), ("gates", rw.gates_ty), ("s1", B.nat()), ("k", B.nat())], lambda *_a: B.sort_f(0)),
        B.lams(
            [("n", B.nat()), ("gates", rw.gates_ty), ("s1", B.nat()), ("k", B.nat())],
            lambda n, gates, s1, k: B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_lt(k, j), pr.nat_lt(j, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(gates, j))), pr.add(B.nat_lit(2), pr.add(n, k)))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(gates, j))), pr.add(B.nat_lit(2), pr.add(n, k))))))),
        ),
    )
    d_u2_dead_ev = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("k", B.nat())],
            lambda n, s1, neg, k: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.pi(
                    "hks", pr.nat_le(k, s1),
                    lambda hks: B.arrow(
                        B.app(B.const(d_unread_after), n, B.fst(C), s1, k),
                        B.arrow(
                            not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k)))),
                            B.arrow(
                                cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(n, s1, B.app(B.const(gt.d_mk_del_ckt), n, s1, k, B.zero(), F, C, pair_f(pr.nat_le(k, s1), pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(n, k))), hks, B.pair(pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(n, k))), B.succ(pr.add(n, k)), B.refl_f(B.nat(), B.succ(B.succ(pr.add(n, k))))))), x), bool_xor(F, B.app(fn_par(n, neg), x)))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("k", B.nat())],
            lambda n, s1, neg, k: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hks", pr.nat_le(k, s1),
                    lambda hks: B.lam(
                        "hunr", B.app(B.const(d_unread_after), n, B.fst(C), s1, k),
                        lambda hunr: B.lam(
                            "hnow", not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k)))),
                            lambda hnow: B.lam(
                                "hc", cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                lambda hc: (
                                    lambda hh, tw: B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(n, s1, B.app(B.const(gt.d_mk_del_ckt), n, s1, k, B.zero(), F, C, hh), x), cc.eval_circuit(n, B.succ(s1), C, x), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x)), B.app(B.const(gt.d_del_ckt_dead), n, s1, k, C, hks, pair_f(B.app(B.const(d_unread_after), n, B.fst(C), s1, k), not_f(B.idf(B.nat(), B.fst(B.snd(C)), tw)), hunr, hnow), x), B.app(hc, x)))
                                )(pair_f(pr.nat_le(k, s1), pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(n, k))), hks, B.pair(pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(n, k))), B.succ(pr.add(n, k)), B.refl_f(B.nat(), B.succ(B.succ(pr.add(n, k)))))), pr.add(B.nat_lit(2), pr.add(n, k))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_u2_dead_pack = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("k", B.nat())],
            lambda n, s1, neg, k: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_le(k, s1),
                    B.arrow(
                        B.app(B.const(d_unread_after), n, B.fst(C), s1, k),
                        B.arrow(
                            not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k)))),
                            B.arrow(cc.computes(n, B.succ(s1), C, fn_par(n, neg)), gt.del_ex_res_ty(n, s1, fn_par(n, neg), C)),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("k", B.nat())],
            lambda n, s1, neg, k: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hks", pr.nat_le(k, s1),
                    lambda hks: B.lam(
                        "hunr", B.app(B.const(d_unread_after), n, B.fst(C), s1, k),
                        lambda hunr: B.lam(
                            "hnow", not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k)))),
                            lambda hnow: B.lam(
                                "hc", cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                lambda hc: (
                                    lambda hh: B.app(
                                        B.const(gt.d_pack_del_ex), n, s1, fn_par(n, neg), C,
                                        B.app(B.const(gt.d_mk_del_ckt), n, s1, k, B.zero(), F, C, hh),
                                        F,
                                        B.app(B.const(d_u2_dead_ev), n, s1, neg, k, C, hks, hunr, hnow, hc),
                                        B.app(B.const(gt.d_del_bas_on_mk), n, s1, k, B.zero(), F, C, hh),
                                    )
                                )(pair_f(pr.nat_le(k, s1), pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(n, k))), hks, B.pair(pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(n, k))), B.succ(pr.add(n, k)), B.refl_f(B.nat(), B.succ(B.succ(pr.add(n, k))))))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_u2_on_dead = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("k", B.nat())],
            lambda n, s1, neg, k: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_le(k, s1),
                    B.arrow(
                        B.app(B.const(d_unread_after), n, B.fst(C), s1, k),
                        B.arrow(
                            not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k)))),
                            B.arrow(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(n, B.succ(s1), C, fn_par(n, neg)), step_ty(n, B.succ(s1)))),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("k", B.nat())],
            lambda n, s1, neg, k: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hks", pr.nat_le(k, s1),
                    lambda hks: B.lam(
                        "hunr", B.app(B.const(d_unread_after), n, B.fst(C), s1, k),
                        lambda hunr: B.lam(
                            "hnow", not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k)))),
                            lambda hnow: B.lam(
                                "hb", cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C),
                                lambda hb: B.lam(
                                    "hc", cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                    lambda hc: B.app(B.const(d_u2_kl_res), n, s1, neg, C, hb, B.app(B.const(d_u2_dead_pack), n, s1, neg, k, C, hks, hunr, hnow, hc)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # 5. Contradictions: (a) `x_i` unread by `1..s1`, (b) `out_w = 2 + n`!
    d_par_flip_bi_ne = sb.add_import_def(
        B.pis([("bj", B.bool_t())], lambda bj: not_f(B.idf(B.bool_t(), B.app(B.const(d_bool_odd), pr.add(pr.add(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.zero())), B.app(B.const(d_bool_odd), pr.add(pr.add(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.nat_lit(1)))))),
        B.lam("bj", B.bool_t(), lambda bj: B.bool_rec(B.lam("b", B.bool_t(), lambda b: not_f(B.idf(B.bool_t(), B.app(B.const(d_bool_odd), pr.add(pr.add(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), b)), B.zero())), B.app(B.const(d_bool_odd), pr.add(pr.add(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), b)), B.nat_lit(1)))))), B.const(pr.d_false_ne_true), B.lam("h", B.idf(B.bool_t(), T, F), lambda h: pr.true_ne_false(h)), bj)),
    )

    d_u2_unread_i_m = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("bj", B.bool_t()), ("cj", B.bool_t())],
            lambda n, s1, neg, i, j, m, bj, cj: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    H.geom3(n, i, j, m),
                    B.arrow(
                        H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        B.arrow(
                            pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                            B.arrow(
                                H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                B.arrow(
                                    cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                    B.arrow(B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)), B.empty()),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("bj", B.bool_t()), ("cj", B.bool_t())],
            lambda n, s1, neg, i, j, m, bj, cj: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hgeom", H.geom3(n, i, j, m),
                    lambda hgeom: B.lam(
                        "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        lambda huv: B.lam(
                            "how", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                            lambda how: B.lam(
                                "hnr", H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                lambda hnr: B.lam(
                                    "hc", cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                    lambda hc: B.lam(
                                        "hcol", B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)),
                                        lambda hcol: (
                                            lambda hdist, hi, x1, x2, g0, w1, w2: (
                                                lambda at1, at2, hop: (
                                                    lambda h_same: B.app(
                                                        B.const(d_par_flip_bi_ne), bj,
                                                        pr.trans(
                                                            B.bool_t(), B.app(B.const(d_bool_odd), w1), B.app(B.const(cc.parity_fn_d), n, x1), B.app(B.const(d_bool_odd), w2),
                                                            pr.sym(B.bool_t(), B.app(B.const(cc.parity_fn_d), n, x1), B.app(B.const(d_bool_odd), w1), B.app(B.const(d_par_eq_of_wt), n, x1, w1, B.app(B.const(gt.d_wt_assign3), n, i, j, m, F, bj, F, hgeom))),
                                                            pr.trans(
                                                                B.bool_t(), B.app(B.const(cc.parity_fn_d), n, x1), B.app(B.const(cc.parity_fn_d), n, x2), B.app(B.const(d_bool_odd), w2),
                                                                B.app(B.const(d_xor_inj), neg, B.app(B.const(cc.parity_fn_d), n, x1), B.app(B.const(cc.parity_fn_d), n, x2), pr.trans(B.bool_t(), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x1)), cc.eval_circuit(n, B.succ(s1), C, x1), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x2)), pr.sym(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x1), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x1)), B.app(hc, x1)), pr.trans(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x1), cc.eval_circuit(n, B.succ(s1), C, x2), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x2)), h_same, B.app(hc, x2)))),
                                                                B.app(B.const(d_par_eq_of_wt), n, x2, w2, B.app(B.const(gt.d_wt_assign3), n, i, j, m, T, bj, F, hgeom)),
                                                            ),
                                                        ),
                                                    )
                                                )(
                                                    B.app(
                                                        B.const(gt.d_unread2_same_out), n, s1, i, i, x1, x2, C,
                                                        pair_f(
                                                            and_f(and_f(pr.nat_lt(i, n), pr.nat_lt(i, n)), pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C)))),
                                                            and_f(
                                                                H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), i)),
                                                                and_f(
                                                                    B.pi("k", B.nat(), lambda k: B.arrow(H.ne12(k, i, i), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                                                                    B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x1, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x1, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0))))),
                                                                ),
                                                            ),
                                                            pair_f(and_f(pr.nat_lt(i, n), pr.nat_lt(i, n)), pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))), pair_f(pr.nat_lt(i, n), pr.nat_lt(i, n), hi, hi), how),
                                                            pair_f(
                                                                H.no_read2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), i)),
                                                                and_f(
                                                                    B.pi("k", B.nat(), lambda k: B.arrow(H.ne12(k, i, i), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                                                                    B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x1, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x1, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0))))),
                                                                ),
                                                                B.app(B.const(H.d_nr1_to_nr2), B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i), pr.add(B.nat_lit(2), i), hnr, hnr),
                                                                pair_f(
                                                                    B.pi("k", B.nat(), lambda k: B.arrow(H.ne12(k, i, i), B.idf(B.bool_t(), B.app(x1, k), B.app(x2, k)))),
                                                                    B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x1, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x1, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0))))),
                                                                    B.lam("k", B.nat(), lambda k: B.lam("hk", H.ne12(k, i, i), lambda hk: B.app(B.const(H.d_a3_off_i), i, j, m, F, T, bj, F, k, B.fst(hk)))),
                                                                    B.app(B.const(H.d_g0_eval_eq), g0, i, j, x1, x2, F, bj, T, bj, huv, B.fst(at1), B.fst(at2), hop),
                                                                ),
                                                            ),
                                                        ),
                                                    )
                                                )
                                            )(B.app(B.const(gt.d_assign3_at), i, j, m, F, bj, F, hdist), B.app(B.const(gt.d_assign3_at), i, j, m, T, bj, F, hdist), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), F, bj), cj, B.app(B.const(cc.eval_b2), B.fst(g0), T, bj), B.app(hcol, F), pr.sym(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), T, bj), cj, B.app(hcol, T))))
                                        )(B.snd(hgeom), B.fst(B.fst(hgeom)), B.app(B.const(gt.d_assign3), i, j, m, F, bj, F), B.app(B.const(gt.d_assign3), i, j, m, T, bj, F), B.app(B.fst(C), B.zero()), pr.add(pr.add(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.zero()), pr.add(pr.add(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.nat_lit(1))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_u2_unread_i_pm = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("bj", B.bool_t()), ("cj", B.bool_t())],
            lambda n, s1, neg, i, j, bj, cj: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_lt(i, n),
                    B.arrow(
                        pr.nat_lt(j, n),
                        B.arrow(
                            not_f(B.idf(B.nat(), i, j)),
                            B.arrow(
                                H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                B.arrow(
                                    pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                                    B.arrow(
                                        H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                        B.arrow(
                                            cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                            B.arrow(B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)), B.arrow(H.third_sig(n, i, j), B.empty())),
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
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("bj", B.bool_t()), ("cj", B.bool_t())],
            lambda n, s1, neg, i, j, bj, cj: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, n),
                    lambda hi: B.lam(
                        "hj", pr.nat_lt(j, n),
                        lambda hj: B.lam(
                            "hij", not_f(B.idf(B.nat(), i, j)),
                            lambda hij: B.lam(
                                "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                lambda huv: B.lam(
                                    "how", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                                    lambda how: B.lam(
                                        "hnr", H.no_read1(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), i)),
                                        lambda hnr: B.lam(
                                            "hc", cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                            lambda hc: B.lam(
                                                "hcol", B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)),
                                                lambda hcol: B.lam(
                                                    "pm", H.third_sig(n, i, j),
                                                    lambda pm: B.app(B.const(d_u2_unread_i_m), n, s1, neg, i, j, B.fst(pm), bj, cj, C, B.app(B.const(H.d_geom3_of_pm), n, i, j, hi, hj, hij, pm), huv, how, hnr, hc, hcol),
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

    # (b) Refute `out_w = 2 + (n + 0)` (output is directly `g0`)!
    d_eval_at_g0_out = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("x", cc.assign_ty)],
            lambda n, s1, x: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, B.zero()))),
                    B.idf(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(B.app(B.fst(C), B.zero())))), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(B.app(B.fst(C), B.zero())))))),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("x", cc.assign_ty)],
            lambda n, s1, x: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "how", B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, B.zero()))),
                    lambda how: (
                        lambda tw0, g0: pr.trans(
                            B.bool_t(),
                            cc.eval_circuit(n, B.succ(s1), C, x),
                            B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0),
                            B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0)))),
                            pr.trans(
                                B.bool_t(),
                                cc.eval_circuit(n, B.succ(s1), C, x),
                                B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), tw0),
                                B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0),
                                pr.cong(B.nat(), B.bool_t(), B.lam("w", B.nat(), lambda w: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), w)), B.fst(B.snd(C)), tw0, how),
                                B.app(
                                    B.const(rw.d_eval_table_mono),
                                    pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), x)),
                                    B.nat_lit(1), B.succ(s1), tw0,
                                    B.pair(pr.nat_le(B.nat_lit(1), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1))),
                                    pr.transport(
                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(tw0, pr.add(B.nat_lit(2), u))),
                                        B.succ(pr.add(n, B.zero())), pr.add(n, B.nat_lit(1)),
                                        pr.sym(B.nat(), pr.add(n, B.nat_lit(1)), B.succ(pr.add(n, B.zero())), B.app(B.const(rw.d_add_succ_r), n, B.zero())),
                                        B.pair(pr.nat_lt(tw0, pr.add(B.nat_lit(2), B.succ(pr.add(n, B.zero())))), B.zero(), B.app(B.const(rw.d_add_zero_r), B.succ(tw0))),
                                    ),
                                ),
                            ),
                            B.app(B.const(rw.d_eval_table_at_g), n, B.fst(C), x, B.zero()),
                        )
                    )(pr.add(B.nat_lit(2), pr.add(n, B.zero())), B.app(B.fst(C), B.zero())),
                ),
            ),
        ),
    )

    d_u2_g0_out_m = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("bj", B.bool_t()), ("cj", B.bool_t())],
            lambda n, s1, neg, i, j, m, bj, cj: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    H.geom3(n, i, j, m),
                    B.arrow(
                        H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        B.arrow(
                            B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, B.zero()))),
                            B.arrow(
                                cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                B.arrow(B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)), B.empty()),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("m", B.nat()), ("bj", B.bool_t()), ("cj", B.bool_t())],
            lambda n, s1, neg, i, j, m, bj, cj: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hgeom", H.geom3(n, i, j, m),
                    lambda hgeom: B.lam(
                        "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                        lambda huv: B.lam(
                            "how", B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, B.zero()))),
                            lambda how: B.lam(
                                "hc", cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                lambda hc: B.lam(
                                    "hcol", B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)),
                                    lambda hcol: (
                                        lambda hdist, x1, x2, g0, w1, w2: (
                                            lambda at1, at2, hop: (
                                                lambda h_same: B.app(
                                                    B.const(d_par_flip_bi_ne), bj,
                                                    pr.trans(
                                                        B.bool_t(), B.app(B.const(d_bool_odd), w1), B.app(B.const(cc.parity_fn_d), n, x1), B.app(B.const(d_bool_odd), w2),
                                                        pr.sym(B.bool_t(), B.app(B.const(cc.parity_fn_d), n, x1), B.app(B.const(d_bool_odd), w1), B.app(B.const(d_par_eq_of_wt), n, x1, w1, B.app(B.const(gt.d_wt_assign3), n, i, j, m, F, bj, F, hgeom))),
                                                        pr.trans(
                                                            B.bool_t(), B.app(B.const(cc.parity_fn_d), n, x1), B.app(B.const(cc.parity_fn_d), n, x2), B.app(B.const(d_bool_odd), w2),
                                                            B.app(B.const(d_xor_inj), neg, B.app(B.const(cc.parity_fn_d), n, x1), B.app(B.const(cc.parity_fn_d), n, x2), pr.trans(B.bool_t(), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x1)), cc.eval_circuit(n, B.succ(s1), C, x1), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x2)), pr.sym(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x1), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x1)), B.app(hc, x1)), pr.trans(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x1), cc.eval_circuit(n, B.succ(s1), C, x2), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x2)), h_same, B.app(hc, x2)))),
                                                            B.app(B.const(d_par_eq_of_wt), n, x2, w2, B.app(B.const(gt.d_wt_assign3), n, i, j, m, T, bj, F, hgeom)),
                                                        ),
                                                    ),
                                                )
                                            )(
                                                pr.trans(
                                                    B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x1),
                                                    B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0)))),
                                                    cc.eval_circuit(n, B.succ(s1), C, x2),
                                                    pr.trans(
                                                        B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x1),
                                                        B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x1, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x1, B.snd(B.snd(g0)))),
                                                        B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0)))),
                                                        B.app(B.const(d_eval_at_g0_out), n, s1, x1, C, how),
                                                        B.app(B.const(H.d_g0_eval_eq), g0, i, j, x1, x2, F, bj, T, bj, huv, B.fst(at1), B.fst(at2), hop),
                                                    ),
                                                    pr.sym(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x2), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x2, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x2, B.snd(B.snd(g0)))), B.app(B.const(d_eval_at_g0_out), n, s1, x2, C, how)),
                                                )
                                            )
                                        )(B.app(B.const(gt.d_assign3_at), i, j, m, F, bj, F, hdist), B.app(B.const(gt.d_assign3_at), i, j, m, T, bj, F, hdist), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), F, bj), cj, B.app(B.const(cc.eval_b2), B.fst(g0), T, bj), B.app(hcol, F), pr.sym(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), T, bj), cj, B.app(hcol, T))))
                                    )(B.snd(hgeom), B.app(B.const(gt.d_assign3), i, j, m, F, bj, F), B.app(B.const(gt.d_assign3), i, j, m, T, bj, F), B.app(B.fst(C), B.zero()), pr.add(pr.add(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.zero()), pr.add(pr.add(B.zero(), bool_if(B.nat(), B.zero(), B.nat_lit(1), bj)), B.nat_lit(1))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_u2_g0_out_pm = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("bj", B.bool_t()), ("cj", B.bool_t())],
            lambda n, s1, neg, i, j, bj, cj: B.pi(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_lt(i, n),
                    B.arrow(
                        pr.nat_lt(j, n),
                        B.arrow(
                            not_f(B.idf(B.nat(), i, j)),
                            B.arrow(
                                H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                B.arrow(
                                    B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, B.zero()))),
                                    B.arrow(
                                        cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                        B.arrow(B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)), B.arrow(H.third_sig(n, i, j), B.empty())),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat()), ("bj", B.bool_t()), ("cj", B.bool_t())],
            lambda n, s1, neg, i, j, bj, cj: B.lam(
                "C", cc.circuit_ty(n, B.succ(s1)),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, n),
                    lambda hi: B.lam(
                        "hj", pr.nat_lt(j, n),
                        lambda hj: B.lam(
                            "hij", not_f(B.idf(B.nat(), i, j)),
                            lambda hij: B.lam(
                                "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                lambda huv: B.lam(
                                    "how", B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, B.zero()))),
                                    lambda how: B.lam(
                                        "hc", cc.computes(n, B.succ(s1), C, fn_par(n, neg)),
                                        lambda hc: B.lam(
                                            "hcol", B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)),
                                            lambda hcol: B.lam(
                                                "pm", H.third_sig(n, i, j),
                                                lambda pm: B.app(B.const(d_u2_g0_out_m), n, s1, neg, i, j, B.fst(pm), bj, cj, C, B.app(B.const(H.d_geom3_of_pm), n, i, j, hi, hj, hij, pm), huv, how, hc, hcol),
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

    # 6. `d_remap_w` value helpers (`<`, `=`, `>`) + `d_mk_c2` (substitute `x_i = bi` and delete constant `g0` -> `C2 : Circuit(n1, s_rem)`!)
    d_lt_b_true_of_lt = sb.add_import_def(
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
    d_remap_fst_lt = sb.add_import_def(
        B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())], lambda tw, rw_w, rn, w: B.arrow(pr.nat_lt(w, tw), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), w))),
        B.lams(
            [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
            lambda tw, rw_w, rn, w: B.lam(
                "hlt", pr.nat_lt(w, tw),
                lambda hlt: pr.cong(
                    B.bool_t(), B.nat(),
                    B.lam("b", B.bool_t(), lambda b: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(w, tw)), pair_f(B.nat(), B.bool_t(), w, F), b))),
                    ge.lt_b(w, tw), T, B.app(B.const(d_lt_b_true_of_lt), w, tw, hlt),
                ),
            ),
        ),
    )
    d_remap_fst_eq = sb.add_import_def(
        B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())], lambda tw, rw_w, rn, w: B.arrow(B.idf(B.nat(), w, tw), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), rw_w))),
        B.lams(
            [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
            lambda tw, rw_w, rn, w: B.lam(
                "heq", B.idf(B.nat(), w, tw),
                lambda heq: pr.trans(
                    B.nat(),
                    B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)),
                    B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(w, tw))),
                    rw_w,
                    pr.cong(B.bool_t(), B.nat(), B.lam("b", B.bool_t(), lambda b: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(w, tw)), pair_f(B.nat(), B.bool_t(), w, F), b))), ge.lt_b(w, tw), F, B.app(B.const(rw.d_lt_b_false_of_ge), w, tw, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(tw, u)), tw, w, pr.sym(B.nat(), w, tw, heq), B.app(B.const(pr.nat_le_refl_d), tw)))),
                    pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), c))), pr.eq_b(w, tw), T, pr.trans(B.bool_t(), pr.eq_b(w, tw), pr.eq_b(tw, tw), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: pr.eq_b(u, tw)), w, tw, heq), B.app(B.const(pr.nat_eq_b_refl_d), tw))),
                ),
            ),
        ),
    )
    d_remap_fst_gt = sb.add_import_def(
        B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())], lambda tw, rw_w, rn, w: B.arrow(pr.nat_lt(tw, w), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)), pr.pred(w)))),
        B.lams(
            [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
            lambda tw, rw_w, rn, w: B.lam(
                "hgt", pr.nat_lt(tw, w),
                lambda hgt: pr.trans(
                    B.nat(),
                    B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w)),
                    B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(w, tw))),
                    pr.pred(w),
                    pr.cong(B.bool_t(), B.nat(), B.lam("b", B.bool_t(), lambda b: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(w, tw)), pair_f(B.nat(), B.bool_t(), w, F), b))), ge.lt_b(w, tw), F, B.app(B.const(rw.d_lt_b_false_of_ge), w, tw, B.app(B.const(pr.nat_le_trans_d), tw, B.succ(tw), w, B.app(B.const(rw.d_le_succ_self), tw), hgt))),
                    pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), c))), pr.eq_b(w, tw), F, B.app(B.const(rw.d_eq_b_false_of_ne), w, tw, H.flip_ne(tw, w, B.app(B.const(ge.d_lt_ne), tw, w, hgt)))),
                ),
            ),
        ),
    )

    # `d_mk_c2`: substitute `x_i = bi` and delete gate 0 (`rw_w = cw_of ci, rn = F`) -> `Circuit(n1, s_rem)`!
    d_cw_lt2 = sb.add_import_def(
        B.pi("b", B.bool_t(), lambda b: pr.nat_lt(cw_of(b), B.nat_lit(2))),
        B.lam("b", B.bool_t(), lambda b: B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(cw_of(bv), B.nat_lit(2))), B.pair(pr.nat_lt(B.zero(), B.nat_lit(2)), B.nat_lit(1), B.refl_f(B.nat(), B.nat_lit(2))), B.pair(pr.nat_lt(B.nat_lit(1), B.nat_lit(2)), B.zero(), B.refl_f(B.nat(), B.nat_lit(2))), b)),
    )
    d_cw_lt_2p = sb.add_import_def(
        B.pis([("b", B.bool_t()), ("u", B.nat())], lambda b, u: pr.nat_lt(cw_of(b), pr.add(B.nat_lit(2), u))),
        B.lams([("b", B.bool_t()), ("u", B.nat())], lambda b, u: B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(cw_of(bv), pr.add(B.nat_lit(2), u))), B.pair(pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), u)), B.succ(u), B.refl_f(B.nat(), pr.add(B.nat_lit(2), u))), B.pair(pr.nat_lt(B.nat_lit(1), pr.add(B.nat_lit(2), u)), u, B.refl_f(B.nat(), pr.add(B.nat_lit(2), u))), b)),
    )

    # Single-evaluation existential `d_mk_del_basic_ex` (evaluates `gt.d_mk_del_ckt` ONLY ONCE in the entire file!)
    # + ZERO-`d_mk_del_ckt` abstract lemmas (`d_eval_table_ext`, `d_del_abs_eval_par`, `d_del_abs_eval_par_f`,
    #   `d_del_abs_u2`, `d_del_abs_gate_lt`, `d_del_abs_gate_ge_uv`)!
    d_del_basic_ty = sb.add_import_def(
        B.pis([("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())], lambda n, s, k, rw_w, rn: B.arrow(cc.circuit_ty(n, B.succ(s)), B.sort_f(0))),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n, s, k, rw_w, rn: B.lam(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.sigma(
                    "C3", cc.circuit_ty(n, s),
                    lambda C3: and_f(
                        B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn, j))),
                        B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                    ),
                ),
            ),
        ),
    )
    del_basic_ty = lambda n, s, k, rw_w, rn, C: B.app(B.const(d_del_basic_ty), n, s, k, rw_w, rn, C)

    # Pack all 7 args into 1 single binder so `CLO_LAM_COD` evaluates `d_mk_del_ckt` only 2x total (instead of 8x)!
    del_basic_arg_ty = B.sigma(
        "p", B.prod(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))),
        lambda p: B.sigma(
            "C", cc.circuit_ty(B.fst(B.fst(p)), B.succ(B.snd(B.fst(p)))),
            lambda C: and_f(pr.nat_le(B.fst(B.snd(p)), B.snd(B.fst(p))), pr.nat_lt(B.fst(B.snd(B.snd(p))), pr.add(B.nat_lit(2), pr.add(B.fst(B.fst(p)), B.fst(B.snd(p)))))),
        ),
    )
    d_mk_del_basic_packed = sb.add_import_def(
        B.pi(
            "arg", del_basic_arg_ty,
            lambda arg: (
                lambda p, C: del_basic_ty(B.fst(B.fst(p)), B.snd(B.fst(p)), B.fst(B.snd(p)), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p))), C)
            )(B.fst(arg), B.fst(B.snd(arg))),
        ),
        B.lam(
            "arg", del_basic_arg_ty,
            lambda arg: (
                lambda p, C, hh: (
                    lambda n, s, k, rw_w, rn: B.pair(
                        del_basic_ty(n, s, k, rw_w, rn, C),
                        B.app(B.const(gt.d_mk_del_ckt), n, s, k, rw_w, rn, C, hh),
                        pair_f(
                            B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn, j), B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn, j))),
                            B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                            B.lam("j", B.nat(), lambda j: B.refl_f(cc.gate_ty, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn, j))),
                            B.refl_f(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                        ),
                    )
                )(B.fst(B.fst(p)), B.snd(B.fst(p)), B.fst(B.snd(p)), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p))))
            )(B.fst(arg), B.fst(B.snd(arg)), B.snd(B.snd(arg))),
        ),
    )

    d_mk_del_basic_ex = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n, s, k, rw_w, rn: B.pi(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.arrow(and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))), del_basic_ty(n, s, k, rw_w, rn, C)),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n, s, k, rw_w, rn: B.lam(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.lam(
                    "hh", and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                    lambda hh: B.app(
                        B.const(d_mk_del_basic_packed),
                        B.pair(
                            del_basic_arg_ty,
                            pair_f(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), pair_f(B.nat(), B.nat(), n, s), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn))),
                            B.pair(B.sigma("Cv", cc.circuit_ty(n, B.succ(s)), lambda _Cv: and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))))), C, hh),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_eval_table_ext = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("x", cc.assign_ty), ("t", B.nat())],
            lambda n, g1, g2, x, t: B.arrow(
                B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(g1, j), B.app(g2, j))),
                B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g1, x, t, w), B.app(B.const(cc.eval_table_d), n, g2, x, t, w))),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("x", cc.assign_ty), ("t", B.nat())],
            lambda n, g1, g2, x, t: B.lam(
                "heq", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(g1, j), B.app(g2, j))),
                lambda heq: B.nat_rec(
                    B.lam("tv", B.nat(), lambda tv: B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g1, x, tv, w), B.app(B.const(cc.eval_table_d), n, g2, x, tv, w)))),
                    B.lam("w", B.nat(), lambda w: B.refl_f(B.bool_t(), B.app(B.const(cc.eval_init_d), x, w))),
                    B.lam(
                        "t0", B.nat(),
                        lambda t0: B.lam(
                            "ih", B.pi("w", B.nat(), lambda w: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g1, x, t0, w), B.app(B.const(cc.eval_table_d), n, g2, x, t0, w))),
                            lambda ih: B.lam(
                                "w", B.nat(),
                                lambda w: (
                                    lambda p1, p2, gt1, gt2, cnd: (
                                        lambda v1, v2, hval: pr.trans(
                                            B.bool_t(), bool_if(B.bool_t(), B.app(p1, w), v1, cnd), bool_if(B.bool_t(), B.app(p2, w), v1, cnd), bool_if(B.bool_t(), B.app(p2, w), v2, cnd),
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: bool_if(B.bool_t(), a, v1, cnd)), B.app(p1, w), B.app(p2, w), B.app(ih, w)),
                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: bool_if(B.bool_t(), B.app(p2, w), b, cnd)), v1, v2, hval),
                                        )
                                    )(
                                        B.app(B.const(cc.eval_b2), B.fst(gt1), B.app(p1, B.fst(B.snd(gt1))), B.app(p1, B.snd(B.snd(gt1)))),
                                        B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(p2, B.fst(B.snd(gt2))), B.app(p2, B.snd(B.snd(gt2)))),
                                        pr.trans(
                                            B.bool_t(),
                                            B.app(B.const(cc.eval_b2), B.fst(gt1), B.app(p1, B.fst(B.snd(gt1))), B.app(p1, B.snd(B.snd(gt1)))),
                                            B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(p1, B.fst(B.snd(gt2))), B.app(p1, B.snd(B.snd(gt2)))),
                                            B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(p2, B.fst(B.snd(gt2))), B.app(p2, B.snd(B.snd(gt2)))),
                                            pr.cong(cc.gate_ty, B.bool_t(), B.lam("gt", cc.gate_ty, lambda gt_e: B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(p1, B.fst(B.snd(gt_e))), B.app(p1, B.snd(B.snd(gt_e))))), gt1, gt2, B.app(heq, t0)),
                                            pr.trans(
                                                B.bool_t(),
                                                B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(p1, B.fst(B.snd(gt2))), B.app(p1, B.snd(B.snd(gt2)))),
                                                B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(p2, B.fst(B.snd(gt2))), B.app(p1, B.snd(B.snd(gt2)))),
                                                B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(p2, B.fst(B.snd(gt2))), B.app(p2, B.snd(B.snd(gt2)))),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gt2), a, B.app(p1, B.snd(B.snd(gt2))))), B.app(p1, B.fst(B.snd(gt2))), B.app(p2, B.fst(B.snd(gt2))), B.app(ih, B.fst(B.snd(gt2)))),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gt2), B.app(p2, B.fst(B.snd(gt2))), b)), B.app(p1, B.snd(B.snd(gt2))), B.app(p2, B.snd(B.snd(gt2))), B.app(ih, B.snd(B.snd(gt2)))),
                                            ),
                                        ),
                                    )
                                )(B.app(B.const(cc.eval_table_d), n, g1, x, t0), B.app(B.const(cc.eval_table_d), n, g2, x, t0), B.app(g1, t0), B.app(g2, t0), pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(n, t0)))),
                            ),
                        ),
                    ),
                    t,
                ),
            ),
        ),
    )

    # Flat small-body decomposition of `d_del_abs_eval_par` (avoids both
    # `CLO_LAM_COD` amplification on giant bodies AND nested `OP_SND` re-inference).
    d_del_dg_eval_core = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("x", cc.assign_ty)],
            lambda n, s, k, rw_w, rn, x: B.pi(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.arrow(
                    and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                    B.arrow(
                        B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)),
                        B.idf(
                            B.bool_t(),
                            B.app(B.const(cc.eval_table_d), n, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn), x, s, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                            bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(n, B.succ(s), C, x)),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("x", cc.assign_ty)],
            lambda n, s, k, rw_w, rn, x: B.lam(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.lam(
                    "hh", and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                    lambda hh: B.lam(
                        "hkeq_x", B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)),
                        lambda hkeq_x: (
                            lambda gates, out_w, hacyc, hout, tw, dg: B.app(
                                B.const(gt.d_eval_wn_to_xor),
                                B.app(B.const(cc.eval_table_d), n, dg, x, s),
                                B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, out_w)),
                                B.snd(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, out_w)),
                                B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(s), out_w),
                                B.app(
                                    B.const(rw.d_del_eval_equiv),
                                    pair_f(B.prod(B.nat(), cc.assign_ty), B.prod(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))), pair_f(B.nat(), cc.assign_ty, n, x), pair_f(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), gates, pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn)))),
                                    s, out_w,
                                    pair_f(
                                        and_f(pr.nat_le(k, s), B.app(B.const(cc.acyclic_d), n, B.succ(s), gates)),
                                        and_f(pr.nat_lt(rw_w, tw), and_f(pr.nat_lt(out_w, pr.add(B.nat_lit(2), pr.add(n, B.succ(s)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), tw), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, gates, x, k), rw_w, rn)))),
                                        pair_f(pr.nat_le(k, s), B.app(B.const(cc.acyclic_d), n, B.succ(s), gates), B.fst(hh), hacyc),
                                        pair_f(pr.nat_lt(rw_w, tw), and_f(pr.nat_lt(out_w, pr.add(B.nat_lit(2), pr.add(n, B.succ(s)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), tw), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, gates, x, k), rw_w, rn))), B.snd(hh), pair_f(pr.nat_lt(out_w, pr.add(B.nat_lit(2), pr.add(n, B.succ(s)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), tw), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, gates, x, k), rw_w, rn)), hout, hkeq_x)),
                                    ),
                                ),
                            )
                        )(B.fst(C), B.fst(B.snd(C)), B.fst(B.snd(B.snd(C))), B.snd(B.snd(B.snd(C))), pr.add(B.nat_lit(2), pr.add(n, k)), B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn)),
                    ),
                ),
            ),
        ),
    )

    d_del_dg_eval_all = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n, s, k, rw_w, rn: B.pi(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.arrow(
                    and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                    B.arrow(
                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                        B.pi(
                            "x", cc.assign_ty,
                            lambda x: B.idf(
                                B.bool_t(),
                                B.app(B.const(cc.eval_table_d), n, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn), x, s, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), cc.eval_circuit(n, B.succ(s), C, x)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n, s, k, rw_w, rn: B.lam(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.lam(
                    "hh", and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                    lambda hh: B.lam(
                        "hkeq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                        lambda hkeq: B.lam(
                            "x", cc.assign_ty,
                            lambda x: B.app(B.const(d_del_dg_eval_core), n, s, k, rw_w, rn, x, C, hh, B.app(hkeq, x)),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Abstract-`g2` combinators (ZERO `rw.d_del_gates` / `rw.d_remap_w` unfolding in `conv`!).
    d_del_abs_eval_combine = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("g2", rw.gates_ty), ("rw_out", B.nat()), ("on", B.bool_t()), ("neg", B.bool_t())],
            lambda n, s, g2, rw_out, on, neg: B.pi(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.arrow(
                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g2, x, s, rw_out), bool_xor(on, cc.eval_circuit(n, B.succ(s), C, x)))),
                    B.pi(
                        "C3", cc.circuit_ty(n, s),
                        lambda C3: B.arrow(
                            B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(g2, j))),
                            B.arrow(
                                B.idf(B.nat(), B.fst(B.snd(C3)), rw_out),
                                B.arrow(cc.computes(n, B.succ(s), C, fn_par(n, neg)), cc.computes(n, s, C3, fn_par(n, bool_xor(on, neg)))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("g2", rw.gates_ty), ("rw_out", B.nat()), ("on", B.bool_t()), ("neg", B.bool_t())],
            lambda n, s, g2, rw_out, on, neg: B.lam(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.lam(
                    "hdg", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g2, x, s, rw_out), bool_xor(on, cc.eval_circuit(n, B.succ(s), C, x)))),
                    lambda hdg: B.lam(
                        "C3", cc.circuit_ty(n, s),
                        lambda C3: B.lam(
                            "hg_pt", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(g2, j))),
                            lambda hg_pt: B.lam(
                                "how", B.idf(B.nat(), B.fst(B.snd(C3)), rw_out),
                                lambda how: B.lam(
                                    "hc", cc.computes(n, B.succ(s), C, fn_par(n, neg)),
                                    lambda hc: B.lam(
                                        "x", cc.assign_ty,
                                        lambda x: pr.trans(
                                            B.bool_t(),
                                            cc.eval_circuit(n, s, C3, x),
                                            bool_xor(on, bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x))),
                                            bool_xor(bool_xor(on, neg), B.app(B.const(cc.parity_fn_d), n, x)),
                                            pr.trans(
                                                B.bool_t(),
                                                cc.eval_circuit(n, s, C3, x),
                                                B.app(B.const(cc.eval_table_d), n, g2, x, s, rw_out),
                                                bool_xor(on, bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x))),
                                                pr.trans(
                                                    B.bool_t(),
                                                    cc.eval_circuit(n, s, C3, x),
                                                    B.app(B.const(cc.eval_table_d), n, g2, x, s, B.fst(B.snd(C3))),
                                                    B.app(B.const(cc.eval_table_d), n, g2, x, s, rw_out),
                                                    B.app(B.const(d_eval_table_ext), n, B.fst(C3), g2, x, s, hg_pt, B.fst(B.snd(C3))),
                                                    pr.cong(B.nat(), B.bool_t(), B.lam("w", B.nat(), lambda w: B.app(B.const(cc.eval_table_d), n, g2, x, s, w)), B.fst(B.snd(C3)), rw_out, how),
                                                ),
                                                pr.trans(
                                                    B.bool_t(),
                                                    B.app(B.const(cc.eval_table_d), n, g2, x, s, rw_out),
                                                    bool_xor(on, cc.eval_circuit(n, B.succ(s), C, x)),
                                                    bool_xor(on, bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x))),
                                                    B.app(hdg, x),
                                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(on, u)), cc.eval_circuit(n, B.succ(s), C, x), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x)), B.app(hc, x)),
                                                ),
                                            ),
                                            pr.sym(B.bool_t(), bool_xor(bool_xor(on, neg), B.app(B.const(cc.parity_fn_d), n, x)), bool_xor(on, bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x))), B.app(B.const(rw.d_xor_assoc), on, neg, B.app(B.const(cc.parity_fn_d), n, x))),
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

    d_del_abs_eval_combine_f = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("g2", rw.gates_ty), ("rw_out", B.nat()), ("on", B.bool_t()), ("neg", B.bool_t())],
            lambda n, s, g2, rw_out, on, neg: B.pi(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.arrow(
                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g2, x, s, rw_out), bool_xor(on, cc.eval_circuit(n, B.succ(s), C, x)))),
                    B.arrow(
                        B.idf(B.bool_t(), on, F),
                        B.pi(
                            "C3", cc.circuit_ty(n, s),
                            lambda C3: B.arrow(
                                B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(g2, j))),
                                B.arrow(
                                    B.idf(B.nat(), B.fst(B.snd(C3)), rw_out),
                                    B.arrow(cc.computes(n, B.succ(s), C, fn_par(n, neg)), cc.computes(n, s, C3, fn_par(n, neg))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("g2", rw.gates_ty), ("rw_out", B.nat()), ("on", B.bool_t()), ("neg", B.bool_t())],
            lambda n, s, g2, rw_out, on, neg: B.lam(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.lam(
                    "hdg", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g2, x, s, rw_out), bool_xor(on, cc.eval_circuit(n, B.succ(s), C, x)))),
                    lambda hdg: B.lam(
                        "hon_f", B.idf(B.bool_t(), on, F),
                        lambda hon_f: B.lam(
                            "C3", cc.circuit_ty(n, s),
                            lambda C3: B.lam(
                                "hg_pt", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(g2, j))),
                                lambda hg_pt: B.lam(
                                    "how", B.idf(B.nat(), B.fst(B.snd(C3)), rw_out),
                                    lambda how: B.lam(
                                        "hc", cc.computes(n, B.succ(s), C, fn_par(n, neg)),
                                        lambda hc: B.lam(
                                            "x", cc.assign_ty,
                                            lambda x: pr.trans(
                                                B.bool_t(),
                                                cc.eval_circuit(n, s, C3, x),
                                                bool_xor(bool_xor(on, neg), B.app(B.const(cc.parity_fn_d), n, x)),
                                                bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x)),
                                                B.app(B.const(d_del_abs_eval_combine), n, s, g2, rw_out, on, neg, C, hdg, C3, hg_pt, how, hc, x),
                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: bool_xor(bool_xor(b, neg), B.app(B.const(cc.parity_fn_d), n, x))), on, F, hon_f),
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

    # Eta-contracted wrappers: only 9 / 8 `OP_LAM`s and 1 `d_del_gates` check per pass!
    d_del_abs_eval_par = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("neg", B.bool_t())],
            lambda n, s, k, rw_w, rn, neg: B.pi(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.arrow(
                    and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                    B.arrow(
                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                        B.pi(
                            "C3", cc.circuit_ty(n, s),
                            lambda C3: B.arrow(
                                B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn, j))),
                                B.arrow(
                                    B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                    B.arrow(
                                        cc.computes(n, B.succ(s), C, fn_par(n, neg)),
                                        cc.computes(n, s, C3, fn_par(n, bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), neg))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("neg", B.bool_t())],
            lambda n, s, k, rw_w, rn, neg: B.lam(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.lam(
                    "hh", and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                    lambda hh: B.lam(
                        "hkeq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                        lambda hkeq: (
                            lambda tw: B.app(
                                B.const(d_del_abs_eval_combine),
                                n, s, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn),
                                B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(C)))),
                                B.snd(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(C)))),
                                neg, C,
                                B.app(B.const(d_del_dg_eval_all), n, s, k, rw_w, rn, C, hh, hkeq),
                            )
                        )(pr.add(B.nat_lit(2), pr.add(n, k))),
                    ),
                ),
            ),
        ),
    )

    d_del_abs_eval_par_f = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("neg", B.bool_t())],
            lambda n, s, k, rw_w, neg: B.pi(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.arrow(
                    and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                    B.arrow(
                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, F))),
                        B.pi(
                            "C3", cc.circuit_ty(n, s),
                            lambda C3: B.arrow(
                                B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, F, j))),
                                B.arrow(
                                    B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, F, B.fst(B.snd(C))))),
                                    B.arrow(cc.computes(n, B.succ(s), C, fn_par(n, neg)), cc.computes(n, s, C3, fn_par(n, neg))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("neg", B.bool_t())],
            lambda n, s, k, rw_w, neg: B.lam(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.lam(
                    "hh", and_f(pr.nat_le(k, s), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                    lambda hh: B.lam(
                        "hkeq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, F))),
                        lambda hkeq: (
                            lambda tw: B.app(
                                B.const(d_del_abs_eval_combine_f),
                                n, s, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, F),
                                B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, F, B.fst(B.snd(C)))),
                                B.snd(B.app(B.const(rw.d_remap_w), tw, rw_w, F, B.fst(B.snd(C)))),
                                neg, C,
                                B.app(B.const(d_del_dg_eval_all), n, s, k, rw_w, F, C, hh, hkeq),
                                B.app(B.const(rw.d_remap_snd_f), tw, rw_w, B.fst(B.snd(C))),
                            )
                        )(pr.add(B.nat_lit(2), pr.add(n, k))),
                    ),
                ),
            ),
        ),
    )

    # Abstract-`g2` combinators + eta-contracted `d_del_abs_{u2,gate_lt,gate_ge_uv}`
    # (avoids unfolding `rw.d_del_gates` inside `conv` under deep `OP_LAM` stacks!).
    d_u2_of_pt = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("g2", rw.gates_ty)],
            lambda n, s, g2: B.arrow(
                B.pi("g", B.nat(), lambda g: B.arrow(pr.nat_lt(g, s), B.app(B.const(cc.basis_u2_d), B.fst(B.app(g2, g))))),
                B.pi(
                    "C3", cc.circuit_ty(n, s),
                    lambda C3: B.arrow(
                        B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(g2, j))),
                        cc.in_basis(n, s, B.const(cc.basis_u2_d), C3),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("g2", rw.gates_ty)],
            lambda n, s, g2: B.lam(
                "hu2", B.pi("g", B.nat(), lambda g: B.arrow(pr.nat_lt(g, s), B.app(B.const(cc.basis_u2_d), B.fst(B.app(g2, g))))),
                lambda hu2: B.lam(
                    "C3", cc.circuit_ty(n, s),
                    lambda C3: B.lam(
                        "hg_pt", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(g2, j))),
                        lambda hg_pt: B.lam(
                            "g", B.nat(),
                            lambda g: B.lam(
                                "hglt", pr.nat_lt(g, s),
                                lambda hglt: pr.transport(
                                    cc.op_b2_ty, B.lam("op", cc.op_b2_ty, lambda op: B.app(B.const(cc.basis_u2_d), op)),
                                    B.fst(B.app(g2, g)),
                                    B.fst(B.app(B.fst(C3), g)),
                                    pr.sym(cc.op_b2_ty, B.fst(B.app(B.fst(C3), g)), B.fst(B.app(g2, g)), pr.cong(cc.gate_ty, cc.op_b2_ty, B.lam("gt", cc.gate_ty, lambda gt_e: B.fst(gt_e)), B.app(B.fst(C3), g), B.app(g2, g), B.app(hg_pt, g))),
                                    B.app(hu2, g, hglt),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_del_abs_u2 = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n, s, k, rw_w, rn: B.pi(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.arrow(
                    cc.in_basis(n, B.succ(s), B.const(cc.basis_u2_d), C),
                    B.pi(
                        "C3", cc.circuit_ty(n, s),
                        lambda C3: B.arrow(
                            B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn, j))),
                            cc.in_basis(n, s, B.const(cc.basis_u2_d), C3),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n, s, k, rw_w, rn: B.lam(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.lam(
                    "hb", cc.in_basis(n, B.succ(s), B.const(cc.basis_u2_d), C),
                    lambda hb: B.app(
                        B.const(d_u2_of_pt),
                        n, s, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn),
                        B.app(B.const(rw.d_del_u2), pair_f(B.prod(B.nat(), B.nat()), B.prod(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))), pair_f(B.nat(), B.nat(), n, s), pair_f(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), B.fst(C), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn)))), hb),
                    ),
                ),
            ),
        ),
    )

    d_gate_eq_of_pt = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("g2", rw.gates_ty), ("lo", B.nat()), ("rhs", cc.gate_ty)],
            lambda n, s, g2, lo, rhs: B.arrow(
                B.idf(cc.gate_ty, B.app(g2, lo), rhs),
                B.pi(
                    "C3", cc.circuit_ty(n, s),
                    lambda C3: B.arrow(
                        B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(g2, j))),
                        B.idf(cc.gate_ty, B.app(B.fst(C3), lo), rhs),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("g2", rw.gates_ty), ("lo", B.nat()), ("rhs", cc.gate_ty)],
            lambda n, s, g2, lo, rhs: B.lam(
                "heq", B.idf(cc.gate_ty, B.app(g2, lo), rhs),
                lambda heq: B.lam(
                    "C3", cc.circuit_ty(n, s),
                    lambda C3: B.lam(
                        "hg_pt", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(g2, j))),
                        lambda hg_pt: pr.trans(cc.gate_ty, B.app(B.fst(C3), lo), B.app(g2, lo), rhs, B.app(hg_pt, lo), heq),
                    ),
                ),
            ),
        ),
    )

    d_del_abs_gate_lt = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("lo", B.nat())],
            lambda n, s, k, rw_w, rn, lo: B.pi(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.arrow(
                    pr.nat_lt(lo, k),
                    B.pi(
                        "C3", cc.circuit_ty(n, s),
                        lambda C3: B.arrow(
                            B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn, j))),
                            B.idf(cc.gate_ty, B.app(B.fst(C3), lo), B.app(B.fst(C), lo)),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("lo", B.nat())],
            lambda n, s, k, rw_w, rn, lo: B.lam(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.lam(
                    "hlt", pr.nat_lt(lo, k),
                    lambda hlt: B.app(
                        B.const(d_gate_eq_of_pt),
                        n, s, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn), lo, B.app(B.fst(C), lo),
                        B.app(B.const(rw.d_del_gates_lt), pair_f(B.prod(B.nat(), rw.gates_ty), B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), pair_f(B.nat(), rw.gates_ty, n, B.fst(C)), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn))), lo, B.app(B.const(d_lt_b_true_of_lt), lo, k, hlt)),
                    ),
                ),
            ),
        ),
    )

    d_gate_uv_of_pt = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("g2", rw.gates_ty), ("d1", B.nat()), ("op0", cc.op_b2_ty), ("u0", B.nat()), ("v0", B.nat())],
            lambda n, s, g2, d1, op0, u0, v0: B.arrow(
                B.idf(cc.gate_ty, B.app(g2, d1), pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), op0, pair_f(B.nat(), B.nat(), u0, v0))),
                B.pi(
                    "C3", cc.circuit_ty(n, s),
                    lambda C3: B.arrow(
                        B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(g2, j))),
                        and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C3), d1))), u0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C3), d1))), v0)),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("g2", rw.gates_ty), ("d1", B.nat()), ("op0", cc.op_b2_ty), ("u0", B.nat()), ("v0", B.nat())],
            lambda n, s, g2, d1, op0, u0, v0: B.lam(
                "heq", B.idf(cc.gate_ty, B.app(g2, d1), pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), op0, pair_f(B.nat(), B.nat(), u0, v0))),
                lambda heq: B.lam(
                    "C3", cc.circuit_ty(n, s),
                    lambda C3: B.lam(
                        "hg_pt", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(g2, j))),
                        lambda hg_pt: (
                            lambda g_new, g_rhs: (
                                lambda hg: pair_f(
                                    B.idf(B.nat(), B.fst(B.snd(g_new)), u0),
                                    B.idf(B.nat(), B.snd(B.snd(g_new)), v0),
                                    pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.fst(B.snd(g))), g_new, g_rhs, hg),
                                    pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.snd(B.snd(g))), g_new, g_rhs, hg),
                                )
                            )(pr.trans(cc.gate_ty, g_new, B.app(g2, d1), g_rhs, B.app(hg_pt, d1), heq))
                        )(B.app(B.fst(C3), d1), pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), op0, pair_f(B.nat(), B.nat(), u0, v0))),
                    ),
                ),
            ),
        ),
    )

    d_del_abs_gate_ge_uv = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("d1", B.nat())],
            lambda n, s, k, rw_w, rn, d1: B.pi(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.arrow(
                    pr.nat_le(k, d1),
                    B.pi(
                        "C3", cc.circuit_ty(n, s),
                        lambda C3: B.arrow(
                            B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C3), j), B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn, j))),
                            and_f(
                                B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C3), d1))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(B.app(B.fst(C), B.succ(d1))))))),
                                B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C3), d1))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.snd(B.snd(B.app(B.fst(C), B.succ(d1))))))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("d1", B.nat())],
            lambda n, s, k, rw_w, rn, d1: B.lam(
                "C", cc.circuit_ty(n, B.succ(s)),
                lambda C: B.lam(
                    "hkd", pr.nat_le(k, d1),
                    lambda hkd: (
                        lambda tw, g_old: B.app(
                            B.const(d_gate_uv_of_pt),
                            n, s, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn), d1,
                            B.app(B.const(rw.d_apply_neg_op), B.fst(g_old), B.snd(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))), B.snd(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old))))),
                            B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.fst(B.snd(g_old)))),
                            B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.snd(B.snd(g_old)))),
                            B.app(B.const(rw.d_del_gates_ge), pair_f(B.prod(B.nat(), rw.gates_ty), B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), pair_f(B.nat(), rw.gates_ty, n, B.fst(C)), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn))), d1, B.app(B.const(rw.d_lt_b_false_of_ge), d1, k, hkd)),
                        )
                    )(pr.add(B.nat_lit(2), pr.add(n, k)), B.app(B.fst(C), B.succ(d1))),
                ),
            ),
        ),
    )

    # Wire-image helper under the two remaps `(sub_w i bi)` followed by `(del0 n1 ci)` as an explicit `IMPORT_DEF` (O(1) conv)!
    d_map2_w = sb.add_import_def(
        B.pis([("n1", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("w", B.nat())], lambda *_a: B.nat()),
        B.lams(
            [("n1", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("w", B.nat())],
            lambda n1, i, bi, ci, w: B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw_of(ci), F, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, w)))),
        ),
    )
    map2_w = lambda n1, i, bi, ci, w: B.app(B.const(d_map2_w), n1, i, bi, ci, w)
    d_map2_xi = sb.add_import_def(
        B.pis([("n1", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("w", B.nat())], lambda n1, i, bi, ci, w: B.arrow(B.idf(B.nat(), w, pr.add(B.nat_lit(2), i)), pr.nat_lt(map2_w(n1, i, bi, ci, w), B.nat_lit(2)))),
        B.lams(
            [("n1", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("w", B.nat())],
            lambda n1, i, bi, ci, w: B.lam(
                "heq", B.idf(B.nat(), w, pr.add(B.nat_lit(2), i)),
                lambda heq: (
                    lambda tw0, w1: pr.transport(
                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))),
                        cw_of(bi), map2_w(n1, i, bi, ci, w),
                        pr.sym(
                            B.nat(), map2_w(n1, i, bi, ci, w), cw_of(bi),
                            pr.trans(
                                B.nat(), map2_w(n1, i, bi, ci, w), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw_of(ci), F, cw_of(bi))), cw_of(bi),
                                pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw0, cw_of(ci), F, u))), w1, cw_of(bi), B.app(B.const(d_remap_fst_eq), pr.add(B.nat_lit(2), i), cw_of(bi), F, w, heq)),
                                B.app(B.const(d_remap_fst_lt), tw0, cw_of(ci), F, cw_of(bi), B.app(B.const(d_cw_lt_2p), bi, pr.add(n1, B.zero()))),
                            ),
                        ),
                        B.app(B.const(d_cw_lt2), bi),
                    )
                )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, w))),
            ),
        ),
    )
    d_map2_g0 = sb.add_import_def(
        B.pis([("n1", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("w", B.nat())], lambda n1, i, bi, ci, w: B.arrow(pr.nat_lt(i, B.succ(n1)), B.arrow(B.idf(B.nat(), w, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), pr.nat_lt(map2_w(n1, i, bi, ci, w), B.nat_lit(2))))),
        B.lams(
            [("n1", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("w", B.nat())],
            lambda n1, i, bi, ci, w: B.lam(
                "hi", pr.nat_lt(i, B.succ(n1)),
                lambda hi: B.lam(
                    "heq", B.idf(B.nat(), w, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                    lambda heq: (
                        lambda tw0, w1, hw1_eq: pr.transport(
                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))),
                            cw_of(ci), map2_w(n1, i, bi, ci, w),
                            pr.sym(B.nat(), map2_w(n1, i, bi, ci, w), cw_of(ci), B.app(B.const(d_remap_fst_eq), tw0, cw_of(ci), F, w1, hw1_eq)),
                            B.app(B.const(d_cw_lt2), ci),
                        )
                    )(
                        pr.add(B.nat_lit(2), pr.add(n1, B.zero())),
                        B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, w)),
                        pr.trans(
                            B.nat(),
                            B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, w)),
                            pr.pred(w),
                            pr.add(B.nat_lit(2), pr.add(n1, B.zero())),
                            B.app(
                                B.const(d_remap_fst_gt), pr.add(B.nat_lit(2), i), cw_of(bi), F, w,
                                pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), i), u)),
                                    pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), w, pr.sym(B.nat(), w, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), heq),
                                    B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(i), pr.add(B.succ(n1), B.zero()), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(i, u)), B.succ(n1), pr.add(B.succ(n1), B.zero()), pr.sym(B.nat(), pr.add(B.succ(n1), B.zero()), B.succ(n1), B.app(B.const(rw.d_add_zero_r), B.succ(n1))), hi)),
                                ),
                            ),
                            pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.pred(u)), w, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), heq),
                        ),
                    ),
                ),
            ),
        ),
    )
    d_map2_gk = sb.add_import_def(
        B.pis([("n1", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat()), ("w", B.nat())], lambda n1, i, bi, ci, k0, w: B.arrow(pr.nat_lt(i, B.succ(n1)), B.arrow(B.idf(B.nat(), w, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))), B.idf(B.nat(), map2_w(n1, i, bi, ci, w), pr.add(B.nat_lit(2), pr.add(n1, k0)))))),
        B.lams(
            [("n1", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat()), ("w", B.nat())],
            lambda n1, i, bi, ci, k0, w: B.lam(
                "hi", pr.nat_lt(i, B.succ(n1)),
                lambda hi: B.lam(
                    "heq", B.idf(B.nat(), w, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))),
                    lambda heq: (
                        lambda tw0, w1, h_w1: pr.trans(
                            B.nat(),
                            map2_w(n1, i, bi, ci, w),
                            pr.pred(w1),
                            pr.add(B.nat_lit(2), pr.add(n1, k0)),
                            B.app(
                                B.const(d_remap_fst_gt), tw0, cw_of(ci), F, w1,
                                pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(tw0, u)),
                                    pr.add(B.nat_lit(2), pr.add(n1, B.succ(k0))), w1, pr.sym(B.nat(), w1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k0))), h_w1),
                                    B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(pr.add(n1, B.zero())), pr.add(n1, B.succ(k0)), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(u), pr.add(n1, B.succ(k0)))), n1, pr.add(n1, B.zero()), pr.sym(B.nat(), pr.add(n1, B.zero()), n1, B.app(B.const(rw.d_add_zero_r), n1)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(n1), u)), B.succ(pr.add(n1, k0)), pr.add(n1, B.succ(k0)), pr.sym(B.nat(), pr.add(n1, B.succ(k0)), B.succ(pr.add(n1, k0)), B.app(B.const(rw.d_add_succ_r), n1, k0)), B.pair(pr.nat_le(B.succ(n1), B.succ(pr.add(n1, k0))), k0, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(n1, k0), pr.add(n1, k0), B.refl_f(B.nat(), pr.add(n1, k0))))))),
                                ),
                            ),
                            pr.trans(B.nat(), pr.pred(w1), pr.pred(B.succ(pr.add(B.nat_lit(2), pr.add(n1, k0)))), pr.add(B.nat_lit(2), pr.add(n1, k0)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.pred(u)), w1, B.succ(pr.add(B.nat_lit(2), pr.add(n1, k0))), pr.trans(B.nat(), w1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k0))), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k0))), h_w1, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), pr.add(n1, B.succ(k0)), B.succ(pr.add(n1, k0)), B.app(B.const(rw.d_add_succ_r), n1, k0)))), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, k0)))),
                        )
                    )(
                        pr.add(B.nat_lit(2), pr.add(n1, B.zero())),
                        B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, w)),
                        pr.trans(
                            B.nat(),
                            B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, w)),
                            pr.pred(w),
                            pr.add(B.nat_lit(2), pr.add(n1, B.succ(k0))),
                            B.app(
                                B.const(d_remap_fst_gt), pr.add(B.nat_lit(2), i), cw_of(bi), F, w,
                                pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), i), u)),
                                    pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0))), w, pr.sym(B.nat(), w, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0))), heq),
                                    B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(i), pr.add(B.succ(n1), B.succ(k0)), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), B.app(B.const(pr.nat_le_trans_d), B.succ(i), B.succ(n1), pr.add(B.succ(n1), B.succ(k0)), hi, B.pair(pr.nat_le(B.succ(n1), pr.add(B.succ(n1), B.succ(k0))), B.succ(k0), B.refl_f(B.nat(), pr.add(B.succ(n1), B.succ(k0)))))),
                                ),
                            ),
                            pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.pred(u)), w, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0))), heq),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Tiny O(1) projection lemmas for `d_mk_sub_ckt` (applied ONLY to abstract circuit variables!)
    d_fst_mk_sub = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s", B.nat()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s, i, bi: B.pi(
                "C", cc.circuit_ty(B.succ(n1), s),
                lambda C: B.pi(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.idf(rw.gates_ty, B.fst(B.app(B.const(gt.d_mk_sub_ckt), n1, s, i, bi, C, hi)), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s", B.nat()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s, i, bi: B.lam(
                "C", cc.circuit_ty(B.succ(n1), s),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.refl_f(rw.gates_ty, B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                ),
            ),
        ),
    )
    d_ow_mk_sub = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s", B.nat()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s, i, bi: B.pi(
                "C", cc.circuit_ty(B.succ(n1), s),
                lambda C: B.pi(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.idf(B.nat(), B.fst(B.snd(B.app(B.const(gt.d_mk_sub_ckt), n1, s, i, bi, C, hi))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C))))),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s", B.nat()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s, i, bi: B.lam(
                "C", cc.circuit_ty(B.succ(n1), s),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.refl_f(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C))))),
                ),
            ),
        ),
    )
    d_sub_u2_on_mk = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s", B.nat()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s, i, bi: B.pi(
                "C", cc.circuit_ty(B.succ(n1), s),
                lambda C: B.pi(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.arrow(cc.in_basis(B.succ(n1), s, B.const(cc.basis_u2_d), C), cc.in_basis(n1, s, B.const(cc.basis_u2_d), B.app(B.const(gt.d_mk_sub_ckt), n1, s, i, bi, C, hi))),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s", B.nat()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s, i, bi: B.lam(
                "C", cc.circuit_ty(B.succ(n1), s),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.lam("hb", cc.in_basis(B.succ(n1), s, B.const(cc.basis_u2_d), C), lambda hb: hb),
                ),
            ),
        ),
    )
    d_sub_gate_uv = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("j", B.nat())],
            lambda n1, s, i, bi, j: B.pi(
                "C", cc.circuit_ty(B.succ(n1), s),
                lambda C: B.pi(
                    "C1", cc.circuit_ty(n1, s),
                    lambda C1: B.arrow(
                        B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                        and_f(
                            B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(B.app(B.fst(C), j)))))),
                            B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.snd(B.snd(B.app(B.fst(C), j)))))),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("j", B.nat())],
            lambda n1, s, i, bi, j: B.lam(
                "C", cc.circuit_ty(B.succ(n1), s),
                lambda C: B.lam(
                    "C1", cc.circuit_ty(n1, s),
                    lambda C1: B.lam(
                        "hg1", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                        lambda hg1: (
                            lambda hg: pair_f(
                                B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(B.app(B.fst(C), j)))))),
                                B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.snd(B.snd(B.app(B.fst(C), j)))))),
                                pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.fst(B.snd(g))), B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi, j), hg),
                                pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.snd(B.snd(g))), B.app(B.fst(C1), j), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi, j), hg),
                            )
                        )(pr.cong(rw.gates_ty, cc.gate_ty, B.lam("gs", rw.gates_ty, lambda gs: B.app(gs, j)), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi), hg1)),
                    ),
                ),
            ),
        ),
    )

    # Existential `C1` (`d_mk_c1_ex`) -> Existential `C2` (`d_mk_c2_ex`): ZERO nested `d_del_gates(d_sub_gates ...)`!
    d_c1_res_ty = sb.add_import_def(
        B.pis([("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t())], lambda n1, s_rem, neg, i, bi: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(s_rem)), B.sort_f(0))),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s_rem, neg, i, bi: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.sigma(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: and_f(
                        B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                        and_f(
                            B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C))))),
                            and_f(
                                B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, B.succ(s_rem), B.const(cc.basis_u2_d), C1)),
                                cc.computes(n1, B.succ(s_rem), C1, fn_par(n1, bool_xor(neg, bi))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
    c1_res_ty = lambda n1, s_rem, neg, i, bi, C: B.app(B.const(d_c1_res_ty), n1, s_rem, neg, i, bi, C)

    d_pack_c1 = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s_rem, neg, i, bi: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.arrow(
                        B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                        B.arrow(
                            B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C))))),
                            B.arrow(
                                B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, B.succ(s_rem), B.const(cc.basis_u2_d), C1)),
                                B.arrow(cc.computes(n1, B.succ(s_rem), C1, fn_par(n1, bool_xor(neg, bi))), c1_res_ty(n1, s_rem, neg, i, bi, C)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s_rem, neg, i, bi: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.lam(
                        "hg1", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                        lambda hg1: B.lam(
                            "how1", B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C))))),
                            lambda how1: B.lam(
                                "hu2", B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, B.succ(s_rem), B.const(cc.basis_u2_d), C1)),
                                lambda hu2: B.lam(
                                    "hc1", cc.computes(n1, B.succ(s_rem), C1, fn_par(n1, bool_xor(neg, bi))),
                                    lambda hc1: B.pair(
                                        c1_res_ty(n1, s_rem, neg, i, bi, C), C1,
                                        pair_f(
                                            B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                                            and_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C))))), and_f(B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, B.succ(s_rem), B.const(cc.basis_u2_d), C1)), cc.computes(n1, B.succ(s_rem), C1, fn_par(n1, bool_xor(neg, bi))))),
                                            hg1,
                                            pair_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C))))), and_f(B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, B.succ(s_rem), B.const(cc.basis_u2_d), C1)), cc.computes(n1, B.succ(s_rem), C1, fn_par(n1, bool_xor(neg, bi)))), how1, pair_f(B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, B.succ(s_rem), B.const(cc.basis_u2_d), C1)), cc.computes(n1, B.succ(s_rem), C1, fn_par(n1, bool_xor(neg, bi))), hu2, hc1)),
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

    d_c1_comp = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s_rem, neg, i, bi: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.pi(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.arrow(
                        cc.computes(B.succ(n1), B.succ(s_rem), C, fn_par(B.succ(n1), neg)),
                        cc.computes(n1, B.succ(s_rem), B.app(B.const(gt.d_mk_sub_ckt), n1, B.succ(s_rem), i, bi, C, hi), fn_par(n1, bool_xor(neg, bi))),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s_rem, neg, i, bi: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.lam(
                        "hc", cc.computes(B.succ(n1), B.succ(s_rem), C, fn_par(B.succ(n1), neg)),
                        lambda hc: (
                            lambda C1: B.lam(
                                "x", cc.assign_ty,
                                lambda x: pr.trans(
                                    B.bool_t(), cc.eval_circuit(n1, B.succ(s_rem), C1, x),
                                    bool_xor(neg, bool_xor(bi, B.app(B.const(cc.parity_fn_d), n1, x))),
                                    bool_xor(bool_xor(neg, bi), B.app(B.const(cc.parity_fn_d), n1, x)),
                                    pr.trans(
                                        B.bool_t(), cc.eval_circuit(n1, B.succ(s_rem), C1, x),
                                        bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.succ(n1), B.app(B.const(rw.d_insert_bit), x, i, bi))),
                                        bool_xor(neg, bool_xor(bi, B.app(B.const(cc.parity_fn_d), n1, x))),
                                        pr.trans(B.bool_t(), cc.eval_circuit(n1, B.succ(s_rem), C1, x), cc.eval_circuit(B.succ(n1), B.succ(s_rem), C, B.app(B.const(rw.d_insert_bit), x, i, bi)), bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.succ(n1), B.app(B.const(rw.d_insert_bit), x, i, bi))), B.app(B.const(gt.d_sub_ckt), n1, B.succ(s_rem), i, bi, C, hi, x), B.app(hc, B.app(B.const(rw.d_insert_bit), x, i, bi))),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(neg, u)), B.app(B.const(cc.parity_fn_d), B.succ(n1), B.app(B.const(rw.d_insert_bit), x, i, bi)), bool_xor(bi, B.app(B.const(cc.parity_fn_d), n1, x)), B.app(B.const(rw.d_par_insert_bit), x, bi, n1, i, hi)),
                                    ),
                                    pr.sym(B.bool_t(), bool_xor(bool_xor(neg, bi), B.app(B.const(cc.parity_fn_d), n1, x)), bool_xor(neg, bool_xor(bi, B.app(B.const(cc.parity_fn_d), n1, x))), B.app(B.const(rw.d_xor_assoc), neg, bi, B.app(B.const(cc.parity_fn_d), n1, x))),
                                ),
                            )
                        )(B.app(B.const(gt.d_mk_sub_ckt), n1, B.succ(s_rem), i, bi, C, hi)),
                    ),
                ),
            ),
        ),
    )

    d_mk_c1_ex = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s_rem, neg, i, bi: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.arrow(pr.nat_lt(i, B.succ(n1)), B.arrow(cc.computes(B.succ(n1), B.succ(s_rem), C, fn_par(B.succ(n1), neg)), c1_res_ty(n1, s_rem, neg, i, bi, C))),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s_rem, neg, i, bi: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.lam(
                        "hc", cc.computes(B.succ(n1), B.succ(s_rem), C, fn_par(B.succ(n1), neg)),
                        lambda hc: B.app(
                            B.const(d_pack_c1), n1, s_rem, neg, i, bi, C,
                            B.app(B.const(gt.d_mk_sub_ckt), n1, B.succ(s_rem), i, bi, C, hi),
                            B.app(B.const(d_fst_mk_sub), n1, B.succ(s_rem), i, bi, C, hi),
                            B.app(B.const(d_ow_mk_sub), n1, B.succ(s_rem), i, bi, C, hi),
                            B.app(B.const(d_sub_u2_on_mk), n1, B.succ(s_rem), i, bi, C, hi),
                            B.app(B.const(d_c1_comp), n1, s_rem, neg, i, bi, C, hi, hc),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_c1_g0_const_abs = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, i, bi, ci: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.arrow(
                        B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                        B.arrow(
                            B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                            B.arrow(
                                B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw_of(ci), F))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.lam(
                        "hg1", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                        lambda hg1: B.lam(
                            "hu0", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                            lambda hu0: B.lam(
                                "hrow", B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                lambda hrow: (
                                    lambda sg, tw0, op0, u0, v0: pr.transport(
                                        rw.gates_ty,
                                        B.lam("gs", rw.gates_ty, lambda gs: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, gs, x, B.nat_lit(1), tw0), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, gs, x, B.zero()), cw_of(ci), F)))),
                                        sg, B.fst(C1), pr.sym(rw.gates_ty, B.fst(C1), sg, hg1),
                                        B.lam(
                                            "x", cc.assign_ty,
                                            lambda x: (
                                                lambda u1, v1: pr.trans(
                                                    B.bool_t(),
                                                    B.app(B.const(cc.eval_table_d), n1, sg, x, B.nat_lit(1), tw0),
                                                    ci,
                                                    B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, sg, x, B.zero()), cw_of(ci), F),
                                                    pr.trans(
                                                        B.bool_t(),
                                                        B.app(B.const(cc.eval_table_d), n1, sg, x, B.nat_lit(1), tw0),
                                                        B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), x, u1), B.app(B.const(cc.eval_init_d), x, v1)),
                                                        ci,
                                                        B.app(B.const(rw.d_eval_table_at_g), n1, sg, x, B.zero()),
                                                        pr.trans(
                                                            B.bool_t(),
                                                            B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), x, u1), B.app(B.const(cc.eval_init_d), x, v1)),
                                                            B.app(B.const(cc.eval_b2), op0, bi, B.app(B.const(cc.eval_init_d), x, v1)),
                                                            ci,
                                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), op0, a, B.app(B.const(cc.eval_init_d), x, v1))), B.app(B.const(cc.eval_init_d), x, u1), bi, pr.trans(B.bool_t(), B.app(B.const(cc.eval_init_d), x, u1), B.app(B.const(cc.eval_init_d), x, cw_of(bi)), bi, pr.cong(B.nat(), B.bool_t(), B.lam("w", B.nat(), lambda w: B.app(B.const(cc.eval_init_d), x, w)), u1, cw_of(bi), B.app(B.const(d_remap_fst_eq), pr.add(B.nat_lit(2), i), cw_of(bi), F, u0, hu0)), B.app(B.const(d_eval_init_cw), x, bi))),
                                                            B.app(hrow, B.app(B.const(cc.eval_init_d), x, v1)),
                                                        ),
                                                    ),
                                                    pr.sym(B.bool_t(), B.app(B.const(cc.eval_init_d), x, cw_of(ci)), ci, B.app(B.const(d_eval_init_cw), x, ci)),
                                                )
                                            )(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, u0)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, v0))),
                                        ),
                                    )
                                )(B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.fst(B.app(B.fst(C), B.zero())), B.fst(B.snd(B.app(B.fst(C), B.zero()))), B.snd(B.snd(B.app(B.fst(C), B.zero())))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Pointwise `c2_uv_ty` (ZERO `d_del_gates(d_sub_gates ...)` in ANY type, O(1) `conv`!)
    d_c2_uv_ty = sb.add_import_def(
        B.pis([("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())], lambda n1, s_rem, i, bi, ci: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(s_rem)), B.arrow(cc.circuit_ty(n1, s_rem), B.sort_f(0)))),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C2", cc.circuit_ty(n1, s_rem),
                    lambda C2: B.pi(
                        "j", B.nat(),
                        lambda j: and_f(
                            B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C2), j))), map2_w(n1, i, bi, ci, B.fst(B.snd(B.app(B.fst(C), B.succ(j)))))),
                            B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C2), j))), map2_w(n1, i, bi, ci, B.snd(B.snd(B.app(B.fst(C), B.succ(j)))))),
                        ),
                    ),
                ),
            ),
        ),
    )
    c2_uv_ty = lambda n1, s_rem, i, bi, ci, C, C2: B.app(B.const(d_c2_uv_ty), n1, s_rem, i, bi, ci, C, C2)

    d_del0_uv_all = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("ci", B.bool_t())],
            lambda n1, s_rem, ci: B.pi(
                "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                lambda C1: B.pi(
                    "C2", cc.circuit_ty(n1, s_rem),
                    lambda C2: B.arrow(
                        B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C2), j), B.app(B.const(rw.d_del_gates), n1, B.fst(C1), B.zero(), cw_of(ci), F, j))),
                        B.pi(
                            "j", B.nat(),
                            lambda j: and_f(
                                B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C2), j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw_of(ci), F, B.fst(B.snd(B.app(B.fst(C1), B.succ(j))))))),
                                B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C2), j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw_of(ci), F, B.snd(B.snd(B.app(B.fst(C1), B.succ(j))))))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("ci", B.bool_t())],
            lambda n1, s_rem, ci: B.lam(
                "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                lambda C1: B.lam(
                    "C2", cc.circuit_ty(n1, s_rem),
                    lambda C2: B.lam(
                        "hg_pt", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C2), j), B.app(B.const(rw.d_del_gates), n1, B.fst(C1), B.zero(), cw_of(ci), F, j))),
                        lambda hg_pt: B.lam(
                            "j", B.nat(),
                            lambda j: B.app(B.const(d_del_abs_gate_ge_uv), n1, s_rem, B.zero(), cw_of(ci), F, j, C1, B.pair(pr.nat_le(B.zero(), j), j, B.refl_f(B.nat(), j)), C2, hg_pt),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_sub_uv_all = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s_rem, i, bi: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.arrow(
                        B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                        B.pi(
                            "j", B.nat(),
                            lambda j: and_f(
                                B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(B.app(B.fst(C), B.succ(j))))))),
                                B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.snd(B.snd(B.app(B.fst(C), B.succ(j))))))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t())],
            lambda n1, s_rem, i, bi: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.lam(
                        "hg1", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                        lambda hg1: B.lam(
                            "j", B.nat(),
                            lambda j: B.app(B.const(d_sub_gate_uv), n1, B.succ(s_rem), i, bi, B.succ(j), C, C1, hg1),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_c2_uv_combine = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, i, bi, ci: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, s_rem),
                        lambda C2: B.arrow(
                            B.pi(
                                "j", B.nat(),
                                lambda j: and_f(
                                    B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C2), j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw_of(ci), F, B.fst(B.snd(B.app(B.fst(C1), B.succ(j))))))),
                                    B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C2), j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw_of(ci), F, B.snd(B.snd(B.app(B.fst(C1), B.succ(j))))))),
                                ),
                            ),
                            B.arrow(
                                B.pi(
                                    "j", B.nat(),
                                    lambda j: and_f(
                                        B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(B.app(B.fst(C), B.succ(j))))))),
                                        B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.snd(B.snd(B.app(B.fst(C), B.succ(j))))))),
                                    ),
                                ),
                                c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, s_rem),
                        lambda C2: B.lam(
                            "hdel_all",
                            B.pi(
                                "j", B.nat(),
                                lambda j: and_f(
                                    B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C2), j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw_of(ci), F, B.fst(B.snd(B.app(B.fst(C1), B.succ(j))))))),
                                    B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C2), j))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw_of(ci), F, B.snd(B.snd(B.app(B.fst(C1), B.succ(j))))))),
                                ),
                            ),
                            lambda hdel_all: B.lam(
                                "hsub_all",
                                B.pi(
                                    "j", B.nat(),
                                    lambda j: and_f(
                                        B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(B.app(B.fst(C), B.succ(j))))))),
                                        B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.snd(B.snd(B.app(B.fst(C), B.succ(j))))))),
                                    ),
                                ),
                                lambda hsub_all: B.lam(
                                    "j", B.nat(),
                                    lambda j: (
                                        lambda tw0, g2, hdel, hsub: pair_f(
                                            B.idf(B.nat(), B.fst(B.snd(g2)), map2_w(n1, i, bi, ci, B.fst(B.snd(B.app(B.fst(C), B.succ(j)))))),
                                            B.idf(B.nat(), B.snd(B.snd(g2)), map2_w(n1, i, bi, ci, B.snd(B.snd(B.app(B.fst(C), B.succ(j)))))),
                                            pr.trans(
                                                B.nat(), B.fst(B.snd(g2)), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw_of(ci), F, B.fst(B.snd(B.app(B.fst(C1), B.succ(j)))))), map2_w(n1, i, bi, ci, B.fst(B.snd(B.app(B.fst(C), B.succ(j))))),
                                                B.fst(hdel),
                                                pr.cong(B.nat(), B.nat(), B.lam("w", B.nat(), lambda w: B.fst(B.app(B.const(rw.d_remap_w), tw0, cw_of(ci), F, w))), B.fst(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(B.app(B.fst(C), B.succ(j)))))), B.fst(hsub)),
                                            ),
                                            pr.trans(
                                                B.nat(), B.snd(B.snd(g2)), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw_of(ci), F, B.snd(B.snd(B.app(B.fst(C1), B.succ(j)))))), map2_w(n1, i, bi, ci, B.snd(B.snd(B.app(B.fst(C), B.succ(j))))),
                                                B.snd(hdel),
                                                pr.cong(B.nat(), B.nat(), B.lam("w", B.nat(), lambda w: B.fst(B.app(B.const(rw.d_remap_w), tw0, cw_of(ci), F, w))), B.snd(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.snd(B.snd(B.app(B.fst(C), B.succ(j)))))), B.snd(hsub)),
                                            ),
                                        )
                                    )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.app(B.fst(C2), j), B.app(hdel_all, j), B.app(hsub_all, j)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_c2_uv_from_hsub = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, i, bi, ci: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.arrow(
                        B.pi(
                            "j", B.nat(),
                            lambda j: and_f(
                                B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(B.app(B.fst(C), B.succ(j))))))),
                                B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.snd(B.snd(B.app(B.fst(C), B.succ(j))))))),
                            ),
                        ),
                        B.pi(
                            "C2", cc.circuit_ty(n1, s_rem),
                            lambda C2: B.arrow(
                                B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C2), j), B.app(B.const(rw.d_del_gates), n1, B.fst(C1), B.zero(), cw_of(ci), F, j))),
                                c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.lam(
                        "hsub_all",
                        B.pi(
                            "j", B.nat(),
                            lambda j: and_f(
                                B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(B.app(B.fst(C), B.succ(j))))))),
                                B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(j)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.snd(B.snd(B.app(B.fst(C), B.succ(j))))))),
                            ),
                        ),
                        lambda hsub_all: B.lam(
                            "C2", cc.circuit_ty(n1, s_rem),
                            lambda C2: B.lam(
                                "hg_pt", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C2), j), B.app(B.const(rw.d_del_gates), n1, B.fst(C1), B.zero(), cw_of(ci), F, j))),
                                lambda hg_pt: B.app(B.const(d_c2_uv_combine), n1, s_rem, i, bi, ci, C, C1, C2, B.app(B.const(d_del0_uv_all), n1, s_rem, ci, C1, C2, hg_pt), hsub_all),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_c2_uv_of_c1_abs = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, i, bi, ci: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.arrow(
                        B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                        B.pi(
                            "C2", cc.circuit_ty(n1, s_rem),
                            lambda C2: B.arrow(
                                B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C2), j), B.app(B.const(rw.d_del_gates), n1, B.fst(C1), B.zero(), cw_of(ci), F, j))),
                                c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.lam(
                        "hg1", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                        lambda hg1: B.app(B.const(d_c2_uv_from_hsub), n1, s_rem, i, bi, ci, C, C1, B.app(B.const(d_sub_uv_all), n1, s_rem, i, bi, C, C1, hg1)),
                    ),
                ),
            ),
        ),
    )

    d_c2_res_ty = sb.add_import_def(
        B.pis([("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())], lambda n1, s_rem, neg, i, bi, ci: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(s_rem)), B.sort_f(0))),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, neg, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.sigma(
                    "C2", cc.circuit_ty(n1, s_rem),
                    lambda C2: and_f(
                        c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                        and_f(
                            B.idf(B.nat(), B.fst(B.snd(C2)), map2_w(n1, i, bi, ci, B.fst(B.snd(C)))),
                            and_f(
                                B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, s_rem, B.const(cc.basis_u2_d), C2)),
                                cc.computes(n1, s_rem, C2, fn_par(n1, bool_xor(neg, bi))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
    c2_res_ty = lambda n1, s_rem, neg, i, bi, ci, C: B.app(B.const(d_c2_res_ty), n1, s_rem, neg, i, bi, ci, C)

    d_pack_c2 = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, neg, i, bi, ci: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.pi(
                    "C2", cc.circuit_ty(n1, s_rem),
                    lambda C2: B.arrow(
                        c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                        B.arrow(
                            B.idf(B.nat(), B.fst(B.snd(C2)), map2_w(n1, i, bi, ci, B.fst(B.snd(C)))),
                            B.arrow(
                                B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, s_rem, B.const(cc.basis_u2_d), C2)),
                                B.arrow(cc.computes(n1, s_rem, C2, fn_par(n1, bool_xor(neg, bi))), c2_res_ty(n1, s_rem, neg, i, bi, ci, C)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, neg, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C2", cc.circuit_ty(n1, s_rem),
                    lambda C2: B.lam(
                        "huv2", c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                        lambda huv2: B.lam(
                            "how2", B.idf(B.nat(), B.fst(B.snd(C2)), map2_w(n1, i, bi, ci, B.fst(B.snd(C)))),
                            lambda how2: B.lam(
                                "hu2", B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, s_rem, B.const(cc.basis_u2_d), C2)),
                                lambda hu2: B.lam(
                                    "hc2", cc.computes(n1, s_rem, C2, fn_par(n1, bool_xor(neg, bi))),
                                    lambda hc2: B.pair(
                                        c2_res_ty(n1, s_rem, neg, i, bi, ci, C), C2,
                                        pair_f(
                                            c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                                            and_f(B.idf(B.nat(), B.fst(B.snd(C2)), map2_w(n1, i, bi, ci, B.fst(B.snd(C)))), and_f(B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, s_rem, B.const(cc.basis_u2_d), C2)), cc.computes(n1, s_rem, C2, fn_par(n1, bool_xor(neg, bi))))),
                                            huv2,
                                            pair_f(B.idf(B.nat(), B.fst(B.snd(C2)), map2_w(n1, i, bi, ci, B.fst(B.snd(C)))), and_f(B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, s_rem, B.const(cc.basis_u2_d), C2)), cc.computes(n1, s_rem, C2, fn_par(n1, bool_xor(neg, bi)))), how2, pair_f(B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, s_rem, B.const(cc.basis_u2_d), C2)), cc.computes(n1, s_rem, C2, fn_par(n1, bool_xor(neg, bi))), hu2, hc2)),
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

    p_c2_ty = B.prod(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(B.bool_t(), B.prod(B.bool_t(), B.bool_t())))
    def _c2_hs_ty(n1, s_rem, neg, i, bi, ci, C, C1):
        return and_f(
            and_f(
                and_f(pr.nat_le(B.zero(), s_rem), pr.nat_lt(cw_of(ci), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))),
                and_f(
                    B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                    B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C))))),
                ),
            ),
            and_f(
                B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, B.succ(s_rem), B.const(cc.basis_u2_d), C1)),
                and_f(
                    cc.computes(n1, B.succ(s_rem), C1, fn_par(n1, bool_xor(neg, bi))),
                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw_of(ci), F))),
                ),
            ),
        )

    d_c2_how_trans = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, i, bi, ci: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, s_rem),
                        lambda C2: B.arrow(
                            B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw_of(ci), F, B.fst(B.snd(C1))))),
                            B.arrow(
                                B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C))))),
                                B.idf(B.nat(), B.fst(B.snd(C2)), map2_w(n1, i, bi, ci, B.fst(B.snd(C)))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, s_rem),
                        lambda C2: B.lam(
                            "how_del", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw_of(ci), F, B.fst(B.snd(C1))))),
                            lambda how_del: B.lam(
                                "how1", B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C))))),
                                lambda how1: (
                                    lambda tw0: pr.trans(
                                        B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw_of(ci), F, B.fst(B.snd(C1)))), map2_w(n1, i, bi, ci, B.fst(B.snd(C))),
                                        how_del,
                                        pr.cong(B.nat(), B.nat(), B.lam("w", B.nat(), lambda w: B.fst(B.app(B.const(rw.d_remap_w), tw0, cw_of(ci), F, w))), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C)))), how1),
                                    )
                                )(pr.add(B.nat_lit(2), pr.add(n1, B.zero()))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_del0_u2_imp = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("ci", B.bool_t())],
            lambda n1, s_rem, ci: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.arrow(
                        B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, B.succ(s_rem), B.const(cc.basis_u2_d), C1)),
                        B.pi(
                            "C2", cc.circuit_ty(n1, s_rem),
                            lambda C2: B.arrow(
                                B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C2), j), B.app(B.const(rw.d_del_gates), n1, B.fst(C1), B.zero(), cw_of(ci), F, j))),
                                B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, s_rem, B.const(cc.basis_u2_d), C2)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("ci", B.bool_t())],
            lambda n1, s_rem, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                    lambda C1: B.lam(
                        "hu2_1", B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, B.succ(s_rem), B.const(cc.basis_u2_d), C1)),
                        lambda hu2_1: B.lam(
                            "C2", cc.circuit_ty(n1, s_rem),
                            lambda C2: B.lam(
                                "hg_pt", B.pi("j", B.nat(), lambda j: B.idf(cc.gate_ty, B.app(B.fst(C2), j), B.app(B.const(rw.d_del_gates), n1, B.fst(C1), B.zero(), cw_of(ci), F, j))),
                                lambda hg_pt: B.lam(
                                    "hb", cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C),
                                    lambda hb: B.app(B.const(d_del_abs_u2), n1, s_rem, B.zero(), cw_of(ci), F, C1, B.app(hu2_1, hb), C2, hg_pt),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_c2_of_c1_db = sb.add_import_def(
        B.pi(
            "p", p_c2_ty,
            lambda p: (
                lambda n1, s_rem, i, neg, bi, ci: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                        lambda C1: B.arrow(
                            _c2_hs_ty(n1, s_rem, neg, i, bi, ci, C, C1),
                            B.arrow(del_basic_ty(n1, s_rem, B.zero(), cw_of(ci), F, C1), c2_res_ty(n1, s_rem, neg, i, bi, ci, C)),
                        ),
                    ),
                )
            )(B.fst(B.fst(p)), B.fst(B.snd(B.fst(p))), B.snd(B.snd(B.fst(p))), B.fst(B.snd(p)), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p)))),
        ),
        B.lam(
            "p", p_c2_ty,
            lambda p: (
                lambda n1, s_rem, i, neg, bi, ci: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(s_rem)),
                        lambda C1: B.lam(
                            "hs", _c2_hs_ty(n1, s_rem, neg, i, bi, ci, C, C1),
                            lambda hs: B.lam(
                                "db", del_basic_ty(n1, s_rem, B.zero(), cw_of(ci), F, C1),
                                lambda db: (
                                    lambda hh0, hg1, how1, hu2_1, hc1, hkeq, C2, hg_pt, how_del: B.app(
                                        B.const(d_pack_c2), n1, s_rem, neg, i, bi, ci, C, C2,
                                        B.app(B.const(d_c2_uv_of_c1_abs), n1, s_rem, i, bi, ci, C, C1, hg1, C2, hg_pt),
                                        B.app(B.const(d_c2_how_trans), n1, s_rem, i, bi, ci, C, C1, C2, how_del, how1),
                                        B.app(B.const(d_del0_u2_imp), n1, s_rem, ci, C, C1, hu2_1, C2, hg_pt),
                                        B.app(B.const(d_del_abs_eval_par_f), n1, s_rem, B.zero(), cw_of(ci), bool_xor(neg, bi), C1, hh0, hkeq, C2, hg_pt, how_del, hc1),
                                    )
                                )(B.fst(B.fst(hs)), B.fst(B.snd(B.fst(hs))), B.snd(B.snd(B.fst(hs))), B.fst(B.snd(hs)), B.fst(B.snd(B.snd(hs))), B.snd(B.snd(B.snd(hs))), B.fst(db), B.fst(B.snd(db)), B.snd(B.snd(db))),
                            ),
                        ),
                    ),
                )
            )(B.fst(B.fst(p)), B.fst(B.snd(B.fst(p))), B.snd(B.snd(B.fst(p))), B.fst(B.snd(p)), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p)))),
        ),
    )

    d_c2_of_c1 = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, neg, i, bi, ci: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.arrow(
                    B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                    B.arrow(
                        B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                        B.arrow(c1_res_ty(n1, s_rem, neg, i, bi, C), c2_res_ty(n1, s_rem, neg, i, bi, ci, C)),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, neg, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "hu0", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                    lambda hu0: B.lam(
                        "hrow", B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                        lambda hrow: B.lam(
                            "res1", c1_res_ty(n1, s_rem, neg, i, bi, C),
                            lambda res1: (
                                lambda C1, hg1, how1, hu2_1, hc1, hh0: (
                                    lambda t_hh0, t_hg1, t_how1, t_hu2, t_hc1, t_hkeq: B.app(
                                        B.const(d_c2_of_c1_db),
                                        pair_f(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(B.bool_t(), B.prod(B.bool_t(), B.bool_t())), pair_f(B.nat(), B.prod(B.nat(), B.nat()), n1, pair_f(B.nat(), B.nat(), s_rem, i)), pair_f(B.bool_t(), B.prod(B.bool_t(), B.bool_t()), neg, pair_f(B.bool_t(), B.bool_t(), bi, ci))),
                                        C, C1,
                                        pair_f(
                                            and_f(t_hh0, and_f(t_hg1, t_how1)),
                                            and_f(t_hu2, and_f(t_hc1, t_hkeq)),
                                            pair_f(t_hh0, and_f(t_hg1, t_how1), hh0, pair_f(t_hg1, t_how1, hg1, how1)),
                                            pair_f(t_hu2, and_f(t_hc1, t_hkeq), hu2_1, pair_f(t_hc1, t_hkeq, hc1, B.app(B.const(d_c1_g0_const_abs), n1, s_rem, i, bi, ci, C, C1, hg1, hu0, hrow))),
                                        ),
                                        B.app(B.const(d_mk_del_basic_ex), n1, s_rem, B.zero(), cw_of(ci), F, C1, hh0),
                                    )
                                )(
                                    and_f(pr.nat_le(B.zero(), s_rem), pr.nat_lt(cw_of(ci), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))),
                                    B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), i, bi)),
                                    B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), i), cw_of(bi), F, B.fst(B.snd(C))))),
                                    B.arrow(cc.in_basis(B.succ(n1), B.succ(s_rem), B.const(cc.basis_u2_d), C), cc.in_basis(n1, B.succ(s_rem), B.const(cc.basis_u2_d), C1)),
                                    cc.computes(n1, B.succ(s_rem), C1, fn_par(n1, bool_xor(neg, bi))),
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw_of(ci), F))),
                                )
                            )(B.fst(res1), B.fst(B.snd(res1)), B.fst(B.snd(B.snd(res1))), B.fst(B.snd(B.snd(B.snd(res1)))), B.snd(B.snd(B.snd(B.snd(res1)))), pair_f(pr.nat_le(B.zero(), s_rem), pr.nat_lt(cw_of(ci), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.pair(pr.nat_le(B.zero(), s_rem), s_rem, B.refl_f(B.nat(), s_rem)), B.app(B.const(d_cw_lt_2p), ci, pr.add(n1, B.zero())))),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_mk_c2_ex = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, neg, i, bi, ci: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.arrow(
                    pr.nat_lt(i, B.succ(n1)),
                    B.arrow(
                        B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                        B.arrow(
                            B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                            B.arrow(cc.computes(B.succ(n1), B.succ(s_rem), C, fn_par(B.succ(n1), neg)), c2_res_ty(n1, s_rem, neg, i, bi, ci, C)),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s_rem, neg, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.lam(
                        "hu0", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                        lambda hu0: B.lam(
                            "hrow", B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                            lambda hrow: B.lam(
                                "hc", cc.computes(B.succ(n1), B.succ(s_rem), C, fn_par(B.succ(n1), neg)),
                                lambda hc: B.app(B.const(d_c2_of_c1), n1, s_rem, neg, i, bi, ci, C, hu0, hrow, B.app(B.const(d_mk_c1_ex), n1, s_rem, neg, i, bi, C, hi, hc)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # 7. Subcase 3a (`c0 != k0`, `s = succ (succ (succ s3))`): delete 2 distinct deg gates in `C2` -> `kR(dv=1, dg=3)`!
    d_u2_kr_res = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s3", B.nat()), ("neg3", B.bool_t())],
            lambda n1, s3, neg3: B.pi(
                "C3", cc.circuit_ty(n1, B.succ(s3)),
                lambda C3: B.arrow(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.arrow(gt.del_ex_res_ty(n1, s3, fn_par(n1, neg3), C3), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))))),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s3", B.nat()), ("neg3", B.bool_t())],
            lambda n1, s3, neg3: B.lam(
                "C3", cc.circuit_ty(n1, B.succ(s3)),
                lambda C3: B.lam(
                    "hb3", cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3),
                    lambda hb3: B.lam(
                        "res", gt.del_ex_res_ty(n1, s3, fn_par(n1, neg3), C3),
                        lambda res: (
                            lambda C4, on, ev4, u2_4: B.lam(
                                "_kL", kl_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                                lambda _kL: B.lam(
                                    "kR", kr_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                                    lambda kR: B.app(
                                        kR, n1, B.nat_lit(1), B.nat_lit(3), s3, fn_par(n1, bool_xor(on, neg3)), C4,
                                        B.pair(pr.nat_lt(n1, B.succ(n1)), B.zero(), B.app(B.const(rw.d_add_zero_r), B.succ(n1))),
                                        B.app(B.const(H.d_add1_r), n1),
                                        B.app(B.const(H.d_add3_le), s3),
                                        B.app(B.const(pr.nat_le_refl_d), B.nat_lit(3)),
                                        mk_fam_par(n1, bool_xor(on, neg3)),
                                        B.app(u2_4, hb3),
                                        B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(n1, s3, C4, x), bool_xor(on, bool_xor(neg3, B.app(B.const(cc.parity_fn_d), n1, x))), bool_xor(bool_xor(on, neg3), B.app(B.const(cc.parity_fn_d), n1, x)), B.app(ev4, x), pr.sym(B.bool_t(), bool_xor(bool_xor(on, neg3), B.app(B.const(cc.parity_fn_d), n1, x)), bool_xor(on, bool_xor(neg3, B.app(B.const(cc.parity_fn_d), n1, x))), B.app(B.const(rw.d_xor_assoc), on, neg3, B.app(B.const(cc.parity_fn_d), n1, x))))),
                                    ),
                                ),
                            )
                        )(B.fst(res), B.fst(B.snd(res)), B.fst(B.snd(B.snd(res))), B.snd(B.snd(B.snd(res)))),
                    ),
                ),
            ),
        ),
    )

    # Delete `hi` (`lo < hi <= succ s3`) preserving `lo` (`d_del_gates_lt`), then delete `lo` -> `kR(dv=1, dg=3)`!
    d_u2_del2_ordered_step2 = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s3", B.nat()), ("neg3", B.bool_t()), ("lo", B.nat())],
            lambda n1, s3, neg3, lo: B.pi(
                "C3", cc.circuit_ty(n1, B.succ(s3)),
                lambda C3: B.arrow(pr.nat_le(lo, s3), B.arrow(H.deg_c(B.app(B.fst(C3), lo)), B.arrow(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.arrow(cc.computes(n1, B.succ(s3), C3, fn_par(n1, neg3)), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))))))),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s3", B.nat()), ("neg3", B.bool_t()), ("lo", B.nat())],
            lambda n1, s3, neg3, lo: B.lam(
                "C3", cc.circuit_ty(n1, B.succ(s3)),
                lambda C3: B.lam(
                    "hlo", pr.nat_le(lo, s3),
                    lambda hlo: B.lam(
                        "hdeg", H.deg_c(B.app(B.fst(C3), lo)),
                        lambda hdeg: B.lam(
                            "hb3", cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3),
                            lambda hb3: B.lam(
                                "hc3", cc.computes(n1, B.succ(s3), C3, fn_par(n1, neg3)),
                                lambda hc3: B.app(
                                    B.const(d_u2_kr_res), n1, s3, neg3, C3, hb3,
                                    B.app(B.const(gt.d_del_deg_ex), n1, s3, lo, fn_par(n1, neg3), C3, pair_f(cc.computes(n1, B.succ(s3), C3, fn_par(n1, neg3)), and_f(pr.nat_le(lo, s3), H.deg_c(B.app(B.fst(C3), lo))), hc3, pair_f(pr.nat_le(lo, s3), H.deg_c(B.app(B.fst(C3), lo)), hlo, hdeg))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_u2_del2_ordered_cont = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s3", B.nat()), ("neg3", B.bool_t()), ("lo", B.nat()), ("hi_g", B.nat())],
            lambda n1, s3, neg3, lo, hi_g: B.pi(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.pi(
                    "C3", cc.circuit_ty(n1, B.succ(s3)),
                    lambda C3: B.arrow(
                        pr.nat_lt(lo, hi_g),
                        B.arrow(
                            pr.nat_le(hi_g, B.succ(s3)),
                            B.arrow(
                                H.deg_c(B.app(B.fst(C2), lo)),
                                B.arrow(
                                    B.idf(cc.gate_ty, B.app(B.fst(C3), lo), B.app(B.fst(C2), lo)),
                                    B.arrow(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.arrow(cc.computes(n1, B.succ(s3), C3, fn_par(n1, neg3)), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s3", B.nat()), ("neg3", B.bool_t()), ("lo", B.nat()), ("hi_g", B.nat())],
            lambda n1, s3, neg3, lo, hi_g: B.lam(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.lam(
                    "C3", cc.circuit_ty(n1, B.succ(s3)),
                    lambda C3: B.lam(
                        "hlh", pr.nat_lt(lo, hi_g),
                        lambda hlh: B.lam(
                            "hhi", pr.nat_le(hi_g, B.succ(s3)),
                            lambda hhi: B.lam(
                                "hd_lo", H.deg_c(B.app(B.fst(C2), lo)),
                                lambda hd_lo: B.lam(
                                    "hg_eq", B.idf(cc.gate_ty, B.app(B.fst(C3), lo), B.app(B.fst(C2), lo)),
                                    lambda hg_eq: B.lam(
                                        "hb3", cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3),
                                        lambda hb3: B.lam(
                                            "hc3", cc.computes(n1, B.succ(s3), C3, fn_par(n1, neg3)),
                                            lambda hc3: B.app(
                                                B.const(d_u2_del2_ordered_step2), n1, s3, neg3, lo, C3,
                                                B.app(B.const(rw.d_le_of_lt_succ), lo, s3, B.app(B.const(pr.nat_le_trans_d), B.succ(lo), hi_g, B.succ(s3), hlh, hhi)),
                                                pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: H.deg_c(g)), B.app(B.fst(C2), lo), B.app(B.fst(C3), lo), pr.sym(cc.gate_ty, B.app(B.fst(C3), lo), B.app(B.fst(C2), lo), hg_eq), hd_lo),
                                                hb3, hc3,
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

    p_ord_ty = B.prod(B.prod(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.nat())), B.prod(B.nat(), B.prod(B.bool_t(), B.bool_t())))
    def _ord_hs_ty(n1, s3, neg2, lo, hi_g, rw_w, rn, C2):
        return and_f(
            and_f(
                and_f(pr.nat_le(hi_g, B.succ(s3)), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n1, hi_g)))),
                and_f(pr.nat_lt(lo, hi_g), H.deg_c(B.app(B.fst(C2), lo))),
            ),
            and_f(
                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(hi_g), pr.add(B.nat_lit(2), pr.add(n1, hi_g))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, hi_g), rw_w, rn))),
                and_f(cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2), cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2))),
            ),
        )

    d_u2_del2_ordered_db = sb.add_import_def(
        B.pi(
            "p", p_ord_ty,
            lambda p: (
                lambda n1, s3, lo, hi_g, rw_w, neg2, rn: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.arrow(
                        _ord_hs_ty(n1, s3, neg2, lo, hi_g, rw_w, rn, C2),
                        B.arrow(del_basic_ty(n1, B.succ(s3), hi_g, rw_w, rn, C2), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3))))),
                    ),
                )
            )(B.fst(B.fst(B.fst(p))), B.snd(B.fst(B.fst(p))), B.fst(B.snd(B.fst(p))), B.snd(B.snd(B.fst(p))), B.fst(B.snd(p)), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p)))),
        ),
        B.lam(
            "p", p_ord_ty,
            lambda p: (
                lambda n1, s3, lo, hi_g, rw_w, neg2, rn: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "hs", _ord_hs_ty(n1, s3, neg2, lo, hi_g, rw_w, rn, C2),
                        lambda hs: B.lam(
                            "db", del_basic_ty(n1, B.succ(s3), hi_g, rw_w, rn, C2),
                            lambda db: (
                                lambda hh, hlh, hd_lo, hkeq, hb2, hc2, C3, hg_pt, how_del: B.app(
                                    B.const(d_u2_del2_ordered_cont), n1, s3,
                                    bool_xor(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, hi_g)), rw_w, rn, B.fst(B.snd(C2)))), neg2),
                                    lo, hi_g, C2, C3, hlh, B.fst(hh), hd_lo,
                                    B.app(B.const(d_del_abs_gate_lt), n1, B.succ(s3), hi_g, rw_w, rn, lo, C2, hlh, C3, hg_pt),
                                    B.app(B.const(d_del_abs_u2), n1, B.succ(s3), hi_g, rw_w, rn, C2, hb2, C3, hg_pt),
                                    B.app(B.const(d_del_abs_eval_par), n1, B.succ(s3), hi_g, rw_w, rn, neg2, C2, hh, hkeq, C3, hg_pt, how_del, hc2),
                                )
                            )(B.fst(B.fst(hs)), B.fst(B.snd(B.fst(hs))), B.snd(B.snd(B.fst(hs))), B.fst(B.snd(hs)), B.fst(B.snd(B.snd(hs))), B.snd(B.snd(B.snd(hs))), B.fst(db), B.fst(B.snd(db)), B.snd(B.snd(db))),
                        ),
                    ),
                )
            )(B.fst(B.fst(B.fst(p))), B.snd(B.fst(B.fst(p))), B.fst(B.snd(B.fst(p))), B.snd(B.snd(B.fst(p))), B.fst(B.snd(p)), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p)))),
        ),
    )

    d_u2_del2_ordered_hh = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s3", B.nat()), ("neg2", B.bool_t()), ("lo", B.nat()), ("hi_g", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n1, s3, neg2, lo, hi_g, rw_w, rn: B.pi(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.pi(
                    "hh", and_f(pr.nat_le(hi_g, B.succ(s3)), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n1, hi_g)))),
                    lambda hh: B.arrow(
                        pr.nat_lt(lo, hi_g),
                        B.arrow(
                            H.deg_c(B.app(B.fst(C2), lo)),
                            B.arrow(
                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(hi_g), pr.add(B.nat_lit(2), pr.add(n1, hi_g))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, hi_g), rw_w, rn))),
                                B.arrow(cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2), B.arrow(cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2)), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s3", B.nat()), ("neg2", B.bool_t()), ("lo", B.nat()), ("hi_g", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
            lambda n1, s3, neg2, lo, hi_g, rw_w, rn: B.lam(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.lam(
                    "hh", and_f(pr.nat_le(hi_g, B.succ(s3)), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n1, hi_g)))),
                    lambda hh: B.lam(
                        "hlh", pr.nat_lt(lo, hi_g),
                        lambda hlh: B.lam(
                            "hd_lo", H.deg_c(B.app(B.fst(C2), lo)),
                            lambda hd_lo: B.lam(
                                "hkeq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(hi_g), pr.add(B.nat_lit(2), pr.add(n1, hi_g))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, hi_g), rw_w, rn))),
                                lambda hkeq: B.lam(
                                    "hb2", cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2),
                                    lambda hb2: B.lam(
                                        "hc2", cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2)),
                                        lambda hc2: (
                                            lambda t_hh, t_hlh, t_hd, t_hk, t_hb, t_hc: B.app(
                                                B.const(d_u2_del2_ordered_db),
                                                pair_f(B.prod(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.nat())), B.prod(B.nat(), B.prod(B.bool_t(), B.bool_t())), pair_f(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.nat()), pair_f(B.nat(), B.nat(), n1, s3), pair_f(B.nat(), B.nat(), lo, hi_g)), pair_f(B.nat(), B.prod(B.bool_t(), B.bool_t()), rw_w, pair_f(B.bool_t(), B.bool_t(), neg2, rn))),
                                                C2,
                                                pair_f(
                                                    and_f(t_hh, and_f(t_hlh, t_hd)),
                                                    and_f(t_hk, and_f(t_hb, t_hc)),
                                                    pair_f(t_hh, and_f(t_hlh, t_hd), hh, pair_f(t_hlh, t_hd, hlh, hd_lo)),
                                                    pair_f(t_hk, and_f(t_hb, t_hc), hkeq, pair_f(t_hb, t_hc, hb2, hc2)),
                                                ),
                                                B.app(B.const(d_mk_del_basic_ex), n1, B.succ(s3), hi_g, rw_w, rn, C2, hh),
                                            )
                                        )(
                                            and_f(pr.nat_le(hi_g, B.succ(s3)), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n1, hi_g)))),
                                            pr.nat_lt(lo, hi_g),
                                            H.deg_c(B.app(B.fst(C2), lo)),
                                            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(hi_g), pr.add(B.nat_lit(2), pr.add(n1, hi_g))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, hi_g), rw_w, rn))),
                                            cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2),
                                            cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2)),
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

    d_u2_del2_ordered = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s3", B.nat()), ("neg2", B.bool_t()), ("lo", B.nat()), ("hi_g", B.nat())],
            lambda n1, s3, neg2, lo, hi_g: B.pi(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.arrow(
                    pr.nat_lt(lo, hi_g),
                    B.arrow(
                        pr.nat_le(hi_g, B.succ(s3)),
                        B.arrow(
                            H.deg_c(B.app(B.fst(C2), lo)),
                            B.arrow(
                                H.deg_c(B.app(B.fst(C2), hi_g)),
                                B.arrow(cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2), B.arrow(cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2)), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s3", B.nat()), ("neg2", B.bool_t()), ("lo", B.nat()), ("hi_g", B.nat())],
            lambda n1, s3, neg2, lo, hi_g: B.lam(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.lam(
                    "hlh", pr.nat_lt(lo, hi_g),
                    lambda hlh: B.lam(
                        "hhi", pr.nat_le(hi_g, B.succ(s3)),
                        lambda hhi: B.lam(
                            "hd_lo", H.deg_c(B.app(B.fst(C2), lo)),
                            lambda hd_lo: B.lam(
                                "hd_hi", H.deg_c(B.app(B.fst(C2), hi_g)),
                                lambda hd_hi: B.lam(
                                    "hb2", cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2),
                                    lambda hb2: B.lam(
                                        "hc2", cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2)),
                                        lambda hc2: (
                                            lambda g_hi, tw_hi, dp, h_hi_lt: B.app(
                                                B.const(d_u2_del2_ordered_hh), n1, s3, neg2, lo, hi_g, B.fst(dp), B.snd(dp), C2,
                                                pair_f(pr.nat_le(hi_g, B.succ(s3)), pr.nat_lt(B.fst(dp), tw_hi), hhi, B.app(B.const(gt.d_deg_pair_lt), g_hi, tw_hi, pair_f(pr.nat_le(B.nat_lit(2), tw_hi), and_f(pr.nat_lt(B.fst(B.snd(g_hi)), tw_hi), pr.nat_lt(B.snd(B.snd(g_hi)), tw_hi)), B.pair(pr.nat_le(B.nat_lit(2), tw_hi), pr.add(n1, hi_g), B.refl_f(B.nat(), tw_hi)), B.app(B.fst(B.snd(B.snd(C2))), hi_g, h_hi_lt)))),
                                                hlh, hd_lo,
                                                B.lam("x", cc.assign_ty, lambda x: (lambda tbl: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(hi_g), tw_hi), B.app(B.const(cc.eval_b2), B.fst(g_hi), B.app(tbl, B.fst(B.snd(g_hi))), B.app(tbl, B.snd(B.snd(g_hi)))), B.app(B.const(rw.d_eval_wn), tbl, B.fst(dp), B.snd(dp)), B.app(B.const(rw.d_eval_table_at_g), n1, B.fst(C2), x, hi_g), B.app(B.const(gt.d_deg_gate_simp), tbl, g_hi, pair_f(and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), H.deg_c(g_hi), pair_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T), B.app(B.const(rw.d_eval_table_c0), n1, B.fst(C2), x, hi_g), B.app(B.const(rw.d_eval_table_c1), n1, B.fst(C2), x, hi_g)), hd_hi))))(B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, hi_g))),
                                                hb2, hc2,
                                            )
                                        )(B.app(B.fst(C2), hi_g), pr.add(B.nat_lit(2), pr.add(n1, hi_g)), B.app(B.const(gt.d_deg_pair), B.app(B.fst(C2), hi_g)), B.pair(pr.nat_lt(hi_g, B.succ(B.succ(s3))), B.fst(hhi), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(hi_g, B.fst(hhi)), B.succ(s3), B.snd(hhi)))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Order `c0 != k0` and invoke `d_u2_del2_ordered`!
    d_lt_of_le_ne = sb.add_import_def(
        B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(pr.nat_le(a, b), B.arrow(not_f(B.idf(B.nat(), a, b)), pr.nat_lt(a, b)))),
        B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.lam(
                "hle", pr.nat_le(a, b),
                lambda hle: B.lam(
                    "hne", not_f(B.idf(B.nat(), a, b)),
                    lambda hne: B.app(
                        B.nat_rec(
                            B.lam("d", B.nat(), lambda d: B.arrow(B.idf(B.nat(), pr.add(a, d), b), pr.nat_lt(a, b))),
                            B.lam("h0", B.idf(B.nat(), pr.add(a, B.zero()), b), lambda h0: exfalso_f(pr.nat_lt(a, b), B.app(hne, pr.trans(B.nat(), a, pr.add(a, B.zero()), b, pr.sym(B.nat(), pr.add(a, B.zero()), a, B.app(B.const(rw.d_add_zero_r), a)), h0)))),
                            B.lam("d1", B.nat(), lambda d1: lam_const(B.arrow(B.idf(B.nat(), pr.add(a, d1), b), pr.nat_lt(a, b)), B.lam("hs", B.idf(B.nat(), pr.add(a, B.succ(d1)), b), lambda hs: B.pair(pr.nat_lt(a, b), d1, pr.trans(B.nat(), B.succ(pr.add(a, d1)), pr.add(a, B.succ(d1)), b, pr.sym(B.nat(), pr.add(a, B.succ(d1)), B.succ(pr.add(a, d1)), B.app(B.const(rw.d_add_succ_r), a, d1)), hs))))),
                            B.fst(hle),
                        ),
                        B.snd(hle),
                    ),
                ),
            ),
        ),
    )

    d_u2_c2_deg_of_g0 = sb.add_import_def(
        B.pis([("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("c0", B.nat())], lambda n1, s_rem, i, bi, ci, c0: B.pi("C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)), lambda C: B.pi("C2", cc.circuit_ty(n1, s_rem), lambda C2: B.arrow(pr.nat_lt(i, B.succ(n1)), B.arrow(c2_uv_ty(n1, s_rem, i, bi, ci, C, C2), B.arrow(H.reads_w(B.app(B.fst(C), B.succ(c0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), H.deg_c(B.app(B.fst(C2), c0)))))))),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("c0", B.nat())],
            lambda n1, s_rem, i, bi, ci, c0: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C2", cc.circuit_ty(n1, s_rem),
                    lambda C2: B.lam(
                        "hi", pr.nat_lt(i, B.succ(n1)),
                        lambda hi: B.lam(
                            "huv2", c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                            lambda huv2: B.lam(
                                "hrc", H.reads_w(B.app(B.fst(C), B.succ(c0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                lambda hrc: (
                                    lambda g_old, g_new, huv: pr.or_elim(
                                        B.idf(B.nat(), B.fst(B.snd(g_old)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                        B.idf(B.nat(), B.snd(B.snd(g_old)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                        H.deg_c(g_new),
                                        B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g_old)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), lambda hu: inl_f(pr.nat_lt(B.fst(B.snd(g_new)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_new)), B.snd(B.snd(g_new)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), map2_w(n1, i, bi, ci, B.fst(B.snd(g_old))), B.fst(B.snd(g_new)), pr.sym(B.nat(), B.fst(B.snd(g_new)), map2_w(n1, i, bi, ci, B.fst(B.snd(g_old))), B.fst(huv)), B.app(B.const(d_map2_g0), n1, i, bi, ci, B.fst(B.snd(g_old)), hi, hu)))),
                                        B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g_old)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), lambda hv: inr_f(pr.nat_lt(B.fst(B.snd(g_new)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_new)), B.snd(B.snd(g_new)))), inl_f(pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_new)), B.snd(B.snd(g_new))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), map2_w(n1, i, bi, ci, B.snd(B.snd(g_old))), B.snd(B.snd(g_new)), pr.sym(B.nat(), B.snd(B.snd(g_new)), map2_w(n1, i, bi, ci, B.snd(B.snd(g_old))), B.snd(huv)), B.app(B.const(d_map2_g0), n1, i, bi, ci, B.snd(B.snd(g_old)), hi, hv))))),
                                        hrc,
                                    )
                                )(B.app(B.fst(C), B.succ(c0)), B.app(B.fst(C2), c0), B.app(huv2, c0)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_u2_c2_deg_of_xi = sb.add_import_def(
        B.pis([("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())], lambda n1, s_rem, i, bi, ci, k0: B.pi("C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)), lambda C: B.pi("C2", cc.circuit_ty(n1, s_rem), lambda C2: B.arrow(c2_uv_ty(n1, s_rem, i, bi, ci, C, C2), B.arrow(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)), H.deg_c(B.app(B.fst(C2), k0))))))),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n1, s_rem, i, bi, ci, k0: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C2", cc.circuit_ty(n1, s_rem),
                    lambda C2: B.lam(
                        "huv2", c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                        lambda huv2: B.lam(
                            "hrk", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                            lambda hrk: (
                                lambda g_old, g_new, huv: pr.or_elim(
                                    B.idf(B.nat(), B.fst(B.snd(g_old)), pr.add(B.nat_lit(2), i)),
                                    B.idf(B.nat(), B.snd(B.snd(g_old)), pr.add(B.nat_lit(2), i)),
                                    H.deg_c(g_new),
                                    B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g_old)), pr.add(B.nat_lit(2), i)), lambda hu: inl_f(pr.nat_lt(B.fst(B.snd(g_new)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_new)), B.snd(B.snd(g_new)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), map2_w(n1, i, bi, ci, B.fst(B.snd(g_old))), B.fst(B.snd(g_new)), pr.sym(B.nat(), B.fst(B.snd(g_new)), map2_w(n1, i, bi, ci, B.fst(B.snd(g_old))), B.fst(huv)), B.app(B.const(d_map2_xi), n1, i, bi, ci, B.fst(B.snd(g_old)), hu)))),
                                    B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g_old)), pr.add(B.nat_lit(2), i)), lambda hv: inr_f(pr.nat_lt(B.fst(B.snd(g_new)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_new)), B.snd(B.snd(g_new)))), inl_f(pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_new)), B.snd(B.snd(g_new))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), map2_w(n1, i, bi, ci, B.snd(B.snd(g_old))), B.snd(B.snd(g_new)), pr.sym(B.nat(), B.snd(B.snd(g_new)), map2_w(n1, i, bi, ci, B.snd(B.snd(g_old))), B.snd(huv)), B.app(B.const(d_map2_xi), n1, i, bi, ci, B.snd(B.snd(g_old)), hv))))),
                                    hrk,
                                )
                            )(B.app(B.fst(C), B.succ(k0)), B.app(B.fst(C2), k0), B.app(huv2, k0)),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Full Subcase 3a (`c0 != k0` inside `s = succ (succ s2)` -> must have `s2 = succ s3`!)
    d_eq_zero_of_le_zero = sb.add_import_def(
        B.pi("a", B.nat(), lambda a: B.arrow(pr.nat_le(a, B.zero()), B.idf(B.nat(), a, B.zero()))),
        B.lam("a", B.nat(), lambda a: B.nat_rec(B.lam("av", B.nat(), lambda av: B.arrow(pr.nat_le(av, B.zero()), B.idf(B.nat(), av, B.zero()))), lam_const(pr.nat_le(B.zero(), B.zero()), B.refl_f(B.nat(), B.zero())), B.lam("k", B.nat(), lambda k: lam_const(B.arrow(pr.nat_le(k, B.zero()), B.idf(B.nat(), k, B.zero())), B.lam("h", pr.nat_le(B.succ(k), B.zero()), lambda h: exfalso_f(B.idf(B.nat(), B.succ(k), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), k, h))))), a)),
    )
    d_u2_branch_ne_res = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s3", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("c0", B.nat()), ("k0", B.nat())],
            lambda n1, s3, neg, i, bi, ci, c0, k0: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                lambda C: B.arrow(
                    pr.nat_lt(i, B.succ(n1)),
                    B.arrow(
                        pr.nat_le(c0, B.succ(s3)),
                        B.arrow(
                            pr.nat_le(k0, B.succ(s3)),
                            B.arrow(
                                not_f(B.idf(B.nat(), c0, k0)),
                                B.arrow(
                                    H.reads_w(B.app(B.fst(C), B.succ(c0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                    B.arrow(
                                        H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                        B.arrow(
                                            cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C),
                                            B.arrow(c2_res_ty(n1, B.succ(B.succ(s3)), neg, i, bi, ci, C), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3))))),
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
            [("n1", B.nat()), ("s3", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("c0", B.nat()), ("k0", B.nat())],
            lambda n1, s3, neg, i, bi, ci, c0, k0: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.lam(
                        "hc0", pr.nat_le(c0, B.succ(s3)),
                        lambda hc0: B.lam(
                            "hk0", pr.nat_le(k0, B.succ(s3)),
                            lambda hk0: B.lam(
                                "hne", not_f(B.idf(B.nat(), c0, k0)),
                                lambda hne: B.lam(
                                    "hrc", H.reads_w(B.app(B.fst(C), B.succ(c0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                    lambda hrc: B.lam(
                                        "hrk", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                        lambda hrk: B.lam(
                                            "hb", cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C),
                                            lambda hb: B.lam(
                                                "res2", c2_res_ty(n1, B.succ(B.succ(s3)), neg, i, bi, ci, C),
                                                lambda res2: (
                                                    lambda C2, hg2, hu2_2, hc2: (
                                                        lambda hd_c, hd_k, hb2: pr.or_elim(
                                                            pr.nat_lt(c0, k0), pr.nat_le(k0, c0), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                                                            B.lam("hlt", pr.nat_lt(c0, k0), lambda hlt: B.app(B.const(d_u2_del2_ordered), n1, s3, bool_xor(neg, bi), c0, k0, C2, hlt, hk0, hd_c, hd_k, hb2, hc2)),
                                                            B.lam("hge", pr.nat_le(k0, c0), lambda hge: B.app(B.const(d_u2_del2_ordered), n1, s3, bool_xor(neg, bi), k0, c0, C2, B.app(B.const(d_lt_of_le_ne), k0, c0, hge, H.flip_ne(c0, k0, hne)), hc0, hd_k, hd_c, hb2, hc2)),
                                                            B.app(B.const(ge.d_lt_or_ge), c0, k0),
                                                        )
                                                    )(
                                                        B.app(B.const(d_u2_c2_deg_of_g0), n1, B.succ(B.succ(s3)), i, bi, ci, c0, C, C2, hi, hg2, hrc),
                                                        B.app(B.const(d_u2_c2_deg_of_xi), n1, B.succ(B.succ(s3)), i, bi, ci, k0, C, C2, hg2, hrk),
                                                        B.app(hu2_2, hb),
                                                    )
                                                )(B.fst(res2), B.fst(B.snd(res2)), B.fst(B.snd(B.snd(B.snd(res2)))), B.snd(B.snd(B.snd(B.snd(res2))))),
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

    d_u2_branch_ne = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("c0", B.nat()), ("k0", B.nat())],
            lambda n1, s2, neg, i, bi, ci, c0, k0: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                lambda C: B.arrow(
                    pr.nat_lt(i, B.succ(n1)),
                    B.arrow(
                        B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                        B.arrow(
                            B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                            B.arrow(
                                pr.nat_le(c0, s2),
                                B.arrow(
                                    pr.nat_le(k0, s2),
                                    B.arrow(
                                        not_f(B.idf(B.nat(), c0, k0)),
                                        B.arrow(
                                            H.reads_w(B.app(B.fst(C), B.succ(c0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                            B.arrow(
                                                H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                                B.arrow(cc.in_basis(B.succ(n1), B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, fn_par(B.succ(n1), neg)), step_ty(B.succ(n1), B.succ(B.succ(s2))))),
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
            [("n1", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("c0", B.nat()), ("k0", B.nat())],
            lambda n1, s2, neg, i, bi, ci, c0, k0: B.nat_rec(
                B.lam("sv", B.nat(), lambda sv: B.pi("C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(sv))), lambda C: B.arrow(pr.nat_lt(i, B.succ(n1)), B.arrow(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), B.arrow(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)), B.arrow(pr.nat_le(c0, sv), B.arrow(pr.nat_le(k0, sv), B.arrow(not_f(B.idf(B.nat(), c0, k0)), B.arrow(H.reads_w(B.app(B.fst(C), B.succ(c0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.arrow(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)), B.arrow(cc.in_basis(B.succ(n1), B.succ(B.succ(sv)), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.succ(n1), B.succ(B.succ(sv)), C, fn_par(B.succ(n1), neg)), step_ty(B.succ(n1), B.succ(B.succ(sv))))))))))))))),
                # sv = 0: c0 <= 0 and k0 <= 0 -> c0 = 0 = k0, contradicting c0 != k0!
                B.lam("C", cc.circuit_ty(B.succ(n1), B.nat_lit(2)), lambda C: lam_const(pr.nat_lt(i, B.succ(n1)), lam_const(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), lam_const(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)), B.lam("hc0", pr.nat_le(c0, B.zero()), lambda hc0: B.lam("hk0", pr.nat_le(k0, B.zero()), lambda hk0: B.lam("hne", not_f(B.idf(B.nat(), c0, k0)), lambda hne: lam_const(H.reads_w(B.app(B.fst(C), B.succ(c0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), lam_const(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)), lam_const(cc.in_basis(B.succ(n1), B.nat_lit(2), B.const(cc.basis_u2_d), C), lam_const(cc.computes(B.succ(n1), B.nat_lit(2), C, fn_par(B.succ(n1), neg)), exfalso_f(step_ty(B.succ(n1), B.nat_lit(2)), B.app(hne, pr.trans(B.nat(), c0, B.zero(), k0, B.app(B.const(d_eq_zero_of_le_zero), c0, hc0), pr.sym(B.nat(), k0, B.zero(), B.app(B.const(d_eq_zero_of_le_zero), k0, hk0)))))))))))))))),
                # sv = succ s3
                B.lam(
                    "s3", B.nat(),
                    lambda s3: lam_const(
                        B.pi("C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s3))), lambda C: B.arrow(pr.nat_lt(i, B.succ(n1)), B.arrow(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), B.arrow(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)), B.arrow(pr.nat_le(c0, s3), B.arrow(pr.nat_le(k0, s3), B.arrow(not_f(B.idf(B.nat(), c0, k0)), B.arrow(H.reads_w(B.app(B.fst(C), B.succ(c0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.arrow(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)), B.arrow(cc.in_basis(B.succ(n1), B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.succ(n1), B.succ(B.succ(s3)), C, fn_par(B.succ(n1), neg)), step_ty(B.succ(n1), B.succ(B.succ(s3)))))))))))))),
                        B.lam(
                            "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                            lambda C: B.lam(
                                "hi", pr.nat_lt(i, B.succ(n1)),
                                lambda hi: B.lam(
                                    "hu0", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                                    lambda hu0: B.lam(
                                        "hrow", B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                        lambda hrow: B.lam(
                                            "hc0", pr.nat_le(c0, B.succ(s3)),
                                            lambda hc0: B.lam(
                                                "hk0", pr.nat_le(k0, B.succ(s3)),
                                                lambda hk0: B.lam(
                                                    "hne", not_f(B.idf(B.nat(), c0, k0)),
                                                    lambda hne: B.lam(
                                                        "hrc", H.reads_w(B.app(B.fst(C), B.succ(c0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                                        lambda hrc: B.lam(
                                                            "hrk", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                                            lambda hrk: B.lam(
                                                                "hb", cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C),
                                                                lambda hb: B.lam(
                                                                    "hc", cc.computes(B.succ(n1), B.succ(B.succ(B.succ(s3))), C, fn_par(B.succ(n1), neg)),
                                                                    lambda hc: B.app(
                                                                        B.const(d_u2_branch_ne_res), n1, s3, neg, i, bi, ci, c0, k0, C, hi, hc0, hk0, hne, hrc, hrk, hb,
                                                                        B.app(B.const(d_mk_c2_ex), n1, B.succ(B.succ(s3)), neg, i, bi, ci, C, hi, hu0, hrow, hc),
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
                    ),
                ),
                s2,
            ),
        ),
    )

    # 8. Subcase 3b (`c0 == k0`, gate `succ k0` reads BOTH `2 + n` and `2 + i`!):
    # 8a. Gate `k0` in `C2` has BOTH inputs `< 2`, hence evaluates to constant `ck`!
    d_both_lt2_eval = sb.add_import_def(
        B.pis(
            [("tbl", rw.tbl_ty), ("gt", cc.gate_ty)],
            lambda tbl, gt_e: B.arrow(
                and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)),
                B.arrow(
                    and_f(pr.nat_lt(B.fst(B.snd(gt_e)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(gt_e)), B.nat_lit(2))),
                    B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(tbl, B.fst(B.snd(gt_e))), B.app(tbl, B.snd(B.snd(gt_e)))), B.app(B.const(cc.eval_b2), B.fst(gt_e), pr.eq_b(B.fst(B.snd(gt_e)), B.nat_lit(1)), pr.eq_b(B.snd(B.snd(gt_e)), B.nat_lit(1)))),
                ),
            ),
        ),
        B.lams(
            [("tbl", rw.tbl_ty), ("gt", cc.gate_ty)],
            lambda tbl, gt_e: B.lam(
                "ht", and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)),
                lambda ht: B.lam(
                    "hb", and_f(pr.nat_lt(B.fst(B.snd(gt_e)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(gt_e)), B.nat_lit(2))),
                    lambda hb: (
                        lambda op, u, v, lt2_eq: pr.trans(
                            B.bool_t(),
                            B.app(B.const(cc.eval_b2), op, B.app(tbl, u), B.app(tbl, v)),
                            B.app(B.const(cc.eval_b2), op, pr.eq_b(u, B.nat_lit(1)), B.app(tbl, v)),
                            B.app(B.const(cc.eval_b2), op, pr.eq_b(u, B.nat_lit(1)), pr.eq_b(v, B.nat_lit(1))),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), op, a, B.app(tbl, v))), B.app(tbl, u), pr.eq_b(u, B.nat_lit(1)), lt2_eq(u, B.fst(hb))),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), op, pr.eq_b(u, B.nat_lit(1)), b)), B.app(tbl, v), pr.eq_b(v, B.nat_lit(1)), lt2_eq(v, B.snd(hb))),
                        )
                    )(
                        B.fst(gt_e), B.fst(B.snd(gt_e)), B.snd(B.snd(gt_e)),
                        lambda w, hlt: B.app(
                            B.nat_rec(
                                B.lam("wv", B.nat(), lambda wv: B.arrow(pr.nat_lt(wv, B.nat_lit(2)), B.idf(B.bool_t(), B.app(tbl, wv), pr.eq_b(wv, B.nat_lit(1))))),
                                lam_const(pr.nat_lt(B.zero(), B.nat_lit(2)), B.fst(ht)),
                                B.lam("w1", B.nat(), lambda w1: lam_const(B.arrow(pr.nat_lt(w1, B.nat_lit(2)), B.idf(B.bool_t(), B.app(tbl, w1), pr.eq_b(w1, B.nat_lit(1)))), B.nat_rec(B.lam("u1", B.nat(), lambda u1: B.arrow(pr.nat_lt(B.succ(u1), B.nat_lit(2)), B.idf(B.bool_t(), B.app(tbl, B.succ(u1)), pr.eq_b(B.succ(u1), B.nat_lit(1))))), lam_const(pr.nat_lt(B.nat_lit(1), B.nat_lit(2)), B.snd(ht)), B.lam("w2", B.nat(), lambda w2: lam_const(B.arrow(pr.nat_lt(B.succ(w2), B.nat_lit(2)), B.idf(B.bool_t(), B.app(tbl, B.succ(w2)), pr.eq_b(B.succ(w2), B.nat_lit(1)))), B.lam("hbad", pr.nat_lt(B.succ(B.succ(w2)), B.nat_lit(2)), lambda hbad: exfalso_f(B.idf(B.bool_t(), B.app(tbl, B.succ(B.succ(w2))), F), B.app(B.const(pr.nat_not_succ_le_zero_d), w2, B.app(B.const(pr.nat_le_pred_both_d), B.succ(w2), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(w2)), B.nat_lit(1), hbad))))))), w1))),
                                w,
                            ),
                            hlt,
                        ),
                    ),
                ),
            ),
        ),
    )

    d_c2_both_lt2 = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n1, s_rem, i, bi, ci, k0: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.pi(
                    "C2", cc.circuit_ty(n1, s_rem),
                    lambda C2: B.arrow(
                        pr.nat_lt(i, B.succ(n1)),
                        B.arrow(
                            c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                            B.arrow(
                                H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                B.arrow(
                                    H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                    and_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(2))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n1, s_rem, i, bi, ci, k0: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C2", cc.circuit_ty(n1, s_rem),
                    lambda C2: B.lam(
                        "hi", pr.nat_lt(i, B.succ(n1)),
                        lambda hi: B.lam(
                            "huv2", c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                            lambda huv2: B.lam(
                                "hrg", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                lambda hrg: B.lam(
                                    "hri", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                    lambda hri: (
                                        lambda g_old, g_new, huv, w_g0, w_xi: (
                                            lambda hne_ig, goal_p: pr.or_elim(
                                                B.idf(B.nat(), B.fst(B.snd(g_old)), w_g0), B.idf(B.nat(), B.snd(B.snd(g_old)), w_g0), goal_p,
                                                B.lam(
                                                    "hug", B.idf(B.nat(), B.fst(B.snd(g_old)), w_g0),
                                                    lambda hug: pr.or_elim(
                                                        B.idf(B.nat(), B.fst(B.snd(g_old)), w_xi), B.idf(B.nat(), B.snd(B.snd(g_old)), w_xi), goal_p,
                                                        B.lam("hui", B.idf(B.nat(), B.fst(B.snd(g_old)), w_xi), lambda hui: exfalso_f(goal_p, B.app(hne_ig, pr.trans(B.nat(), w_xi, B.fst(B.snd(g_old)), w_g0, pr.sym(B.nat(), B.fst(B.snd(g_old)), w_xi, hui), hug)))),
                                                        B.lam("hvi", B.idf(B.nat(), B.snd(B.snd(g_old)), w_xi), lambda hvi: pair_f(pr.nat_lt(B.fst(B.snd(g_new)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), map2_w(n1, i, bi, ci, B.fst(B.snd(g_old))), B.fst(B.snd(g_new)), pr.sym(B.nat(), B.fst(B.snd(g_new)), map2_w(n1, i, bi, ci, B.fst(B.snd(g_old))), B.fst(huv)), B.app(B.const(d_map2_g0), n1, i, bi, ci, B.fst(B.snd(g_old)), hi, hug)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), map2_w(n1, i, bi, ci, B.snd(B.snd(g_old))), B.snd(B.snd(g_new)), pr.sym(B.nat(), B.snd(B.snd(g_new)), map2_w(n1, i, bi, ci, B.snd(B.snd(g_old))), B.snd(huv)), B.app(B.const(d_map2_xi), n1, i, bi, ci, B.snd(B.snd(g_old)), hvi)))),
                                                        hri,
                                                    ),
                                                ),
                                                B.lam(
                                                    "hvg", B.idf(B.nat(), B.snd(B.snd(g_old)), w_g0),
                                                    lambda hvg: pr.or_elim(
                                                        B.idf(B.nat(), B.fst(B.snd(g_old)), w_xi), B.idf(B.nat(), B.snd(B.snd(g_old)), w_xi), goal_p,
                                                        B.lam("hui", B.idf(B.nat(), B.fst(B.snd(g_old)), w_xi), lambda hui: pair_f(pr.nat_lt(B.fst(B.snd(g_new)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), map2_w(n1, i, bi, ci, B.fst(B.snd(g_old))), B.fst(B.snd(g_new)), pr.sym(B.nat(), B.fst(B.snd(g_new)), map2_w(n1, i, bi, ci, B.fst(B.snd(g_old))), B.fst(huv)), B.app(B.const(d_map2_xi), n1, i, bi, ci, B.fst(B.snd(g_old)), hui)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), map2_w(n1, i, bi, ci, B.snd(B.snd(g_old))), B.snd(B.snd(g_new)), pr.sym(B.nat(), B.snd(B.snd(g_new)), map2_w(n1, i, bi, ci, B.snd(B.snd(g_old))), B.snd(huv)), B.app(B.const(d_map2_g0), n1, i, bi, ci, B.snd(B.snd(g_old)), hi, hvg)))),
                                                        B.lam("hvi", B.idf(B.nat(), B.snd(B.snd(g_old)), w_xi), lambda hvi: exfalso_f(goal_p, B.app(hne_ig, pr.trans(B.nat(), w_xi, B.snd(B.snd(g_old)), w_g0, pr.sym(B.nat(), B.snd(B.snd(g_old)), w_xi, hvi), hvg)))),
                                                        hri,
                                                    ),
                                                ),
                                                hrg,
                                            )
                                        )(
                                            B.app(B.const(ge.d_lt_ne), w_xi, w_g0, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(i), pr.add(B.succ(n1), B.zero()), B.app(B.const(pr.nat_le_refl_d), B.nat_lit(2)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(i, u)), B.succ(n1), pr.add(B.succ(n1), B.zero()), pr.sym(B.nat(), pr.add(B.succ(n1), B.zero()), B.succ(n1), B.app(B.const(rw.d_add_zero_r), B.succ(n1))), hi))),
                                            and_f(pr.nat_lt(B.fst(B.snd(g_new)), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2))),
                                        )
                                    )(B.app(B.fst(C), B.succ(k0)), B.app(B.fst(C2), k0), B.app(huv2, k0), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), i)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # 8b. Subcase 3b-out (`C.out_w = 2 + succ n1 + succ k0` -> `C2` is CONSTANT -> contradicts `d_par_refute_const`!)
    # Helper extracting the pointwise evaluation of `C2` at wire `2 + nn + k0` (8 binders instead of 15!)
    d_c2_const_out_eval = sb.add_import_def(
        B.pis(
            [("nn", B.nat()), ("s2", B.nat()), ("k0", B.nat())],
            lambda nn, s2, k0: B.pi(
                "C2", cc.circuit_ty(nn, B.succ(s2)),
                lambda C2: B.arrow(
                    pr.nat_le(k0, s2),
                    B.arrow(
                        and_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(2))),
                        B.arrow(
                            B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), pr.add(nn, k0))),
                            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(nn, B.succ(s2), C2, x), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C2), k0)), pr.eq_b(B.fst(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(1)), pr.eq_b(B.snd(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(1))))),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("nn", B.nat()), ("s2", B.nat()), ("k0", B.nat())],
            lambda nn, s2, k0: B.lam(
                "C2", cc.circuit_ty(nn, B.succ(s2)),
                lambda C2: B.lam(
                    "hk0", pr.nat_le(k0, s2),
                    lambda hk0: B.lam(
                        "hboth", and_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(2))),
                        lambda hboth: B.lam(
                            "how2", B.idf(B.nat(), B.fst(B.snd(C2)), pr.add(B.nat_lit(2), pr.add(nn, k0))),
                            lambda how2: (
                                lambda gk2, twk: (
                                    lambda ck: B.lam(
                                        "x", cc.assign_ty,
                                        lambda x: pr.trans(
                                            B.bool_t(),
                                            cc.eval_circuit(nn, B.succ(s2), C2, x),
                                            B.app(B.const(cc.eval_table_d), nn, B.fst(C2), x, B.succ(k0), twk),
                                            ck,
                                            pr.trans(
                                                B.bool_t(),
                                                cc.eval_circuit(nn, B.succ(s2), C2, x),
                                                B.app(B.const(cc.eval_table_d), nn, B.fst(C2), x, B.succ(s2), twk),
                                                B.app(B.const(cc.eval_table_d), nn, B.fst(C2), x, B.succ(k0), twk),
                                                pr.cong(B.nat(), B.bool_t(), B.lam("w", B.nat(), lambda w: B.app(B.const(cc.eval_table_d), nn, B.fst(C2), x, B.succ(s2), w)), B.fst(B.snd(C2)), twk, how2),
                                                B.app(
                                                    B.const(rw.d_eval_table_mono),
                                                    pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), nn, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C2), x)),
                                                    B.succ(k0), B.succ(s2), twk,
                                                    B.pair(pr.nat_le(B.succ(k0), B.succ(s2)), B.fst(hk0), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(k0, B.fst(hk0)), s2, B.snd(hk0))),
                                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(twk, pr.add(B.nat_lit(2), u))), B.succ(pr.add(nn, k0)), pr.add(nn, B.succ(k0)), pr.sym(B.nat(), pr.add(nn, B.succ(k0)), B.succ(pr.add(nn, k0)), B.app(B.const(rw.d_add_succ_r), nn, k0)), B.pair(pr.nat_lt(twk, pr.add(B.nat_lit(2), B.succ(pr.add(nn, k0)))), B.zero(), B.app(B.const(rw.d_add_zero_r), B.succ(twk)))),
                                                ),
                                            ),
                                            pr.trans(
                                                B.bool_t(),
                                                B.app(B.const(cc.eval_table_d), nn, B.fst(C2), x, B.succ(k0), twk),
                                                B.app(B.const(cc.eval_b2), B.fst(gk2), B.app(B.const(cc.eval_table_d), nn, B.fst(C2), x, k0, B.fst(B.snd(gk2))), B.app(B.const(cc.eval_table_d), nn, B.fst(C2), x, k0, B.snd(B.snd(gk2)))),
                                                ck,
                                                B.app(B.const(rw.d_eval_table_at_g), nn, B.fst(C2), x, k0),
                                                B.app(B.const(d_both_lt2_eval), B.app(B.const(cc.eval_table_d), nn, B.fst(C2), x, k0), gk2, pair_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), nn, B.fst(C2), x, k0, B.zero()), F), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), nn, B.fst(C2), x, k0, B.nat_lit(1)), T), B.app(B.const(rw.d_eval_table_c0), nn, B.fst(C2), x, k0), B.app(B.const(rw.d_eval_table_c1), nn, B.fst(C2), x, k0)), hboth),
                                            ),
                                        ),
                                    )
                                )(B.app(B.const(cc.eval_b2), B.fst(gk2), pr.eq_b(B.fst(B.snd(gk2)), B.nat_lit(1)), pr.eq_b(B.snd(B.snd(gk2)), B.nat_lit(1))))
                            )(B.app(B.fst(C2), k0), pr.add(B.nat_lit(2), pr.add(nn, k0))),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_u2_eq_out_res = sb.add_import_def(
        B.pis(
            [("n2", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n2, s2, neg, i, bi, ci, k0: B.pi(
                "C", cc.circuit_ty(B.succ(B.succ(n2)), B.succ(B.succ(s2))),
                lambda C: B.arrow(
                    pr.nat_lt(i, B.succ(B.succ(n2))),
                    B.arrow(
                        pr.nat_le(k0, s2),
                        B.arrow(
                            H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(B.succ(n2)), B.zero()))),
                            B.arrow(
                                H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                B.arrow(
                                    B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(B.succ(n2)), B.succ(k0)))),
                                    B.arrow(c2_res_ty(B.succ(n2), B.succ(s2), neg, i, bi, ci, C), B.empty()),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n2", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n2, s2, neg, i, bi, ci, k0: B.lam(
                "C", cc.circuit_ty(B.succ(B.succ(n2)), B.succ(B.succ(s2))),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, B.succ(B.succ(n2))),
                    lambda hi: B.lam(
                        "hk0", pr.nat_le(k0, s2),
                        lambda hk0: B.lam(
                            "hrg", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(B.succ(n2)), B.zero()))),
                            lambda hrg: B.lam(
                                "hri", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                lambda hri: B.lam(
                                    "how", B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(B.succ(n2)), B.succ(k0)))),
                                    lambda how: B.lam(
                                        "res2", c2_res_ty(B.succ(n2), B.succ(s2), neg, i, bi, ci, C),
                                        lambda res2: (
                                            lambda nn, C2, huv2, how2_raw, hc2: (
                                                lambda gk2, hboth, how2: (
                                                    lambda ck, hev_c2: B.app(
                                                        B.const(d_par_refute_const), n2, bool_xor(neg, bi), ck,
                                                        B.lam(
                                                            "x", cc.assign_ty,
                                                            lambda x: pr.trans(
                                                                B.bool_t(),
                                                                bool_xor(bool_xor(neg, bi), B.app(B.const(cc.parity_fn_d), nn, x)),
                                                                cc.eval_circuit(nn, B.succ(s2), C2, x),
                                                                ck,
                                                                pr.sym(B.bool_t(), cc.eval_circuit(nn, B.succ(s2), C2, x), bool_xor(bool_xor(neg, bi), B.app(B.const(cc.parity_fn_d), nn, x)), B.app(hc2, x)),
                                                                B.app(hev_c2, x),
                                                            ),
                                                        ),
                                                    )
                                                )(
                                                    B.app(B.const(cc.eval_b2), B.fst(gk2), pr.eq_b(B.fst(B.snd(gk2)), B.nat_lit(1)), pr.eq_b(B.snd(B.snd(gk2)), B.nat_lit(1))),
                                                    B.app(B.const(d_c2_const_out_eval), nn, s2, k0, C2, hk0, hboth, how2),
                                                )
                                            )(
                                                B.app(B.fst(C2), k0),
                                                B.app(B.const(d_c2_both_lt2), nn, B.succ(s2), i, bi, ci, k0, C, C2, hi, huv2, hrg, hri),
                                                pr.trans(B.nat(), B.fst(B.snd(C2)), map2_w(nn, i, bi, ci, B.fst(B.snd(C))), pr.add(B.nat_lit(2), pr.add(nn, k0)), how2_raw, B.app(B.const(d_map2_gk), nn, i, bi, ci, k0, B.fst(B.snd(C)), hi, how)),
                                            )
                                        )(B.succ(n2), B.fst(res2), B.fst(B.snd(res2)), B.fst(B.snd(B.snd(res2))), B.snd(B.snd(B.snd(B.snd(res2))))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_u2_eq_out_contra = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n1, s2, neg, i, bi, ci, k0: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                lambda C: B.arrow(
                    pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    B.arrow(
                        pr.nat_lt(i, B.succ(n1)),
                        B.arrow(
                            B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                            B.arrow(
                                B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                B.arrow(
                                    pr.nat_le(k0, s2),
                                    B.arrow(
                                        H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                        B.arrow(
                                            H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                            B.arrow(
                                                B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))),
                                                B.arrow(cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, fn_par(B.succ(n1), neg)), B.empty()),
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
            [("n1", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n1, s2, neg, i, bi, ci, k0: B.nat_rec(
                B.lam("nv", B.nat(), lambda nv: B.pi("C", cc.circuit_ty(B.succ(nv), B.succ(B.succ(s2))), lambda C: B.arrow(pr.nat_le(B.nat_lit(3), B.succ(nv)), B.arrow(pr.nat_lt(i, B.succ(nv)), B.arrow(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), B.arrow(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)), B.arrow(pr.nat_le(k0, s2), B.arrow(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(nv), B.zero()))), B.arrow(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)), B.arrow(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(nv), B.succ(k0)))), B.arrow(cc.computes(B.succ(nv), B.succ(B.succ(s2)), C, fn_par(B.succ(nv), neg)), B.empty()))))))))))),
                B.lam("C", cc.circuit_ty(B.nat_lit(1), B.succ(B.succ(s2))), lambda C: B.lam("h3", pr.nat_le(B.nat_lit(3), B.nat_lit(1)), lambda h3: lam_const(pr.nat_lt(i, B.nat_lit(1)), lam_const(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), lam_const(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)), lam_const(pr.nat_le(k0, s2), lam_const(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.nat_lit(1), B.zero()))), lam_const(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)), lam_const(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.nat_lit(1), B.succ(k0)))), lam_const(cc.computes(B.nat_lit(1), B.succ(B.succ(s2)), C, fn_par(B.nat_lit(1), neg)), B.app(B.const(pr.nat_not_succ_le_zero_d), B.nat_lit(1), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(2), B.zero(), h3)))))))))))),
                B.lam(
                    "n2", B.nat(),
                    lambda n2: lam_const(
                        B.pi("C", cc.circuit_ty(B.succ(n2), B.succ(B.succ(s2))), lambda C: B.arrow(pr.nat_le(B.nat_lit(3), B.succ(n2)), B.arrow(pr.nat_lt(i, B.succ(n2)), B.arrow(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), B.arrow(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)), B.arrow(pr.nat_le(k0, s2), B.arrow(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n2), B.zero()))), B.arrow(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)), B.arrow(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(n2), B.succ(k0)))), B.arrow(cc.computes(B.succ(n2), B.succ(B.succ(s2)), C, fn_par(B.succ(n2), neg)), B.empty())))))))))),
                        B.lam(
                            "C", cc.circuit_ty(B.succ(B.succ(n2)), B.succ(B.succ(s2))),
                            lambda C: lam_const(
                                pr.nat_le(B.nat_lit(3), B.succ(B.succ(n2))),
                                B.lam(
                                    "hi", pr.nat_lt(i, B.succ(B.succ(n2))),
                                    lambda hi: B.lam(
                                        "hu0", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                                        lambda hu0: B.lam(
                                            "hrow", B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                            lambda hrow: B.lam(
                                                "hk0", pr.nat_le(k0, s2),
                                                lambda hk0: B.lam(
                                                    "hrg", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(B.succ(n2)), B.zero()))),
                                                    lambda hrg: B.lam(
                                                        "hri", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                                        lambda hri: B.lam(
                                                            "how", B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(B.succ(n2)), B.succ(k0)))),
                                                            lambda how: B.lam(
                                                                "hc", cc.computes(B.succ(B.succ(n2)), B.succ(B.succ(s2)), C, fn_par(B.succ(B.succ(n2)), neg)),
                                                                lambda hc: B.app(
                                                                    B.const(d_u2_eq_out_res), n2, s2, neg, i, bi, ci, k0, C, hi, hk0, hrg, hri, how,
                                                                    B.app(B.const(d_mk_c2_ex), B.succ(n2), B.succ(s2), neg, i, bi, ci, C, hi, hu0, hrow, hc),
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
                ),
                n1,
            ),
        ),
    )

    # 8c. Subcase 3b-consumer (`Some d`, `succ (succ k0) <= d < succ (succ s2)` -> `s2 = succ s3`, `d = succ (succ d1)` with `k0 <= d1 <= s3`!)
    # Delete constant `k0` (`cw_of ck, F`) from `C2 : Circuit(n1, succ (succ s3))` -> `C3 : Circuit(n1, succ s3)` where `d1` is DEGENERATE -> `d_u2_del2_ordered_step2`!
    d_u2_del_cr_cont = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s3", B.nat()), ("neg2", B.bool_t()), ("k0", B.nat()), ("d1", B.nat()), ("ck", B.bool_t())],
            lambda n1, s3, neg2, k0, d1, ck: B.pi(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.pi(
                    "C3", cc.circuit_ty(n1, B.succ(s3)),
                    lambda C3: B.arrow(
                        pr.nat_le(d1, s3),
                        B.arrow(
                            H.reads_w(B.app(B.fst(C2), B.succ(d1)), pr.add(B.nat_lit(2), pr.add(n1, k0))),
                            B.arrow(
                                and_f(
                                    B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C3), d1))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, k0)), cw_of(ck), F, B.fst(B.snd(B.app(B.fst(C2), B.succ(d1))))))),
                                    B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C3), d1))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, k0)), cw_of(ck), F, B.snd(B.snd(B.app(B.fst(C2), B.succ(d1))))))),
                                ),
                                B.arrow(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.arrow(cc.computes(n1, B.succ(s3), C3, fn_par(n1, neg2)), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s3", B.nat()), ("neg2", B.bool_t()), ("k0", B.nat()), ("d1", B.nat()), ("ck", B.bool_t())],
            lambda n1, s3, neg2, k0, d1, ck: B.lam(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.lam(
                    "C3", cc.circuit_ty(n1, B.succ(s3)),
                    lambda C3: B.lam(
                        "hd1", pr.nat_le(d1, s3),
                        lambda hd1: B.lam(
                            "hrd", H.reads_w(B.app(B.fst(C2), B.succ(d1)), pr.add(B.nat_lit(2), pr.add(n1, k0))),
                            lambda hrd: B.lam(
                                "huv",
                                and_f(
                                    B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C3), d1))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, k0)), cw_of(ck), F, B.fst(B.snd(B.app(B.fst(C2), B.succ(d1))))))),
                                    B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C3), d1))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, k0)), cw_of(ck), F, B.snd(B.snd(B.app(B.fst(C2), B.succ(d1))))))),
                                ),
                                lambda huv: B.lam(
                                    "hb3", cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3),
                                    lambda hb3: B.lam(
                                        "hc3", cc.computes(n1, B.succ(s3), C3, fn_par(n1, neg2)),
                                        lambda hc3: (
                                            lambda twk, rw_w, g_old, g_new: B.app(
                                                B.const(d_u2_del2_ordered_step2), n1, s3, neg2, d1, C3, hd1,
                                                pr.or_elim(
                                                    B.idf(B.nat(), B.fst(B.snd(g_old)), twk), B.idf(B.nat(), B.snd(B.snd(g_old)), twk), H.deg_c(g_new),
                                                    B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g_old)), twk), lambda hu: inl_f(pr.nat_lt(B.fst(B.snd(g_new)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_new)), B.snd(B.snd(g_new)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), rw_w, B.fst(B.snd(g_new)), pr.sym(B.nat(), B.fst(B.snd(g_new)), rw_w, pr.trans(B.nat(), B.fst(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), twk, rw_w, F, B.fst(B.snd(g_old)))), rw_w, B.fst(huv), B.app(B.const(d_remap_fst_eq), twk, rw_w, F, B.fst(B.snd(g_old)), hu))), B.app(B.const(d_cw_lt2), ck)))),
                                                    B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g_old)), twk), lambda hv: inr_f(pr.nat_lt(B.fst(B.snd(g_new)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_new)), B.snd(B.snd(g_new)))), inl_f(pr.nat_lt(B.snd(B.snd(g_new)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g_new)), B.snd(B.snd(g_new))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), rw_w, B.snd(B.snd(g_new)), pr.sym(B.nat(), B.snd(B.snd(g_new)), rw_w, pr.trans(B.nat(), B.snd(B.snd(g_new)), B.fst(B.app(B.const(rw.d_remap_w), twk, rw_w, F, B.snd(B.snd(g_old)))), rw_w, B.snd(huv), B.app(B.const(d_remap_fst_eq), twk, rw_w, F, B.snd(B.snd(g_old)), hv))), B.app(B.const(d_cw_lt2), ck))))),
                                                    hrd,
                                                ),
                                                hb3, hc3,
                                            )
                                        )(pr.add(B.nat_lit(2), pr.add(n1, k0)), cw_of(ck), B.app(B.fst(C2), B.succ(d1)), B.app(B.fst(C3), d1)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    p_cr_ty = B.prod(B.prod(B.nat(), B.nat()), B.prod(B.prod(B.nat(), B.nat()), B.prod(B.bool_t(), B.bool_t())))
    def _cr_hs_ty(n1, s3, neg2, k0, d1, ck, C2):
        return and_f(
            and_f(
                and_f(and_f(pr.nat_le(k0, B.succ(s3)), pr.nat_lt(cw_of(ck), pr.add(B.nat_lit(2), pr.add(n1, k0)))), pr.nat_le(k0, d1)),
                and_f(pr.nat_le(d1, s3), H.reads_w(B.app(B.fst(C2), B.succ(d1)), pr.add(B.nat_lit(2), pr.add(n1, k0)))),
            ),
            and_f(
                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k0), pr.add(B.nat_lit(2), pr.add(n1, k0))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k0), cw_of(ck), F))),
                and_f(cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2), cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2))),
            ),
        )

    d_u2_del_cr_db = sb.add_import_def(
        B.pi(
            "p", p_cr_ty,
            lambda p: (
                lambda n1, s3, k0, d1, neg2, ck: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.arrow(
                        _cr_hs_ty(n1, s3, neg2, k0, d1, ck, C2),
                        B.arrow(del_basic_ty(n1, B.succ(s3), k0, cw_of(ck), F, C2), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3))))),
                    ),
                )
            )(B.fst(B.fst(p)), B.snd(B.fst(p)), B.fst(B.fst(B.snd(p))), B.snd(B.fst(B.snd(p))), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p)))),
        ),
        B.lam(
            "p", p_cr_ty,
            lambda p: (
                lambda n1, s3, k0, d1, neg2, ck: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "hs", _cr_hs_ty(n1, s3, neg2, k0, d1, ck, C2),
                        lambda hs: B.lam(
                            "db", del_basic_ty(n1, B.succ(s3), k0, cw_of(ck), F, C2),
                            lambda db: (
                                lambda hh, hkd, hd1, hrd, hkeq, hb2, hc2, C3, hg_pt, how_del: B.app(
                                    B.const(d_u2_del_cr_cont), n1, s3, neg2, k0, d1, ck, C2, C3,
                                    hd1, hrd,
                                    B.app(B.const(d_del_abs_gate_ge_uv), n1, B.succ(s3), k0, cw_of(ck), F, d1, C2, hkd, C3, hg_pt),
                                    B.app(B.const(d_del_abs_u2), n1, B.succ(s3), k0, cw_of(ck), F, C2, hb2, C3, hg_pt),
                                    B.app(B.const(d_del_abs_eval_par_f), n1, B.succ(s3), k0, cw_of(ck), neg2, C2, hh, hkeq, C3, hg_pt, how_del, hc2),
                                )
                            )(B.fst(B.fst(B.fst(hs))), B.snd(B.fst(B.fst(hs))), B.fst(B.snd(B.fst(hs))), B.snd(B.snd(B.fst(hs))), B.fst(B.snd(hs)), B.fst(B.snd(B.snd(hs))), B.snd(B.snd(B.snd(hs))), B.fst(db), B.fst(B.snd(db)), B.snd(B.snd(db))),
                        ),
                    ),
                )
            )(B.fst(B.fst(p)), B.snd(B.fst(p)), B.fst(B.fst(B.snd(p))), B.snd(B.fst(B.snd(p))), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p)))),
        ),
    )

    d_u2_del_cr_ck = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s3", B.nat()), ("neg2", B.bool_t()), ("k0", B.nat()), ("d1", B.nat()), ("ck", B.bool_t())],
            lambda n1, s3, neg2, k0, d1, ck: B.pi(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.pi(
                    "hh", and_f(pr.nat_le(k0, B.succ(s3)), pr.nat_lt(cw_of(ck), pr.add(B.nat_lit(2), pr.add(n1, k0)))),
                    lambda hh: B.arrow(
                        pr.nat_le(k0, d1),
                        B.arrow(
                            pr.nat_le(d1, s3),
                            B.arrow(
                                H.reads_w(B.app(B.fst(C2), B.succ(d1)), pr.add(B.nat_lit(2), pr.add(n1, k0))),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k0), pr.add(B.nat_lit(2), pr.add(n1, k0))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k0), cw_of(ck), F))),
                                    B.arrow(cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2), B.arrow(cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2)), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s3", B.nat()), ("neg2", B.bool_t()), ("k0", B.nat()), ("d1", B.nat()), ("ck", B.bool_t())],
            lambda n1, s3, neg2, k0, d1, ck: B.lam(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.lam(
                    "hh", and_f(pr.nat_le(k0, B.succ(s3)), pr.nat_lt(cw_of(ck), pr.add(B.nat_lit(2), pr.add(n1, k0)))),
                    lambda hh: B.lam(
                        "hkd", pr.nat_le(k0, d1),
                        lambda hkd: B.lam(
                            "hd1", pr.nat_le(d1, s3),
                            lambda hd1: B.lam(
                                "hrd", H.reads_w(B.app(B.fst(C2), B.succ(d1)), pr.add(B.nat_lit(2), pr.add(n1, k0))),
                                lambda hrd: B.lam(
                                    "hkeq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k0), pr.add(B.nat_lit(2), pr.add(n1, k0))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k0), cw_of(ck), F))),
                                    lambda hkeq: B.lam(
                                        "hb2", cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2),
                                        lambda hb2: B.lam(
                                            "hc2", cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2)),
                                            lambda hc2: (
                                                lambda t_hh, t_hkd, t_hd1, t_hrd, t_hkeq, t_hb2, t_hc2: B.app(
                                                    B.const(d_u2_del_cr_db),
                                                    pair_f(B.prod(B.nat(), B.nat()), B.prod(B.prod(B.nat(), B.nat()), B.prod(B.bool_t(), B.bool_t())), pair_f(B.nat(), B.nat(), n1, s3), pair_f(B.prod(B.nat(), B.nat()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.nat(), B.nat(), k0, d1), pair_f(B.bool_t(), B.bool_t(), neg2, ck))),
                                                    C2,
                                                    pair_f(
                                                        and_f(and_f(t_hh, t_hkd), and_f(t_hd1, t_hrd)),
                                                        and_f(t_hkeq, and_f(t_hb2, t_hc2)),
                                                        pair_f(and_f(t_hh, t_hkd), and_f(t_hd1, t_hrd), pair_f(t_hh, t_hkd, hh, hkd), pair_f(t_hd1, t_hrd, hd1, hrd)),
                                                        pair_f(t_hkeq, and_f(t_hb2, t_hc2), hkeq, pair_f(t_hb2, t_hc2, hb2, hc2)),
                                                    ),
                                                    B.app(B.const(d_mk_del_basic_ex), n1, B.succ(s3), k0, cw_of(ck), F, C2, hh),
                                                )
                                            )(
                                                and_f(pr.nat_le(k0, B.succ(s3)), pr.nat_lt(cw_of(ck), pr.add(B.nat_lit(2), pr.add(n1, k0)))),
                                                pr.nat_le(k0, d1),
                                                pr.nat_le(d1, s3),
                                                H.reads_w(B.app(B.fst(C2), B.succ(d1)), pr.add(B.nat_lit(2), pr.add(n1, k0))),
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k0), pr.add(B.nat_lit(2), pr.add(n1, k0))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k0), cw_of(ck), F))),
                                                cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2),
                                                cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2)),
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

    d_u2_del_const_and_reader = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s3", B.nat()), ("neg2", B.bool_t()), ("k0", B.nat()), ("d1", B.nat())],
            lambda n1, s3, neg2, k0, d1: B.pi(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.arrow(
                    pr.nat_le(k0, d1),
                    B.arrow(
                        pr.nat_le(d1, s3),
                        B.arrow(
                            and_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(2))),
                            B.arrow(
                                H.reads_w(B.app(B.fst(C2), B.succ(d1)), pr.add(B.nat_lit(2), pr.add(n1, k0))),
                                B.arrow(cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2), B.arrow(cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2)), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s3", B.nat()), ("neg2", B.bool_t()), ("k0", B.nat()), ("d1", B.nat())],
            lambda n1, s3, neg2, k0, d1: B.lam(
                "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                lambda C2: B.lam(
                    "hkd", pr.nat_le(k0, d1),
                    lambda hkd: B.lam(
                        "hd1", pr.nat_le(d1, s3),
                        lambda hd1: B.lam(
                            "hboth", and_f(pr.nat_lt(B.fst(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(2)), pr.nat_lt(B.snd(B.snd(B.app(B.fst(C2), k0))), B.nat_lit(2))),
                            lambda hboth: B.lam(
                                "hrd", H.reads_w(B.app(B.fst(C2), B.succ(d1)), pr.add(B.nat_lit(2), pr.add(n1, k0))),
                                lambda hrd: B.lam(
                                    "hb2", cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2),
                                    lambda hb2: B.lam(
                                        "hc2", cc.computes(n1, B.succ(B.succ(s3)), C2, fn_par(n1, neg2)),
                                        lambda hc2: (
                                            lambda gk2, twk, hks: (
                                                lambda ck: B.app(
                                                    B.const(d_u2_del_cr_ck), n1, s3, neg2, k0, d1, ck, C2,
                                                    pair_f(pr.nat_le(k0, B.succ(s3)), pr.nat_lt(cw_of(ck), twk), hks, B.app(B.const(d_cw_lt_2p), ck, pr.add(n1, k0))),
                                                    hkd, hd1, hrd,
                                                    B.lam("x", cc.assign_ty, lambda x: (lambda tbl: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k0), twk), ck, B.app(B.const(rw.d_eval_wn), tbl, cw_of(ck), F), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k0), twk), B.app(B.const(cc.eval_b2), B.fst(gk2), B.app(tbl, B.fst(B.snd(gk2))), B.app(tbl, B.snd(B.snd(gk2)))), ck, B.app(B.const(rw.d_eval_table_at_g), n1, B.fst(C2), x, k0), B.app(B.const(d_both_lt2_eval), tbl, gk2, pair_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T), B.app(B.const(rw.d_eval_table_c0), n1, B.fst(C2), x, k0), B.app(B.const(rw.d_eval_table_c1), n1, B.fst(C2), x, k0)), hboth)), pr.sym(B.bool_t(), B.app(tbl, cw_of(ck)), ck, B.bool_rec(B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(tbl, cw_of(b)), b)), B.app(B.const(rw.d_eval_table_c0), n1, B.fst(C2), x, k0), B.app(B.const(rw.d_eval_table_c1), n1, B.fst(C2), x, k0), ck))))(B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k0))),
                                                    hb2, hc2,
                                                )
                                            )(B.app(B.const(cc.eval_b2), B.fst(gk2), pr.eq_b(B.fst(B.snd(gk2)), B.nat_lit(1)), pr.eq_b(B.snd(B.snd(gk2)), B.nat_lit(1))))
                                        )(B.app(B.fst(C2), k0), pr.add(B.nat_lit(2), pr.add(n1, k0)), B.app(B.const(pr.nat_le_trans_d), k0, s3, B.succ(s3), B.app(B.const(pr.nat_le_trans_d), k0, d1, s3, hkd, hd1), B.app(B.const(rw.d_le_succ_self), s3))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    d_c2_reads_gk = sb.add_import_def(
        B.pis([("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat()), ("d0", B.nat())], lambda n1, s_rem, i, bi, ci, k0, d0: B.pi("C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)), lambda C: B.pi("C2", cc.circuit_ty(n1, s_rem), lambda C2: B.arrow(pr.nat_lt(i, B.succ(n1)), B.arrow(c2_uv_ty(n1, s_rem, i, bi, ci, C, C2), B.arrow(H.reads_w(B.app(B.fst(C), B.succ(d0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))), H.reads_w(B.app(B.fst(C2), d0), pr.add(B.nat_lit(2), pr.add(n1, k0))))))))),
        B.lams(
            [("n1", B.nat()), ("s_rem", B.nat()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat()), ("d0", B.nat())],
            lambda n1, s_rem, i, bi, ci, k0, d0: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s_rem)),
                lambda C: B.lam(
                    "C2", cc.circuit_ty(n1, s_rem),
                    lambda C2: B.lam(
                        "hi", pr.nat_lt(i, B.succ(n1)),
                        lambda hi: B.lam(
                            "huv2", c2_uv_ty(n1, s_rem, i, bi, ci, C, C2),
                            lambda huv2: B.lam(
                                "hrd", H.reads_w(B.app(B.fst(C), B.succ(d0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))),
                                lambda hrd: (
                                    lambda g_old, g_new, huv, tw_old, tw_new: pr.or_elim(
                                        B.idf(B.nat(), B.fst(B.snd(g_old)), tw_old), B.idf(B.nat(), B.snd(B.snd(g_old)), tw_old), H.reads_w(g_new, tw_new),
                                        B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g_old)), tw_old), lambda hu: inl_f(B.idf(B.nat(), B.fst(B.snd(g_new)), tw_new), B.idf(B.nat(), B.snd(B.snd(g_new)), tw_new), pr.trans(B.nat(), B.fst(B.snd(g_new)), map2_w(n1, i, bi, ci, B.fst(B.snd(g_old))), tw_new, B.fst(huv), B.app(B.const(d_map2_gk), n1, i, bi, ci, k0, B.fst(B.snd(g_old)), hi, hu)))),
                                        B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g_old)), tw_old), lambda hv: inr_f(B.idf(B.nat(), B.fst(B.snd(g_new)), tw_new), B.idf(B.nat(), B.snd(B.snd(g_new)), tw_new), pr.trans(B.nat(), B.snd(B.snd(g_new)), map2_w(n1, i, bi, ci, B.snd(B.snd(g_old))), tw_new, B.snd(huv), B.app(B.const(d_map2_gk), n1, i, bi, ci, k0, B.snd(B.snd(g_old)), hi, hv)))),
                                        hrd,
                                    )
                                )(B.app(B.fst(C), B.succ(d0)), B.app(B.fst(C2), d0), B.app(huv2, d0), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0))), pr.add(B.nat_lit(2), pr.add(n1, k0))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Full Subcase 3b (`c0 == k0`, given `d` consumer of `succ k0` -> `s2 = succ s3`, `d = succ (succ d1)`!)
    d_has_reader_after = sb.add_import_def(
        B.pis([("gates", rw.gates_ty), ("lo", B.nat()), ("hi", B.nat()), ("tw", B.nat())], lambda *_a: B.sort_f(0)),
        B.lams([("gates", rw.gates_ty), ("lo", B.nat()), ("hi", B.nat()), ("tw", B.nat())], lambda gates, lo, hi, tw: B.sigma("d", B.nat(), lambda d: and_f(and_f(pr.nat_le(lo, d), pr.nat_lt(d, hi)), H.reads_w(B.app(gates, d), tw)))),
    )
    d_u2_branch_eq_d1_res = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s3", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat()), ("d1", B.nat())],
            lambda n1, s3, neg, i, bi, ci, k0, d1: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                lambda C: B.arrow(
                    pr.nat_lt(i, B.succ(n1)),
                    B.arrow(
                        pr.nat_le(k0, d1),
                        B.arrow(
                            pr.nat_le(d1, s3),
                            B.arrow(
                                H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                B.arrow(
                                    H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                    B.arrow(
                                        H.reads_w(B.app(B.fst(C), B.succ(B.succ(d1))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))),
                                        B.arrow(
                                            cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C),
                                            B.arrow(c2_res_ty(n1, B.succ(B.succ(s3)), neg, i, bi, ci, C), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3))))),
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
            [("n1", B.nat()), ("s3", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat()), ("d1", B.nat())],
            lambda n1, s3, neg, i, bi, ci, k0, d1: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.lam(
                        "hkd", pr.nat_le(k0, d1),
                        lambda hkd: B.lam(
                            "hd1", pr.nat_le(d1, s3),
                            lambda hd1: B.lam(
                                "hrg", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                lambda hrg: B.lam(
                                    "hri", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                    lambda hri: B.lam(
                                        "hrd", H.reads_w(B.app(B.fst(C), B.succ(B.succ(d1))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))),
                                        lambda hrd: B.lam(
                                            "hb", cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C),
                                            lambda hb: B.lam(
                                                "res2", c2_res_ty(n1, B.succ(B.succ(s3)), neg, i, bi, ci, C),
                                                lambda res2: (
                                                    lambda C2, hg2, hu2_2, hc2: B.app(
                                                        B.const(d_u2_del_const_and_reader), n1, s3, bool_xor(neg, bi), k0, d1,
                                                        C2, hkd, hd1,
                                                        B.app(B.const(d_c2_both_lt2), n1, B.succ(B.succ(s3)), i, bi, ci, k0, C, C2, hi, hg2, hrg, hri),
                                                        B.app(B.const(d_c2_reads_gk), n1, B.succ(B.succ(s3)), i, bi, ci, k0, B.succ(d1), C, C2, hi, hg2, hrd),
                                                        B.app(hu2_2, hb),
                                                        hc2,
                                                    )
                                                )(B.fst(res2), B.fst(B.snd(res2)), B.fst(B.snd(B.snd(B.snd(res2)))), B.snd(B.snd(B.snd(B.snd(res2))))),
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
    # Pure-Nat reader unpackers (avoids nested `B.nat_rec` inside deep `OP_LAM` stacks!)
    d_no_reader_le2 = sb.add_import_def(
        B.pis(
            [("gates", rw.gates_ty), ("k0", B.nat()), ("twk", B.nat())],
            lambda gates, k0, twk: B.arrow(B.app(B.const(d_has_reader_after), gates, B.succ(B.succ(k0)), B.nat_lit(2), twk), B.empty()),
        ),
        B.lams(
            [("gates", rw.gates_ty), ("k0", B.nat()), ("twk", B.nat())],
            lambda gates, k0, twk: B.lam(
                "pd", B.app(B.const(d_has_reader_after), gates, B.succ(B.succ(k0)), B.nat_lit(2), twk),
                lambda pd: B.app(B.const(pr.nat_not_succ_le_zero_d), k0, B.app(B.const(pr.nat_le_pred_both_d), B.succ(k0), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(k0)), B.nat_lit(1), B.app(B.const(pr.nat_le_trans_d), B.succ(B.succ(B.succ(k0))), B.succ(B.fst(pd)), B.nat_lit(2), B.pair(pr.nat_le(B.succ(B.succ(B.succ(k0))), B.succ(B.fst(pd))), B.fst(B.fst(B.fst(B.snd(pd)))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(B.succ(B.succ(k0)), B.fst(B.fst(B.fst(B.snd(pd))))), B.fst(pd), B.snd(B.fst(B.fst(B.snd(pd)))))), B.snd(B.fst(B.snd(pd))))))),
            ),
        ),
    )

    d_unpack_reader_ss = sb.add_import_def(
        B.pis(
            [("gates", rw.gates_ty), ("k0", B.nat()), ("s3", B.nat()), ("twk", B.nat())],
            lambda gates, k0, s3, twk: B.arrow(
                B.app(B.const(d_has_reader_after), gates, B.succ(B.succ(k0)), B.succ(B.succ(B.succ(s3))), twk),
                B.sigma("d1", B.nat(), lambda d1: and_f(and_f(pr.nat_le(k0, d1), pr.nat_le(d1, s3)), H.reads_w(B.app(gates, B.succ(B.succ(d1))), twk))),
            ),
        ),
        B.lams(
            [("gates", rw.gates_ty), ("k0", B.nat()), ("s3", B.nat()), ("twk", B.nat())],
            lambda gates, k0, s3, twk: B.lam(
                "pd", B.app(B.const(d_has_reader_after), gates, B.succ(B.succ(k0)), B.succ(B.succ(B.succ(s3))), twk),
                lambda pd: (
                    lambda ret_ty: B.app(
                        B.nat_rec(
                            B.lam("dv", B.nat(), lambda dv: B.arrow(and_f(and_f(pr.nat_le(B.succ(B.succ(k0)), dv), pr.nat_lt(dv, B.succ(B.succ(B.succ(s3))))), H.reads_w(B.app(gates, dv), twk)), ret_ty)),
                            B.lam("h0", and_f(and_f(pr.nat_le(B.succ(B.succ(k0)), B.zero()), pr.nat_lt(B.zero(), B.succ(B.succ(B.succ(s3))))), H.reads_w(B.app(gates, B.zero()), twk)), lambda h0: exfalso_f(ret_ty, B.app(B.const(pr.nat_not_succ_le_zero_d), B.succ(k0), B.fst(B.fst(h0))))),
                            B.lam(
                                "d0", B.nat(),
                                lambda d0: lam_const(
                                    B.arrow(and_f(and_f(pr.nat_le(B.succ(B.succ(k0)), d0), pr.nat_lt(d0, B.succ(B.succ(B.succ(s3))))), H.reads_w(B.app(gates, d0), twk)), ret_ty),
                                    B.nat_rec(
                                        B.lam("u", B.nat(), lambda u: B.arrow(and_f(and_f(pr.nat_le(B.succ(B.succ(k0)), B.succ(u)), pr.nat_lt(B.succ(u), B.succ(B.succ(B.succ(s3))))), H.reads_w(B.app(gates, B.succ(u)), twk)), ret_ty)),
                                        B.lam("h1", and_f(and_f(pr.nat_le(B.succ(B.succ(k0)), B.nat_lit(1)), pr.nat_lt(B.nat_lit(1), B.succ(B.succ(B.succ(s3))))), H.reads_w(B.app(gates, B.nat_lit(1)), twk)), lambda h1: exfalso_f(ret_ty, B.app(B.const(pr.nat_not_succ_le_zero_d), k0, B.app(B.const(pr.nat_le_pred_both_d), B.succ(k0), B.zero(), B.fst(B.fst(h1)))))),
                                        B.lam(
                                            "d1", B.nat(),
                                            lambda d1: lam_const(
                                                B.arrow(and_f(and_f(pr.nat_le(B.succ(B.succ(k0)), B.succ(d1)), pr.nat_lt(B.succ(d1), B.succ(B.succ(B.succ(s3))))), H.reads_w(B.app(gates, B.succ(d1)), twk)), ret_ty),
                                                B.lam(
                                                    "h2", and_f(and_f(pr.nat_le(B.succ(B.succ(k0)), B.succ(B.succ(d1))), pr.nat_lt(B.succ(B.succ(d1)), B.succ(B.succ(B.succ(s3))))), H.reads_w(B.app(gates, B.succ(B.succ(d1))), twk)),
                                                    lambda h2: B.pair(
                                                        ret_ty, d1,
                                                        pair_f(
                                                            and_f(pr.nat_le(k0, d1), pr.nat_le(d1, s3)),
                                                            H.reads_w(B.app(gates, B.succ(B.succ(d1))), twk),
                                                            pair_f(
                                                                pr.nat_le(k0, d1), pr.nat_le(d1, s3),
                                                                B.app(B.const(pr.nat_le_pred_both_d), k0, d1, B.app(B.const(pr.nat_le_pred_both_d), B.succ(k0), B.succ(d1), B.fst(B.fst(h2)))),
                                                                B.app(B.const(pr.nat_le_pred_both_d), d1, s3, B.app(B.const(pr.nat_le_pred_both_d), B.succ(d1), B.succ(s3), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(d1)), B.succ(B.succ(s3)), B.snd(B.fst(h2))))),
                                                            ),
                                                            B.snd(h2),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        d0,
                                    ),
                                ),
                            ),
                            B.fst(pd),
                        ),
                        B.snd(pd),
                    )
                )(B.sigma("d1", B.nat(), lambda d1: and_f(and_f(pr.nat_le(k0, d1), pr.nat_le(d1, s3)), H.reads_w(B.app(gates, B.succ(B.succ(d1))), twk)))),
            ),
        ),
    )

    def _eq_has_d_cod(n1, sv, neg, i, bi, ci, k0):
        return B.pi(
            "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(sv))),
            lambda C: B.arrow(
                pr.nat_lt(i, B.succ(n1)),
                B.arrow(
                    B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                    B.arrow(
                        B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                        B.arrow(
                            H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                            B.arrow(
                                H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                B.arrow(
                                    cc.in_basis(B.succ(n1), B.succ(B.succ(sv)), B.const(cc.basis_u2_d), C),
                                    B.arrow(
                                        cc.computes(B.succ(n1), B.succ(B.succ(sv)), C, fn_par(B.succ(n1), neg)),
                                        B.arrow(B.app(B.const(d_has_reader_after), B.fst(C), B.succ(B.succ(k0)), B.succ(B.succ(sv)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))), step_ty(B.succ(n1), B.succ(B.succ(sv)))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

    d_u2_branch_eq_has_d_0 = sb.add_import_def(
        B.pis([("n1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())], lambda n1, neg, i, bi, ci, k0: _eq_has_d_cod(n1, B.zero(), neg, i, bi, ci, k0)),
        B.lams(
            [("n1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n1, neg, i, bi, ci, k0: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.nat_lit(2)),
                lambda C: lam_const(pr.nat_lt(i, B.succ(n1)), lam_const(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), lam_const(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)), lam_const(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), lam_const(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)), lam_const(cc.in_basis(B.succ(n1), B.nat_lit(2), B.const(cc.basis_u2_d), C), lam_const(cc.computes(B.succ(n1), B.nat_lit(2), C, fn_par(B.succ(n1), neg)), B.lam("pd", B.app(B.const(d_has_reader_after), B.fst(C), B.succ(B.succ(k0)), B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))), lambda pd: exfalso_f(step_ty(B.succ(n1), B.nat_lit(2)), B.app(B.const(d_no_reader_le2), B.fst(C), k0, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0))), pd)))))))))),
            ),
        ),
    )

    p_eqd_ty = B.prod(B.prod(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.nat())), B.prod(B.bool_t(), B.prod(B.bool_t(), B.bool_t())))
    def _eqd_hs_ty(n1, s3, i, k0, C):
        return and_f(
            and_f(pr.nat_lt(i, B.succ(n1)), H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))),
            and_f(H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)), cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C)),
        )

    d_u2_branch_eq_on_u = sb.add_import_def(
        B.pi(
            "p", p_eqd_ty,
            lambda p: (
                lambda n1, s3, i, k0, neg, bi, ci: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        _eqd_hs_ty(n1, s3, i, k0, C),
                        B.arrow(
                            B.sigma("d1", B.nat(), lambda d1: and_f(and_f(pr.nat_le(k0, d1), pr.nat_le(d1, s3)), H.reads_w(B.app(B.fst(C), B.succ(B.succ(d1))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))))),
                            B.arrow(c2_res_ty(n1, B.succ(B.succ(s3)), neg, i, bi, ci, C), step_ty(B.succ(n1), B.succ(B.succ(B.succ(s3))))),
                        ),
                    ),
                )
            )(B.fst(B.fst(B.fst(p))), B.snd(B.fst(B.fst(p))), B.fst(B.snd(B.fst(p))), B.snd(B.snd(B.fst(p))), B.fst(B.snd(p)), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p)))),
        ),
        B.lam(
            "p", p_eqd_ty,
            lambda p: (
                lambda n1, s3, i, k0, neg, bi, ci: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hs", _eqd_hs_ty(n1, s3, i, k0, C),
                        lambda hs: B.lam(
                            "u", B.sigma("d1", B.nat(), lambda d1: and_f(and_f(pr.nat_le(k0, d1), pr.nat_le(d1, s3)), H.reads_w(B.app(B.fst(C), B.succ(B.succ(d1))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))))),
                            lambda u: B.lam(
                                "c2r", c2_res_ty(n1, B.succ(B.succ(s3)), neg, i, bi, ci, C),
                                lambda c2r: B.app(
                                    B.const(d_u2_branch_eq_d1_res), n1, s3, neg, i, bi, ci, k0, B.fst(u), C,
                                    B.fst(B.fst(hs)), B.fst(B.fst(B.snd(u))), B.snd(B.fst(B.snd(u))),
                                    B.snd(B.fst(hs)), B.fst(B.snd(hs)), B.snd(B.snd(u)), B.snd(B.snd(hs)), c2r,
                                ),
                            ),
                        ),
                    ),
                )
            )(B.fst(B.fst(B.fst(p))), B.snd(B.fst(B.fst(p))), B.fst(B.snd(B.fst(p))), B.snd(B.snd(B.fst(p))), B.fst(B.snd(p)), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p)))),
        ),
    )

    d_u2_branch_eq_has_d_s = sb.add_import_def(
        B.pis([("n1", B.nat()), ("s3", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())], lambda n1, s3, neg, i, bi, ci, k0: _eq_has_d_cod(n1, B.succ(s3), neg, i, bi, ci, k0)),
        B.lams(
            [("n1", B.nat()), ("s3", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n1, s3, neg, i, bi, ci, k0: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                lambda C: B.lam(
                    "hi", pr.nat_lt(i, B.succ(n1)),
                    lambda hi: B.lam(
                        "hu0", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                        lambda hu0: B.lam(
                            "hrow", B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                            lambda hrow: B.lam(
                                "hrg", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                lambda hrg: B.lam(
                                    "hri", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                    lambda hri: B.lam(
                                        "hb", cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C),
                                        lambda hb: B.lam(
                                            "hc", cc.computes(B.succ(n1), B.succ(B.succ(B.succ(s3))), C, fn_par(B.succ(n1), neg)),
                                            lambda hc: B.lam(
                                                "pd", B.app(B.const(d_has_reader_after), B.fst(C), B.succ(B.succ(k0)), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))),
                                                lambda pd: (
                                                    lambda t_hi, t_hrg, t_hri, t_hb: B.app(
                                                        B.const(d_u2_branch_eq_on_u),
                                                        pair_f(B.prod(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.nat())), B.prod(B.bool_t(), B.prod(B.bool_t(), B.bool_t())), pair_f(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.nat()), pair_f(B.nat(), B.nat(), n1, s3), pair_f(B.nat(), B.nat(), i, k0)), pair_f(B.bool_t(), B.prod(B.bool_t(), B.bool_t()), neg, pair_f(B.bool_t(), B.bool_t(), bi, ci))),
                                                        C,
                                                        pair_f(and_f(t_hi, t_hrg), and_f(t_hri, t_hb), pair_f(t_hi, t_hrg, hi, hrg), pair_f(t_hri, t_hb, hri, hb)),
                                                        B.app(B.const(d_unpack_reader_ss), B.fst(C), k0, s3, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0))), pd),
                                                        B.app(B.const(d_mk_c2_ex), n1, B.succ(B.succ(s3)), neg, i, bi, ci, C, hi, hu0, hrow, hc),
                                                    )
                                                )(
                                                    pr.nat_lt(i, B.succ(n1)),
                                                    H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                                    H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                                    cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C),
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

    d_u2_branch_eq_has_d = sb.add_import_def(
        B.pis([("n1", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())], lambda n1, s2, neg, i, bi, ci, k0: _eq_has_d_cod(n1, s2, neg, i, bi, ci, k0)),
        B.lams(
            [("n1", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n1, s2, neg, i, bi, ci, k0: B.nat_rec(
                B.lam("sv", B.nat(), lambda sv: _eq_has_d_cod(n1, sv, neg, i, bi, ci, k0)),
                B.app(B.const(d_u2_branch_eq_has_d_0), n1, neg, i, bi, ci, k0),
                B.lam("s3", B.nat(), lambda s3: lam_const(_eq_has_d_cod(n1, s3, neg, i, bi, ci, k0), B.app(B.const(d_u2_branch_eq_has_d_s), n1, s3, neg, i, bi, ci, k0))),
                s2,
            ),
        ),
    )

    # Full Subcase 3b dispatcher (`c0 == k0`: find consumer `d` of gate `succ k0`!)
    d_u2_branch_eq = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n1, s2, neg, i, bi, ci, k0: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                lambda C: B.arrow(
                    pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    B.arrow(
                        pr.nat_lt(i, B.succ(n1)),
                        B.arrow(
                            B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                            B.arrow(
                                B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                B.arrow(
                                    pr.nat_le(k0, s2),
                                    B.arrow(
                                        H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                        B.arrow(
                                            H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                            B.arrow(cc.in_basis(B.succ(n1), B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, fn_par(B.succ(n1), neg)), step_ty(B.succ(n1), B.succ(B.succ(s2))))),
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
            [("n1", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t()), ("k0", B.nat())],
            lambda n1, s2, neg, i, bi, ci, k0: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    lambda hn3: B.lam(
                        "hi", pr.nat_lt(i, B.succ(n1)),
                        lambda hi: B.lam(
                            "hu0", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                            lambda hu0: B.lam(
                                "hrow", B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                lambda hrow: B.lam(
                                    "hk0", pr.nat_le(k0, s2),
                                    lambda hk0: B.lam(
                                        "hrg", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                        lambda hrg: B.lam(
                                            "hri", H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)),
                                            lambda hri: B.lam(
                                                "hb", cc.in_basis(B.succ(n1), B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C),
                                                lambda hb: B.lam(
                                                    "hc", cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, fn_par(B.succ(n1), neg)),
                                                    lambda hc: (
                                                        lambda n, twk: pr.or_elim(
                                                            B.app(B.const(d_has_reader_after), B.fst(C), B.succ(B.succ(k0)), B.succ(B.succ(s2)), twk),
                                                            B.app(B.const(d_unread_after), n, B.fst(C), B.succ(s2), B.succ(k0)),
                                                            step_ty(n, B.succ(B.succ(s2))),
                                                            B.lam("pd", B.app(B.const(d_has_reader_after), B.fst(C), B.succ(B.succ(k0)), B.succ(B.succ(s2)), twk), lambda pd: B.app(B.const(d_u2_branch_eq_has_d), n1, s2, neg, i, bi, ci, k0, C, hi, hu0, hrow, hrg, hri, hb, hc, pd)),
                                                            B.lam(
                                                                "hunr", B.app(B.const(d_unread_after), n, B.fst(C), B.succ(s2), B.succ(k0)),
                                                                lambda hunr: pr.or_elim(
                                                                    B.idf(B.nat(), B.fst(B.snd(C)), twk), not_f(B.idf(B.nat(), B.fst(B.snd(C)), twk)), step_ty(n, B.succ(B.succ(s2))),
                                                                    B.lam("how", B.idf(B.nat(), B.fst(B.snd(C)), twk), lambda how: exfalso_f(step_ty(n, B.succ(B.succ(s2))), B.app(B.const(d_u2_eq_out_contra), n1, s2, neg, i, bi, ci, k0, C, hn3, hi, hu0, hrow, hk0, hrg, hri, how, hc))),
                                                                    B.lam("hnow", not_f(B.idf(B.nat(), B.fst(B.snd(C)), twk)), lambda hnow: B.app(B.const(d_u2_on_dead), n, B.succ(s2), neg, B.succ(k0), C, B.pair(pr.nat_le(B.succ(k0), B.succ(s2)), B.fst(hk0), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(k0, B.fst(hk0)), s2, B.snd(hk0))), hunr, hnow, hb, hc)),
                                                                    B.app(B.const(pr.nat_eq_dec_d), B.fst(B.snd(C)), twk),
                                                                ),
                                                            ),
                                                            B.app(B.const(gt.d_find_reader), B.fst(C), B.succ(B.succ(k0)), B.succ(B.succ(s2)), twk),
                                                        )
                                                    )(B.succ(n1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k0)))),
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

    # 9. Dispatch on `(pk, pc)` (both `1 <= k, c < succ s1` exist -> `s1 = succ s2`, split `c0 == k0` vs `c0 != k0`)!
    d_no_reader1_lt1 = sb.add_import_def(
        B.pis([("gates", rw.gates_ty), ("tw", B.nat())], lambda gates, tw: B.arrow(H.has_reader1(gates, B.nat_lit(1), tw), B.empty())),
        B.lams(
            [("gates", rw.gates_ty), ("tw", B.nat())],
            lambda gates, tw: B.lam(
                "pk", H.has_reader1(gates, B.nat_lit(1), tw),
                lambda pk: B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), B.zero(), B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), B.succ(B.fst(pk)), B.nat_lit(1), B.pair(pr.nat_le(B.nat_lit(2), B.succ(B.fst(pk))), B.fst(B.fst(B.fst(B.snd(pk)))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(B.nat_lit(1), B.fst(B.fst(B.fst(B.snd(pk))))), B.fst(pk), B.snd(B.fst(B.fst(B.snd(pk)))))), B.snd(B.fst(B.snd(pk)))))),
            ),
        ),
    )

    d_unpack_reader1_ss = sb.add_import_def(
        B.pis(
            [("gates", rw.gates_ty), ("s2", B.nat()), ("tw", B.nat())],
            lambda gates, s2, tw: B.arrow(
                H.has_reader1(gates, B.succ(B.succ(s2)), tw),
                B.sigma("k0", B.nat(), lambda k0: and_f(pr.nat_le(k0, s2), H.reads_w(B.app(gates, B.succ(k0)), tw))),
            ),
        ),
        B.lams(
            [("gates", rw.gates_ty), ("s2", B.nat()), ("tw", B.nat())],
            lambda gates, s2, tw: B.lam(
                "pk", H.has_reader1(gates, B.succ(B.succ(s2)), tw),
                lambda pk: (
                    lambda ret_ty: B.app(
                        B.nat_rec(
                            B.lam("kv", B.nat(), lambda kv: B.arrow(and_f(and_f(pr.nat_le(B.nat_lit(1), kv), pr.nat_lt(kv, B.succ(B.succ(s2)))), H.reads_w(B.app(gates, kv), tw)), ret_ty)),
                            B.lam("h0", and_f(and_f(pr.nat_le(B.nat_lit(1), B.zero()), pr.nat_lt(B.zero(), B.succ(B.succ(s2)))), H.reads_w(B.app(gates, B.zero()), tw)), lambda h0: exfalso_f(ret_ty, B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.fst(B.fst(h0))))),
                            B.lam(
                                "k0", B.nat(),
                                lambda k0: lam_const(
                                    B.arrow(and_f(and_f(pr.nat_le(B.nat_lit(1), k0), pr.nat_lt(k0, B.succ(B.succ(s2)))), H.reads_w(B.app(gates, k0), tw)), ret_ty),
                                    B.lam(
                                        "hks", and_f(and_f(pr.nat_le(B.nat_lit(1), B.succ(k0)), pr.nat_lt(B.succ(k0), B.succ(B.succ(s2)))), H.reads_w(B.app(gates, B.succ(k0)), tw)),
                                        lambda hks: B.pair(
                                            ret_ty, k0,
                                            pair_f(
                                                pr.nat_le(k0, s2), H.reads_w(B.app(gates, B.succ(k0)), tw),
                                                B.app(B.const(pr.nat_le_pred_both_d), k0, s2, B.app(B.const(pr.nat_le_pred_both_d), B.succ(k0), B.succ(s2), B.snd(B.fst(hks)))),
                                                B.snd(hks),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            B.fst(pk),
                        ),
                        B.snd(pk),
                    )
                )(B.sigma("k0", B.nat(), lambda k0: and_f(pr.nat_le(k0, s2), H.reads_w(B.app(gates, B.succ(k0)), tw)))),
            ),
        ),
    )

    def _on_pk_pc_cod(n1, sv, neg, i, bi, ci):
        return B.pi(
            "C", cc.circuit_ty(B.succ(n1), B.succ(sv)),
            lambda C: B.arrow(
                pr.nat_le(B.nat_lit(3), B.succ(n1)),
                B.arrow(
                    pr.nat_lt(i, B.succ(n1)),
                    B.arrow(
                        B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                        B.arrow(
                            B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                            B.arrow(
                                cc.in_basis(B.succ(n1), B.succ(sv), B.const(cc.basis_u2_d), C),
                                B.arrow(
                                    cc.computes(B.succ(n1), B.succ(sv), C, fn_par(B.succ(n1), neg)),
                                    B.arrow(
                                        H.has_reader1(B.fst(C), B.succ(sv), pr.add(B.nat_lit(2), i)),
                                        B.arrow(H.has_reader1(B.fst(C), B.succ(sv), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), step_ty(B.succ(n1), B.succ(sv))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

    d_u2_on_pk_pc_0 = sb.add_import_def(
        B.pis([("n1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())], lambda n1, neg, i, bi, ci: _on_pk_pc_cod(n1, B.zero(), neg, i, bi, ci)),
        B.lams(
            [("n1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, neg, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.nat_lit(1)),
                lambda C: lam_const(pr.nat_le(B.nat_lit(3), B.succ(n1)), lam_const(pr.nat_lt(i, B.succ(n1)), lam_const(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)), lam_const(B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)), lam_const(cc.in_basis(B.succ(n1), B.nat_lit(1), B.const(cc.basis_u2_d), C), lam_const(cc.computes(B.succ(n1), B.nat_lit(1), C, fn_par(B.succ(n1), neg)), B.lam("pk", H.has_reader1(B.fst(C), B.nat_lit(1), pr.add(B.nat_lit(2), i)), lambda pk: lam_const(H.has_reader1(B.fst(C), B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), exfalso_f(step_ty(B.succ(n1), B.nat_lit(1)), B.app(B.const(d_no_reader1_lt1), B.fst(C), pr.add(B.nat_lit(2), i), pk)))))))))),
            ),
        ),
    )

    p_pkpc_ty = B.prod(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(B.bool_t(), B.prod(B.bool_t(), B.bool_t())))
    def _pkpc_hs_ty(n1, s2, neg, i, bi, ci, C):
        return and_f(
            and_f(pr.nat_le(B.nat_lit(3), B.succ(n1)), and_f(pr.nat_lt(i, B.succ(n1)), B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)))),
            and_f(
                B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                and_f(cc.in_basis(B.succ(n1), B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C), cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, fn_par(B.succ(n1), neg))),
            ),
        )

    d_u2_on_pk_pc_on_u = sb.add_import_def(
        B.pi(
            "p", p_pkpc_ty,
            lambda p: (
                lambda n1, s2, i, neg, bi, ci: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        _pkpc_hs_ty(n1, s2, neg, i, bi, ci, C),
                        B.arrow(
                            B.sigma("k0", B.nat(), lambda k0: and_f(pr.nat_le(k0, s2), H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)))),
                            B.arrow(
                                B.sigma("c0", B.nat(), lambda c0: and_f(pr.nat_le(c0, s2), H.reads_w(B.app(B.fst(C), B.succ(c0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))),
                                step_ty(B.succ(n1), B.succ(B.succ(s2))),
                            ),
                        ),
                    ),
                )
            )(B.fst(B.fst(p)), B.fst(B.snd(B.fst(p))), B.snd(B.snd(B.fst(p))), B.fst(B.snd(p)), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p)))),
        ),
        B.lam(
            "p", p_pkpc_ty,
            lambda p: (
                lambda n1, s2, i, neg, bi, ci: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "hs", _pkpc_hs_ty(n1, s2, neg, i, bi, ci, C),
                        lambda hs: B.lam(
                            "uk", B.sigma("k0", B.nat(), lambda k0: and_f(pr.nat_le(k0, s2), H.reads_w(B.app(B.fst(C), B.succ(k0)), pr.add(B.nat_lit(2), i)))),
                            lambda uk: B.lam(
                                "uc", B.sigma("c0", B.nat(), lambda c0: and_f(pr.nat_le(c0, s2), H.reads_w(B.app(B.fst(C), B.succ(c0)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))),
                                lambda uc: (
                                    lambda hn3, hi, hu0, hrow, hb, hc, tw0, k0, c0: pr.or_elim(
                                        B.idf(B.nat(), c0, k0), not_f(B.idf(B.nat(), c0, k0)), step_ty(B.succ(n1), B.succ(B.succ(s2))),
                                        B.lam("heq", B.idf(B.nat(), c0, k0), lambda heq: B.app(B.const(d_u2_branch_eq), n1, s2, neg, i, bi, ci, k0, C, hn3, hi, hu0, hrow, B.fst(B.snd(uk)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: H.reads_w(B.app(B.fst(C), B.succ(u)), tw0)), c0, k0, heq, B.snd(B.snd(uc))), B.snd(B.snd(uk)), hb, hc)),
                                        B.lam("hne", not_f(B.idf(B.nat(), c0, k0)), lambda hne: B.app(B.const(d_u2_branch_ne), n1, s2, neg, i, bi, ci, c0, k0, C, hi, hu0, hrow, B.fst(B.snd(uc)), B.fst(B.snd(uk)), hne, B.snd(B.snd(uc)), B.snd(B.snd(uk)), hb, hc)),
                                        B.app(B.const(pr.nat_eq_dec_d), c0, k0),
                                    )
                                )(B.fst(B.fst(hs)), B.fst(B.snd(B.fst(hs))), B.snd(B.snd(B.fst(hs))), B.fst(B.snd(hs)), B.fst(B.snd(B.snd(hs))), B.snd(B.snd(B.snd(hs))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.fst(uk), B.fst(uc)),
                            ),
                        ),
                    ),
                )
            )(B.fst(B.fst(p)), B.fst(B.snd(B.fst(p))), B.snd(B.snd(B.fst(p))), B.fst(B.snd(p)), B.fst(B.snd(B.snd(p))), B.snd(B.snd(B.snd(p)))),
        ),
    )

    d_u2_on_pk_pc_s = sb.add_import_def(
        B.pis([("n1", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())], lambda n1, s2, neg, i, bi, ci: _on_pk_pc_cod(n1, B.succ(s2), neg, i, bi, ci)),
        B.lams(
            [("n1", B.nat()), ("s2", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s2, neg, i, bi, ci: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    lambda hn3: B.lam(
                        "hi", pr.nat_lt(i, B.succ(n1)),
                        lambda hi: B.lam(
                            "hu0", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                            lambda hu0: B.lam(
                                "hrow", B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                lambda hrow: B.lam(
                                    "hb", cc.in_basis(B.succ(n1), B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C),
                                    lambda hb: B.lam(
                                        "hc", cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, fn_par(B.succ(n1), neg)),
                                        lambda hc: B.lam(
                                            "pk", H.has_reader1(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), i)),
                                            lambda pk: B.lam(
                                                "pc", H.has_reader1(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                                lambda pc: (
                                                    lambda t_hn3, t_hi, t_hu0, t_hrow, t_hb, t_hc: B.app(
                                                        B.const(d_u2_on_pk_pc_on_u),
                                                        pair_f(B.prod(B.nat(), B.prod(B.nat(), B.nat())), B.prod(B.bool_t(), B.prod(B.bool_t(), B.bool_t())), pair_f(B.nat(), B.prod(B.nat(), B.nat()), n1, pair_f(B.nat(), B.nat(), s2, i)), pair_f(B.bool_t(), B.prod(B.bool_t(), B.bool_t()), neg, pair_f(B.bool_t(), B.bool_t(), bi, ci))),
                                                        C,
                                                        pair_f(and_f(t_hn3, and_f(t_hi, t_hu0)), and_f(t_hrow, and_f(t_hb, t_hc)), pair_f(t_hn3, and_f(t_hi, t_hu0), hn3, pair_f(t_hi, t_hu0, hi, hu0)), pair_f(t_hrow, and_f(t_hb, t_hc), hrow, pair_f(t_hb, t_hc, hb, hc))),
                                                        B.app(B.const(d_unpack_reader1_ss), B.fst(C), s2, pr.add(B.nat_lit(2), i), pk),
                                                        B.app(B.const(d_unpack_reader1_ss), B.fst(C), s2, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pc),
                                                    )
                                                )(
                                                    pr.nat_le(B.nat_lit(3), B.succ(n1)),
                                                    pr.nat_lt(i, B.succ(n1)),
                                                    B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), i)),
                                                    B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                                    cc.in_basis(B.succ(n1), B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C),
                                                    cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, fn_par(B.succ(n1), neg)),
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

    d_u2_on_pk_pc = sb.add_import_def(
        B.pis([("n1", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())], lambda n1, s1, neg, i, bi, ci: _on_pk_pc_cod(n1, s1, neg, i, bi, ci)),
        B.lams(
            [("n1", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("bi", B.bool_t()), ("ci", B.bool_t())],
            lambda n1, s1, neg, i, bi, ci: B.nat_rec(
                B.lam("sv", B.nat(), lambda sv: _on_pk_pc_cod(n1, sv, neg, i, bi, ci)),
                B.app(B.const(d_u2_on_pk_pc_0), n1, neg, i, bi, ci),
                B.lam("s2", B.nat(), lambda s2: lam_const(_on_pk_pc_cod(n1, s2, neg, i, bi, ci), B.app(B.const(d_u2_on_pk_pc_s), n1, s2, neg, i, bi, ci))),
                s1,
            ),
        ),
    )

    # 10. Genuine-U2-gate dispatcher (uses `d_elim_gen_ty` to avoid 5-deep `OP_SND` on `pgen`!)
    d_elim_gen_ty = sb.add_import_def(
        B.pis(
            [("op", cc.op_b2_ty), ("R", B.sort_f(0))],
            lambda op, R: B.arrow(
                B.pis(
                    [("bi", B.bool_t()), ("ci", B.bool_t()), ("bj", B.bool_t()), ("cj", B.bool_t())],
                    lambda bi, ci, bj, cj: B.arrow(
                        B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bi, y), ci)),
                        B.arrow(B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, x, bj), cj)), R),
                    ),
                ),
                B.arrow(B.app(B.const(d_gen_ty), op), R),
            ),
        ),
        B.lams(
            [("op", cc.op_b2_ty), ("R", B.sort_f(0))],
            lambda op, R: B.lam(
                "k",
                B.pis(
                    [("bi", B.bool_t()), ("ci", B.bool_t()), ("bj", B.bool_t()), ("cj", B.bool_t())],
                    lambda bi, ci, bj, cj: B.arrow(
                        B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, bi, y), ci)),
                        B.arrow(B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op, x, bj), cj)), R),
                    ),
                ),
                lambda k: B.lam(
                    "pgen", B.app(B.const(d_gen_ty), op),
                    lambda pgen: B.app(k, B.fst(pgen), B.fst(B.snd(pgen)), B.fst(B.snd(B.snd(pgen))), B.fst(B.snd(B.snd(B.snd(pgen)))), B.fst(B.snd(B.snd(B.snd(B.snd(pgen))))), B.snd(B.snd(B.snd(B.snd(B.snd(pgen)))))),
                ),
            ),
        ),
    )

    p_gen_n_ty = B.prod(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.nat()))
    p_gen_b_ty = B.prod(B.bool_t(), B.prod(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t())))
    def _gen_hs_ty(n1, s1, neg, i, j, bi, ci, bj, cj, C):
        return and_f(
            and_f(
                and_f(pr.nat_le(B.nat_lit(3), B.succ(n1)), pr.nat_lt(i, B.succ(n1))),
                and_f(and_f(pr.nat_lt(j, B.succ(n1)), not_f(B.idf(B.nat(), i, j))), and_f(H.g0_vars(B.app(B.fst(C), B.zero()), i, j), pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), B.fst(B.snd(C))))),
            ),
            and_f(
                and_f(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(B.succ(n1), B.succ(s1), C, fn_par(B.succ(n1), neg))),
                and_f(
                    B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                    B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)),
                ),
            ),
        )

    d_u2_on_genuine_core = sb.add_import_def(
        B.pis(
            [("pn", p_gen_n_ty), ("pb", p_gen_b_ty)],
            lambda pn, pb: (
                lambda n1, s1, i, j, neg, bi, ci, bj, cj: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(_gen_hs_ty(n1, s1, neg, i, j, bi, ci, bj, cj, C), step_ty(B.succ(n1), B.succ(s1))),
                )
            )(B.fst(B.fst(pn)), B.snd(B.fst(pn)), B.fst(B.snd(pn)), B.snd(B.snd(pn)), B.fst(pb), B.fst(B.fst(B.snd(pb))), B.snd(B.fst(B.snd(pb))), B.fst(B.snd(B.snd(pb))), B.snd(B.snd(B.snd(pb)))),
        ),
        B.lams(
            [("pn", p_gen_n_ty), ("pb", p_gen_b_ty)],
            lambda pn, pb: (
                lambda n1, s1, i, j, neg, bi, ci, bj, cj: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hs", _gen_hs_ty(n1, s1, neg, i, j, bi, ci, bj, cj, C),
                        lambda hs: (
                            lambda hn3, hi, hj, hij, huv, how_ge, hb, hc, hrow, hcol, n, tw0, twi: pr.or_elim(
                                H.has_reader1(B.fst(C), B.succ(s1), twi),
                                H.no_read1(B.fst(C), B.succ(s1), twi),
                                step_ty(n, B.succ(s1)),
                                B.lam(
                                    "pk", H.has_reader1(B.fst(C), B.succ(s1), twi),
                                    lambda pk: pr.or_elim(
                                        H.has_reader1(B.fst(C), B.succ(s1), tw0),
                                        H.no_read1(B.fst(C), B.succ(s1), tw0),
                                        step_ty(n, B.succ(s1)),
                                        B.lam("pc", H.has_reader1(B.fst(C), B.succ(s1), tw0), lambda pc: B.app(B.const(d_u2_on_pk_pc), n1, s1, neg, i, bi, ci, C, hn3, hi, B.fst(huv), hrow, hb, hc, pk, pc)),
                                        B.lam(
                                            "hnr0", H.no_read1(B.fst(C), B.succ(s1), tw0),
                                            lambda hnr0: pr.or_elim(
                                                B.idf(B.nat(), B.fst(B.snd(C)), tw0), not_f(B.idf(B.nat(), B.fst(B.snd(C)), tw0)), step_ty(n, B.succ(s1)),
                                                B.lam("how0", B.idf(B.nat(), B.fst(B.snd(C)), tw0), lambda how0: exfalso_f(step_ty(n, B.succ(s1)), B.app(B.const(d_u2_g0_out_pm), n, s1, neg, i, j, bj, cj, C, hi, hj, hij, huv, how0, hc, hcol, B.app(B.const(gt.d_third_var), n, i, j, hn3)))),
                                                B.lam("hnow0", not_f(B.idf(B.nat(), B.fst(B.snd(C)), tw0)), lambda hnow0: B.app(B.const(d_u2_on_dead), n, s1, neg, B.zero(), C, B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)), hnr0, hnow0, hb, hc)),
                                                B.app(B.const(pr.nat_eq_dec_d), B.fst(B.snd(C)), tw0),
                                            ),
                                        ),
                                        B.app(B.const(gt.d_find_reader), B.fst(C), B.nat_lit(1), B.succ(s1), tw0),
                                    ),
                                ),
                                B.lam("hnri", H.no_read1(B.fst(C), B.succ(s1), twi), lambda hnri: exfalso_f(step_ty(n, B.succ(s1)), B.app(B.const(d_u2_unread_i_pm), n, s1, neg, i, j, bj, cj, C, hi, hj, hij, huv, how_ge, hnri, hc, hcol, B.app(B.const(gt.d_third_var), n, i, j, hn3)))),
                                B.app(B.const(gt.d_find_reader), B.fst(C), B.nat_lit(1), B.succ(s1), twi),
                            )
                        )(
                            B.fst(B.fst(B.fst(hs))), B.snd(B.fst(B.fst(hs))),
                            B.fst(B.fst(B.snd(B.fst(hs)))), B.snd(B.fst(B.snd(B.fst(hs)))),
                            B.fst(B.snd(B.snd(B.fst(hs)))), B.snd(B.snd(B.snd(B.fst(hs)))),
                            B.fst(B.fst(B.snd(hs))), B.snd(B.fst(B.snd(hs))),
                            B.fst(B.snd(B.snd(hs))), B.snd(B.snd(B.snd(hs))),
                            B.succ(n1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), i),
                        ),
                    ),
                )
            )(B.fst(B.fst(pn)), B.snd(B.fst(pn)), B.fst(B.snd(pn)), B.snd(B.snd(pn)), B.fst(pb), B.fst(B.fst(B.snd(pb))), B.snd(B.fst(B.snd(pb))), B.fst(B.snd(B.snd(pb))), B.snd(B.snd(B.snd(pb)))),
        ),
    )

    d_u2_on_genuine_body = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat())],
            lambda n1, s1, neg, i, j: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    B.arrow(
                        pr.nat_lt(i, B.succ(n1)),
                        B.arrow(
                            pr.nat_lt(j, B.succ(n1)),
                            B.arrow(
                                not_f(B.idf(B.nat(), i, j)),
                                B.arrow(
                                    H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                    B.arrow(
                                        pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), B.fst(B.snd(C))),
                                        B.arrow(
                                            cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C),
                                            B.arrow(
                                                cc.computes(B.succ(n1), B.succ(s1), C, fn_par(B.succ(n1), neg)),
                                                B.pis(
                                                    [("bi", B.bool_t()), ("ci", B.bool_t()), ("bj", B.bool_t()), ("cj", B.bool_t())],
                                                    lambda bi, ci, bj, cj: B.arrow(
                                                        B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                                        B.arrow(B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)), step_ty(B.succ(n1), B.succ(s1))),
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
            [("n1", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat())],
            lambda n1, s1, neg, i, j: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    lambda hn3: B.lam(
                        "hi", pr.nat_lt(i, B.succ(n1)),
                        lambda hi: B.lam(
                            "hj", pr.nat_lt(j, B.succ(n1)),
                            lambda hj: B.lam(
                                "hij", not_f(B.idf(B.nat(), i, j)),
                                lambda hij: B.lam(
                                    "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                    lambda huv: B.lam(
                                        "how_ge", pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), B.fst(B.snd(C))),
                                        lambda how_ge: B.lam(
                                            "hb", cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C),
                                            lambda hb: B.lam(
                                                "hc", cc.computes(B.succ(n1), B.succ(s1), C, fn_par(B.succ(n1), neg)),
                                                lambda hc: B.lams(
                                                    [("bi", B.bool_t()), ("ci", B.bool_t()), ("bj", B.bool_t()), ("cj", B.bool_t())],
                                                    lambda bi, ci, bj, cj: B.lam(
                                                        "hrow", B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                                        lambda hrow: B.lam(
                                                            "hcol", B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)),
                                                            lambda hcol: (
                                                                lambda t_hn3, t_hi, t_hj, t_hij, t_huv, t_how, t_hb, t_hc, t_hrow, t_hcol: B.app(
                                                                    B.const(d_u2_on_genuine_core),
                                                                    pair_f(B.prod(B.nat(), B.nat()), B.prod(B.nat(), B.nat()), pair_f(B.nat(), B.nat(), n1, s1), pair_f(B.nat(), B.nat(), i, j)),
                                                                    pair_f(B.bool_t(), B.prod(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t())), neg, pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), bi, ci), pair_f(B.bool_t(), B.bool_t(), bj, cj))),
                                                                    C,
                                                                    pair_f(
                                                                        and_f(and_f(t_hn3, t_hi), and_f(and_f(t_hj, t_hij), and_f(t_huv, t_how))),
                                                                        and_f(and_f(t_hb, t_hc), and_f(t_hrow, t_hcol)),
                                                                        pair_f(and_f(t_hn3, t_hi), and_f(and_f(t_hj, t_hij), and_f(t_huv, t_how)), pair_f(t_hn3, t_hi, hn3, hi), pair_f(and_f(t_hj, t_hij), and_f(t_huv, t_how), pair_f(t_hj, t_hij, hj, hij), pair_f(t_huv, t_how, huv, how_ge))),
                                                                        pair_f(and_f(t_hb, t_hc), and_f(t_hrow, t_hcol), pair_f(t_hb, t_hc, hb, hc), pair_f(t_hrow, t_hcol, hrow, hcol)),
                                                                    ),
                                                                )
                                                            )(
                                                                pr.nat_le(B.nat_lit(3), B.succ(n1)),
                                                                pr.nat_lt(i, B.succ(n1)),
                                                                pr.nat_lt(j, B.succ(n1)),
                                                                not_f(B.idf(B.nat(), i, j)),
                                                                H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                                                pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), B.fst(B.snd(C))),
                                                                cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C),
                                                                cc.computes(B.succ(n1), B.succ(s1), C, fn_par(B.succ(n1), neg)),
                                                                B.pi("y", B.bool_t(), lambda y: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), bi, y), ci)),
                                                                B.pi("x", B.bool_t(), lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), x, bj), cj)),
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
            ),
        ),
    )

    d_u2_on_genuine = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat())],
            lambda n1, s1, neg, i, j: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    B.arrow(
                        pr.nat_lt(i, B.succ(n1)),
                        B.arrow(
                            pr.nat_lt(j, B.succ(n1)),
                            B.arrow(
                                not_f(B.idf(B.nat(), i, j)),
                                B.arrow(
                                    H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                    B.arrow(
                                        pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), B.fst(B.snd(C))),
                                        B.arrow(
                                            B.app(B.const(d_gen_ty), B.fst(B.app(B.fst(C), B.zero()))),
                                            B.arrow(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.succ(n1), B.succ(s1), C, fn_par(B.succ(n1), neg)), step_ty(B.succ(n1), B.succ(s1)))),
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
            [("n1", B.nat()), ("s1", B.nat()), ("neg", B.bool_t()), ("i", B.nat()), ("j", B.nat())],
            lambda n1, s1, neg, i, j: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    lambda hn3: B.lam(
                        "hi", pr.nat_lt(i, B.succ(n1)),
                        lambda hi: B.lam(
                            "hj", pr.nat_lt(j, B.succ(n1)),
                            lambda hj: B.lam(
                                "hij", not_f(B.idf(B.nat(), i, j)),
                                lambda hij: B.lam(
                                    "huv", H.g0_vars(B.app(B.fst(C), B.zero()), i, j),
                                    lambda huv: B.lam(
                                        "how_ge", pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), B.fst(B.snd(C))),
                                        lambda how_ge: B.lam(
                                            "pgen", B.app(B.const(d_gen_ty), B.fst(B.app(B.fst(C), B.zero()))),
                                            lambda pgen: B.lam(
                                                "hb", cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C),
                                                lambda hb: B.lam(
                                                    "hc", cc.computes(B.succ(n1), B.succ(s1), C, fn_par(B.succ(n1), neg)),
                                                    lambda hc: B.app(
                                                        B.const(d_elim_gen_ty), B.fst(B.app(B.fst(C), B.zero())), step_ty(B.succ(n1), B.succ(s1)),
                                                        B.app(B.const(d_u2_on_genuine_body), n1, s1, neg, i, j, C, hn3, hi, hj, hij, huv, how_ge, hb, hc),
                                                        pgen,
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

    # 11. Main step for `n = succ n1`, `s = succ s1`!
    d_u2_step_ss = sb.add_import_def(
        B.pis(
            [("n1", B.nat()), ("s1", B.nat()), ("neg", B.bool_t())],
            lambda n1, s1, neg: B.pi(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.arrow(
                    pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    B.arrow(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.succ(n1), B.succ(s1), C, fn_par(B.succ(n1), neg)), step_ty(B.succ(n1), B.succ(s1)))),
                ),
            ),
        ),
        B.lams(
            [("n1", B.nat()), ("s1", B.nat()), ("neg", B.bool_t())],
            lambda n1, s1, neg: B.lam(
                "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), B.succ(n1)),
                    lambda hn3: B.lam(
                        "hb", cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C),
                        lambda hb: B.lam(
                            "hc", cc.computes(B.succ(n1), B.succ(s1), C, fn_par(B.succ(n1), neg)),
                            lambda hc: (
                                lambda n: pr.or_elim(
                                    H.deg_c(B.app(B.fst(C), B.zero())),
                                    B.sigma("i", B.nat(), lambda i: B.sigma("j", B.nat(), lambda j: and_f(and_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), i, j)))), H.g0_vars(B.app(B.fst(C), B.zero()), i, j)))),
                                    step_ty(n, B.succ(s1)),
                                    B.lam("hdeg", H.deg_c(B.app(B.fst(C), B.zero())), lambda hdeg: B.app(B.const(d_u2_on_deg), n, s1, neg, C, hdeg, hb, hc)),
                                    B.lam(
                                        "pij", B.sigma("i", B.nat(), lambda i: B.sigma("j", B.nat(), lambda j: and_f(and_f(pr.nat_lt(i, n), and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), i, j)))), H.g0_vars(B.app(B.fst(C), B.zero()), i, j)))),
                                        lambda pij: (
                                            lambda i, j, hi, hj, hij, huv, op0: pr.or_elim(
                                                pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)), pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))), step_ty(n, B.succ(s1)),
                                                B.lam("how_lt", pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)), lambda how_lt: exfalso_f(step_ty(n, B.succ(s1)), B.app(B.const(d_par_refute_p0), n, neg, hn3, B.app(B.const(gt.d_out_lt_to_s0), n, B.succ(s1), fn_par(n, neg), C, pair_f(cc.computes(n, B.succ(s1), C, fn_par(n, neg)), pr.nat_lt(B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)), hc, how_lt))))),
                                                B.lam(
                                                    "how_ge", pr.nat_le(pr.add(B.nat_lit(2), n), B.fst(B.snd(C))),
                                                    lambda how_ge: pr.or_elim(
                                                        B.app(B.const(d_un_ty), op0), B.app(B.const(d_gen_ty), op0), step_ty(n, B.succ(s1)),
                                                        B.lam("hun", B.app(B.const(d_un_ty), op0), lambda hun: B.app(B.const(d_u2_on_unary), n, s1, neg, C, hun, hb, hc)),
                                                        B.lam("pgen", B.app(B.const(d_gen_ty), op0), lambda pgen: B.app(B.const(d_u2_on_genuine), n1, s1, neg, i, j, C, hn3, hi, hj, hij, huv, how_ge, pgen, hb, hc)),
                                                        B.app(B.const(d_u2_op_split), op0, B.app(hb, B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1))))),
                                                    ),
                                                ),
                                                B.app(B.const(ge.d_lt_or_ge), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)),
                                            )
                                        )(B.fst(pij), B.fst(B.snd(pij)), B.fst(B.fst(B.snd(B.snd(pij)))), B.fst(B.snd(B.fst(B.snd(B.snd(pij))))), B.snd(B.snd(B.fst(B.snd(B.snd(pij))))), B.snd(B.snd(B.snd(pij))), B.fst(B.app(B.fst(C), B.zero()))),
                                    ),
                                    B.app(B.const(gt.d_split_g0), n, s1, C),
                                )
                            )(B.succ(n1)),
                        ),
                    ),
                ),
            ),
        ),
    )

    # 12. Assemble final `d_hstep_u2_par : gk.hstep_ty(fam_par, basis_u2_d, 3, 1, 3, 3)`!
    hstep_ty = gk.hstep_ty(B.const(fam_par), B.const(cc.basis_u2_d), B.nat_lit(3), B.nat_lit(1), B.nat_lit(3), B.nat_lit(3))
    return sb.add_import_def(
        hstep_ty,
        B.lams(
            [("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
            lambda n, s, f: B.lam(
                "C", cc.circuit_ty(n, s),
                lambda C: B.lam(
                    "hn3", pr.nat_le(B.nat_lit(3), n),
                    lambda hn3: B.lam(
                        "hf", B.app(B.const(fam_par), n, f),
                        lambda hf: B.lam(
                            "hb", cc.in_basis(n, s, B.const(cc.basis_u2_d), C),
                            lambda hb: B.lam(
                                "hc", cc.computes(n, s, C, f),
                                lambda hc: (
                                    lambda neg, hf_eq: B.app(
                                        B.nat_rec(
                                            B.lam("nv", B.nat(), lambda nv: B.pi("sv", B.nat(), lambda sv: B.pi("Cv", cc.circuit_ty(nv, sv), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), nv), B.arrow(cc.in_basis(nv, sv, B.const(cc.basis_u2_d), Cv), B.arrow(cc.computes(nv, sv, Cv, fn_par(nv, neg)), step_ty(nv, sv))))))),
                                            B.lam("sv", B.nat(), lambda sv: B.lam("Cv", cc.circuit_ty(B.zero(), sv), lambda Cv: B.lam("h0", pr.nat_le(B.nat_lit(3), B.zero()), lambda h0: lam_const(cc.in_basis(B.zero(), sv, B.const(cc.basis_u2_d), Cv), lam_const(cc.computes(B.zero(), sv, Cv, fn_par(B.zero(), neg)), exfalso_f(step_ty(B.zero(), sv), B.app(B.const(pr.nat_not_succ_le_zero_d), B.nat_lit(2), h0))))))),
                                            B.lam(
                                                "n1", B.nat(),
                                                lambda n1: lam_const(
                                                    B.pi("sv", B.nat(), lambda sv: B.pi("Cv", cc.circuit_ty(n1, sv), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), n1), B.arrow(cc.in_basis(n1, sv, B.const(cc.basis_u2_d), Cv), B.arrow(cc.computes(n1, sv, Cv, fn_par(n1, neg)), step_ty(n1, sv)))))),
                                                    B.lam(
                                                        "sv", B.nat(),
                                                        lambda sv: B.nat_rec(
                                                            B.lam("s_i", B.nat(), lambda s_i: B.pi("Cv", cc.circuit_ty(B.succ(n1), s_i), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), B.succ(n1)), B.arrow(cc.in_basis(B.succ(n1), s_i, B.const(cc.basis_u2_d), Cv), B.arrow(cc.computes(B.succ(n1), s_i, Cv, fn_par(B.succ(n1), neg)), step_ty(B.succ(n1), s_i)))))),
                                                            B.lam("Cv", cc.circuit_ty(B.succ(n1), B.zero()), lambda Cv: B.lam("h3", pr.nat_le(B.nat_lit(3), B.succ(n1)), lambda h3: lam_const(cc.in_basis(B.succ(n1), B.zero(), B.const(cc.basis_u2_d), Cv), B.lam("hc0", cc.computes(B.succ(n1), B.zero(), Cv, fn_par(B.succ(n1), neg)), lambda hc0: exfalso_f(step_ty(B.succ(n1), B.zero()), B.app(B.const(d_par_refute_s0), B.succ(n1), neg, Cv, h3, hc0)))))),
                                                            B.lam("s1", B.nat(), lambda s1: lam_const(B.pi("Cv", cc.circuit_ty(B.succ(n1), s1), lambda Cv: B.arrow(pr.nat_le(B.nat_lit(3), B.succ(n1)), B.arrow(cc.in_basis(B.succ(n1), s1, B.const(cc.basis_u2_d), Cv), B.arrow(cc.computes(B.succ(n1), s1, Cv, fn_par(B.succ(n1), neg)), step_ty(B.succ(n1), s1))))), B.app(B.const(d_u2_step_ss), n1, s1, neg))),
                                                            sv,
                                                        ),
                                                    ),
                                                ),
                                            ),
                                            n,
                                        ),
                                        s, C, hn3, hb,
                                        B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(n, s, C, x), B.app(f, x), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x)), B.app(hc, x), B.app(hf_eq, x))),
                                    )
                                )(B.fst(hf), B.snd(hf)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
