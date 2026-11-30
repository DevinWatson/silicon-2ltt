"""Hunt A — Closed All-n U2 >= 3.20n - 3.40d (16*n <= 5*s + 17*d, 3276 q10) Proof & Slab Builder.

Pure-silicon zero-axiom (`axiom_mask = 0x0000`, `caps = 0`, `0` undischarged `hstep` premises,
`0` dead `WORD_SLICE_LIT`s) Module-A proof beating Wave 1 `U2 PARITY >= 3n - 3` (`3072 q10`)
by `+204 q10` on the hereditary 2-mixed Boolean family `IsH2Mixed d n f`:

    ∀ d n s f C, 2 <= d -> IsH2Mixed d n f -> InBasis U2 C -> Computes n s C f -> 16*n <= 5*s + 17*d

Proved via 1-variable-only induction on `n` with the amortized potential invariant:

    17*n <= 5*s + F_ge2(n, s, fst C) + 17*d

subtracting `F_ge2 <= n` at the top level.

ZERO FLOATS. ZERO FLOAT-STRINGS. Pure integer / Peano Nat / Bool silicon proof builder.
"""

from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Tuple

from units import builder_v3 as B
from units.builder_v3 import Expr, ImportHandle
from units.complexity.circuit_mod_a import (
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
from units.complexity.rung2_classical import (
    CircuitRewire,
    GateElimKernel,
    GateElimPrelude,
    GateElimTools,
)
from hunts.hunt_a_pvsnp.u2_3p2n import Fge2Core, H2MixedCore, U2ElimTools

HUNT_A_OUT_DIR = Path(r"E:\math-big-bang-v2\hunts\hunt_a")
TARGET_FN_H2MIXED_F4 = 9


class U2Elim3p2n:
    """Complete closed all-`n` `U2 >= 3.20n` (`16*n <= 5*s + 17*d`) gate-elimination engine."""

    def __init__(self, ut: U2ElimTools) -> None:
        self.ut = ut
        self.fg = ut.fg
        self.hm = ut.hm
        self.gt = ut.gt
        self.sb = ut.sb
        self.pr = ut.pr
        self.cc = ut.cc
        self.ge = ut.ge
        self.rw = ut.rw

        self.d_nondeg_gate_ty = self.sb.add_import_def(
            B.arrow(self.cc.gate_ty, B.sort_f(0)),
            B.lam(
                "g", self.cc.gate_ty,
                lambda g: and_f(
                    and_f(self.pr.nat_le(B.nat_lit(2), B.fst(B.snd(g))), self.pr.nat_le(B.nat_lit(2), B.snd(B.snd(g)))),
                    and_f(not_f(B.idf(B.nat(), B.fst(B.snd(g)), B.snd(B.snd(g)))), self.hm.u2_nondeg_ty(B.fst(g))),
                ),
            ),
        )
        self.nondeg_gate = lambda g: B.app(B.const(self.d_nondeg_gate_ty), g)
        self._init_core_helpers()
        self._init_prepasses()
        self._init_branches_1_2_3()
        self._init_branch_4()

    def p_u2_at_s(self, d: Expr, n: Expr, A: Expr, D: Expr, s: Expr) -> Expr:
        pr, cc, hm, fg = self.pr, self.cc, self.hm, self.fg
        return B.pi(
            "f", cc.boolfn_ty,
            lambda f: B.pi(
                "C", cc.circuit_ty(n, s),
                lambda C: B.arrow(
                    hm.is_h2mixed(d, n, f),
                    B.arrow(
                        cc.in_basis(n, s, B.const(cc.basis_u2_d), C),
                        B.arrow(
                            cc.computes(n, s, C, f),
                            pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(n, s, B.fst(C))), D)),
                        ),
                    ),
                ),
            ),
        )

    def all_nondeg(self, n: Expr, s: Expr, C: Expr) -> Expr:
        pr = self.pr
        return B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, s), self.nondeg_gate(B.app(B.fst(C), k))))

    def _init_core_helpers(self) -> None:
        sb, pr, cc, ge, rw, hm, fg, ut, gt = (
            self.sb, self.pr, self.cc, self.ge, self.rw, self.hm, self.fg, self.ut, self.gt
        )
        F, T = B.false_v(), B.true_v()

        # ------------------------------------------------------------------
        # 1. Full 3-stage curried `d_with_del_ckt_full` exposing `hev_all`
        #    (exact `rw.d_del_eval` at `s1` for EVERY wire `w < 2+n+succ s1`!)
        # ------------------------------------------------------------------
        hev_all_ty = lambda n, s1, k, rw_w, rn, C, g2: B.pi(
            "w", B.nat(),
            lambda w: B.arrow(
                pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, B.succ(s1)))),
                B.pi(
                    "x", cc.assign_ty,
                    lambda x: B.arrow(
                        B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)),
                        B.idf(
                            B.bool_t(),
                            B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, g2, x, s1), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, w)), B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, w))),
                            B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), w),
                        ),
                    ),
                ),
            ),
        )
        self.hev_all_ty = hev_all_ty

        del_full_cont_ty = lambda n, s1, k, rw_w, rn, C: B.pi(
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
                                B.arrow(hev_all_ty(n, s1, k, rw_w, rn, C, B.fst(C2)), R),
                            ),
                        ),
                    ),
                ),
                R,
            ),
        )
        d_del_eval_all_raw = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                        hev_all_ty(n, s1, k, rw_w, rn, C, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn)),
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
                            "w", B.nat(),
                            lambda w: B.lam(
                                "hw", pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, B.succ(s1)))),
                                lambda hw: B.lam(
                                    "x", cc.assign_ty,
                                    lambda x: B.lam(
                                        "heq", B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)),
                                        lambda heq: B.app(
                                            B.const(rw.d_del_eval_equiv),
                                            pair_f(B.prod(B.nat(), cc.assign_ty), B.prod(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))), pair_f(B.nat(), cc.assign_ty, n, x), pair_f(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), B.fst(C), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn)))),
                                            s1, w,
                                            pair_f(
                                                and_f(pr.nat_le(k, s1), B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C))),
                                                and_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, B.succ(s1)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)))),
                                                pair_f(pr.nat_le(k, s1), B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C)), B.fst(hh), B.fst(B.snd(B.snd(C)))),
                                                pair_f(pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k))), and_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, B.succ(s1)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))), B.snd(hh), pair_f(pr.nat_lt(w, pr.add(B.nat_lit(2), pr.add(n, B.succ(s1)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), hw, heq)),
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
        d_mk_del_full_parts = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "g2", rw.gates_ty,
                        lambda g2: B.pi(
                            "ow2", B.nat(),
                            lambda ow2: B.arrow(
                                B.app(B.const(cc.acyclic_d), n, s1, g2),
                                B.arrow(
                                    pr.nat_lt(ow2, pr.add(B.nat_lit(2), pr.add(n, s1))),
                                    B.arrow(
                                        fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, g2),
                                        B.arrow(
                                            B.idf(B.nat(), ow2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                            B.arrow(
                                                B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s1), B.app(B.const(cc.basis_u2_d), B.fst(B.app(g2, j))))),
                                                B.arrow(hev_all_ty(n, s1, k, rw_w, rn, C, g2), del_full_cont_ty(n, s1, k, rw_w, rn, C)),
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
                    lambda C: B.lam(
                        "g2", rw.gates_ty,
                        lambda g2: B.lam(
                            "ow2", B.nat(),
                            lambda ow2: B.lam(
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
                                                    "hev_all", hev_all_ty(n, s1, k, rw_w, rn, C, g2),
                                                    lambda hev_all: B.lam(
                                                        "R", B.sort_f(0),
                                                        lambda R: B.lam(
                                                            "cont",
                                                            B.pi("C2", cc.circuit_ty(n, s1), lambda C2: B.arrow(fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)), B.arrow(B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))), B.arrow(cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2), B.arrow(hev_all_ty(n, s1, k, rw_w, rn, C, B.fst(C2)), R))))),
                                                            lambda cont: B.app(
                                                                cont,
                                                                B.pair(cc.circuit_ty(n, s1), g2, B.pair(B.sigma("ow", B.nat(), lambda ow: and_f(B.app(B.const(cc.acyclic_d), n, s1, g2), pr.nat_lt(ow, pr.add(B.nat_lit(2), pr.add(n, s1))))), ow2, pair_f(B.app(B.const(cc.acyclic_d), n, s1, g2), pr.nat_lt(ow2, pr.add(B.nat_lit(2), pr.add(n, s1))), hacyc2, hout2))),
                                                                dws, how2, hu2_2, hev_all,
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
        d_with_del_full_s1 = sb.add_import_def(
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
                                    B.arrow(hev_all_ty(n, s1, k, rw_w, rn, C, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn)), del_full_cont_ty(n, s1, k, rw_w, rn, C)),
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
                                B.const(d_mk_del_full_parts), n, s1, k, rw_w, rn, C, dg, ow_new,
                                B.app(B.const(rw.d_del_acyclic), del_ctx, pair_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C)), pr.nat_lt(rw_w, tw), B.fst(B.snd(B.snd(C))), B.snd(hh))),
                                B.app(B.const(rw.d_remap_lt), tw, rw_w, rn, lim, B.fst(B.snd(C)), htw_le, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), tw, lim, B.snd(hh), htw_le), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(B.fst(B.snd(C)), u)), pr.add(B.nat_lit(2), pr.add(n, B.succ(s1))), B.succ(lim), hlim_eq, B.snd(B.snd(B.snd(C))))),
                            )
                        )(
                            pr.add(B.nat_lit(2), pr.add(n, k)), pr.add(B.nat_lit(2), pr.add(n, s1)),
                            B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn),
                            B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))),
                            B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, k), pr.add(n, s1), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, k, s1, B.app(B.const(pr.nat_le_refl_d), n), B.fst(hh))),
                            B.app(B.const(ut.d_add_succ_r_2), n, s1),
                            pair_f(B.prod(B.nat(), B.nat()), B.prod(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))), pair_f(B.nat(), B.nat(), n, s1), pair_f(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), B.fst(C), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn)))),
                        ),
                    ),
                ),
            ),
        )
        d_with_del_full_s2 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "hh", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                        lambda hh: B.arrow(
                            B.pi("j", B.nat(), lambda j: B.arrow(pr.nat_lt(j, s1), B.app(B.const(cc.basis_u2_d), B.fst(B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn, j))))),
                            B.arrow(hev_all_ty(n, s1, k, rw_w, rn, C, B.app(B.const(rw.d_del_gates), n, B.fst(C), k, rw_w, rn)), del_full_cont_ty(n, s1, k, rw_w, rn, C)),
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
                            B.const(d_with_del_full_s1), n, s1, k, rw_w, rn, C, hh,
                            B.app(B.const(ut.d_mk_del_wire_spec), n, s1, B.fst(C), k, rw_w, rn, pair_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), B.fst(C)), pr.nat_le(k, s1), B.fst(B.snd(B.snd(C))), B.fst(hh))),
                            B.refl_f(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                        ),
                    ),
                ),
            ),
        )
        self.d_with_del_ckt_full = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, rw_w, rn: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "hh", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                        lambda hh: B.arrow(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), del_full_cont_ty(n, s1, k, rw_w, rn, C)),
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
                                B.const(d_with_del_full_s2), n, s1, k, rw_w, rn, C, hh,
                                B.app(B.const(rw.d_del_u2), pair_f(B.prod(B.nat(), B.nat()), B.prod(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t()))), pair_f(B.nat(), B.nat(), n, s1), pair_f(rw.gates_ty, B.prod(B.nat(), B.prod(B.nat(), B.bool_t())), B.fst(C), pair_f(B.nat(), B.prod(B.nat(), B.bool_t()), k, pair_f(B.nat(), B.bool_t(), rw_w, rn)))), hu2),
                                B.app(B.const(d_del_eval_all_raw), n, s1, k, rw_w, rn, C, hh),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Extract `Computes n s1 C2 (xor_fn out_neg f)` from `hev_all` + `how2` + `heq_k` + `Computes n (succ s1) C f`!
        self.d_comp_of_hev_all = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda n, s1, k, rw_w, rn, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "C2", cc.circuit_ty(n, s1),
                        lambda C2: B.arrow(
                            B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                            B.arrow(
                                cc.computes(n, B.succ(s1), C, f),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    B.arrow(
                                        hev_all_ty(n, s1, k, rw_w, rn, C, B.fst(C2)),
                                        cc.computes(n, s1, C2, ut.xor_fn(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), f)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda n, s1, k, rw_w, rn, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "C2", cc.circuit_ty(n, s1),
                        lambda C2: B.lam(
                            "how2", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                            lambda how2: B.lam(
                                "hcomp", cc.computes(n, B.succ(s1), C, f),
                                lambda hcomp: B.lam(
                                    "heq_k", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    lambda heq_k: B.lam(
                                        "hev_all", hev_all_ty(n, s1, k, rw_w, rn, C, B.fst(C2)),
                                        lambda hev_all: (
                                            lambda ow_p: B.lam(
                                                "x", cc.assign_ty,
                                                lambda x: pr.trans(
                                                    B.bool_t(),
                                                    cc.eval_circuit(n, s1, C2, x),
                                                    bool_xor(B.snd(ow_p), cc.eval_circuit(n, B.succ(s1), C, x)),
                                                    bool_xor(B.snd(ow_p), B.app(f, x)),
                                                    pr.trans(
                                                        B.bool_t(),
                                                        B.app(B.const(cc.eval_table_d), n, B.fst(C2), x, s1, B.fst(B.snd(C2))),
                                                        B.app(B.const(cc.eval_table_d), n, B.fst(C2), x, s1, B.fst(ow_p)),
                                                        bool_xor(B.snd(ow_p), cc.eval_circuit(n, B.succ(s1), C, x)),
                                                        pr.cong(B.nat(), B.bool_t(), B.lam("w", B.nat(), lambda w: B.app(B.const(cc.eval_table_d), n, B.fst(C2), x, s1, w)), B.fst(B.snd(C2)), B.fst(ow_p), how2),
                                                        B.app(B.const(gt.d_eval_wn_to_xor), B.app(B.const(cc.eval_table_d), n, B.fst(C2), x, s1), B.fst(ow_p), B.snd(ow_p), cc.eval_circuit(n, B.succ(s1), C, x), B.app(hev_all, B.fst(B.snd(C)), B.snd(B.snd(B.snd(C))), x, B.app(heq_k, x))),
                                                    ),
                                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(B.snd(ow_p), u)), cc.eval_circuit(n, B.succ(s1), C, x), B.app(f, x), B.app(hcomp, x)),
                                                ),
                                            )
                                        )(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # Transfer ANY gate equivalence `eval_table C x (succ m_old) (2+n+m_old) = d_eval_wn (eval_table C x m_old) rw_m rn_m`
        # across ANY gate deletion `k != m_old` via `hev_all` + `rw.d_eval_table_mono`!
        self.d_transfer_gate_eq = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("m_old", B.nat()), ("m_new", B.nat()), ("rw_m", B.nat()), ("rn_m", B.bool_t())],
                lambda n, s1, k, rw_w, rn, m_old, m_new, rw_m, rn_m: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.pi(
                        "g2", rw.gates_ty,
                        lambda g2: B.arrow(
                            and_f(
                                and_f(pr.nat_lt(m_old, B.succ(s1)), pr.nat_lt(m_new, s1)),
                                and_f(pr.nat_lt(rw_m, pr.add(B.nat_lit(2), pr.add(n, m_old))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, rw_m)), pr.add(B.nat_lit(2), pr.add(n, m_new)))),
                            ),
                            B.arrow(
                                B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, pr.add(B.nat_lit(2), pr.add(n, m_old))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n, m_new)), F)),
                                B.arrow(
                                    hev_all_ty(n, s1, k, rw_w, rn, C, g2),
                                    B.arrow(
                                        and_f(
                                            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(m_old), pr.add(B.nat_lit(2), pr.add(n, m_old))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, m_old), rw_m, rn_m))),
                                        ),
                                        B.pi(
                                            "x", cc.assign_ty,
                                            lambda x: B.idf(
                                                B.bool_t(),
                                                B.app(B.const(cc.eval_table_d), n, g2, x, B.succ(m_new), pr.add(B.nat_lit(2), pr.add(n, m_new))),
                                                B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, g2, x, m_new), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, rw_m)), bool_xor(rn_m, B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, rw_m)))),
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
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("m_old", B.nat()), ("m_new", B.nat()), ("rw_m", B.nat()), ("rn_m", B.bool_t())],
                lambda n, s1, k, rw_w, rn, m_old, m_new, rw_m, rn_m: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "g2", rw.gates_ty,
                        lambda g2: B.lam(
                            "hb", and_f(and_f(pr.nat_lt(m_old, B.succ(s1)), pr.nat_lt(m_new, s1)), and_f(pr.nat_lt(rw_m, pr.add(B.nat_lit(2), pr.add(n, m_old))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, rw_m)), pr.add(B.nat_lit(2), pr.add(n, m_new))))),
                            lambda hb: B.lam(
                                "hrm_m", B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, pr.add(B.nat_lit(2), pr.add(n, m_old))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n, m_new)), F)),
                                lambda hrm_m: B.lam(
                                    "hev_all", hev_all_ty(n, s1, k, rw_w, rn, C, g2),
                                    lambda hev_all: B.lam(
                                        "heqs", and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(m_old), pr.add(B.nat_lit(2), pr.add(n, m_old))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, m_old), rw_m, rn_m)))),
                                        lambda heqs: (
                                            lambda wm_o, wm_n, rm_p, hmo_lt, hmn_lt, hrwm_lt, hrwm2_lt: (
                                                lambda rw_m2, fl_m: B.lam(
                                                    "x", cc.assign_ty,
                                                    lambda x: (
                                                        lambda ctx1, ctx2, hm_old_lt_lim, hrwm_lt_lim: (
                                                            lambda h_c2_m, h_c1_m, h_c1_rw, h_c2_rw, h_ev_m, h_ev_rw: pr.trans(
                                                                B.bool_t(),
                                                                B.app(B.const(cc.eval_table_d), n, g2, x, B.succ(m_new), wm_n),
                                                                B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), wm_o),
                                                                B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, g2, x, m_new), rw_m2, bool_xor(rn_m, fl_m)),
                                                                pr.trans(
                                                                    B.bool_t(),
                                                                    B.app(B.const(cc.eval_table_d), n, g2, x, B.succ(m_new), wm_n),
                                                                    B.app(B.const(cc.eval_table_d), n, g2, x, s1, wm_n),
                                                                    B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), wm_o),
                                                                    pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), n, g2, x, s1, wm_n), B.app(B.const(cc.eval_table_d), n, g2, x, B.succ(m_new), wm_n), h_c2_m),
                                                                    pr.trans(
                                                                        B.bool_t(),
                                                                        B.app(B.const(cc.eval_table_d), n, g2, x, s1, wm_n),
                                                                        B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, g2, x, s1), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, wm_o)), B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, wm_o))),
                                                                        B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), wm_o),
                                                                        pr.cong(B.prod(B.nat(), B.bool_t()), B.bool_t(), B.lam("p", B.prod(B.nat(), B.bool_t()), lambda p: B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, g2, x, s1), B.fst(p), B.snd(p))), pair_f(B.nat(), B.bool_t(), wm_n, F), B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, wm_o), pr.sym(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, wm_o), pair_f(B.nat(), B.bool_t(), wm_n, F), hrm_m)),
                                                                        h_ev_m,
                                                                    ),
                                                                ),
                                                                pr.trans(
                                                                    B.bool_t(),
                                                                    B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), wm_o),
                                                                    B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1)), rw_m, rn_m),
                                                                    B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, g2, x, m_new), rw_m2, bool_xor(rn_m, fl_m)),
                                                                    pr.trans(
                                                                        B.bool_t(),
                                                                        B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), wm_o),
                                                                        B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(m_old), wm_o),
                                                                        B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1)), rw_m, rn_m),
                                                                        h_c1_m,
                                                                        pr.trans(
                                                                            B.bool_t(),
                                                                            B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(m_old), wm_o),
                                                                            B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, m_old), rw_m, rn_m),
                                                                            B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1)), rw_m, rn_m),
                                                                            B.app(B.snd(heqs), x),
                                                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(rn_m, u)), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, m_old, rw_m), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), rw_m), pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), rw_m), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, m_old, rw_m), h_c1_rw)),
                                                                        ),
                                                                    ),
                                                                    pr.trans(
                                                                        B.bool_t(),
                                                                        bool_xor(rn_m, B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), rw_m)),
                                                                        bool_xor(rn_m, bool_xor(fl_m, B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2))),
                                                                        bool_xor(bool_xor(rn_m, fl_m), B.app(B.const(cc.eval_table_d), n, g2, x, m_new, rw_m2)),
                                                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(rn_m, u)), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), rw_m), bool_xor(fl_m, B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2)), pr.sym(B.bool_t(), bool_xor(fl_m, B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2)), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(s1), rw_m), h_ev_rw)),
                                                                        pr.trans(
                                                                            B.bool_t(),
                                                                            bool_xor(rn_m, bool_xor(fl_m, B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2))),
                                                                            bool_xor(bool_xor(rn_m, fl_m), B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2)),
                                                                            bool_xor(bool_xor(rn_m, fl_m), B.app(B.const(cc.eval_table_d), n, g2, x, m_new, rw_m2)),
                                                                            B.bool_rec(
                                                                                B.lam("a", B.bool_t(), lambda a: B.idf(B.bool_t(), bool_xor(a, bool_xor(fl_m, B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2))), bool_xor(bool_xor(a, fl_m), B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2)))),
                                                                                B.refl_f(B.bool_t(), bool_xor(fl_m, B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2))),
                                                                                B.bool_rec(
                                                                                    B.lam("b", B.bool_t(), lambda b: B.idf(B.bool_t(), bool_not(bool_xor(b, B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2))), bool_xor(bool_not(b), B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2)))),
                                                                                    B.refl_f(B.bool_t(), bool_not(B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2))),
                                                                                    B.bool_rec(B.lam("c", B.bool_t(), lambda c: B.idf(B.bool_t(), bool_not(bool_not(c)), c)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), T), B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2)),
                                                                                    fl_m,
                                                                                ),
                                                                                rn_m,
                                                                            ),
                                                                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(bool_xor(rn_m, fl_m), u)), B.app(B.const(cc.eval_table_d), n, g2, x, s1, rw_m2), B.app(B.const(cc.eval_table_d), n, g2, x, m_new, rw_m2), h_c2_rw),
                                                                        ),
                                                                    ),
                                                                ),
                                                            )
                                                        )(
                                                            B.app(B.const(rw.d_eval_table_mono), ctx2, B.succ(m_new), s1, wm_n, hmn_lt, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(wm_n, u)), B.succ(wm_n), pr.add(B.nat_lit(2), pr.add(n, B.succ(m_new))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(m_new))), B.succ(wm_n), B.app(B.const(ut.d_add_succ_r_2), n, m_new)), B.app(B.const(pr.nat_le_refl_d), B.succ(wm_n)))),
                                                            B.app(B.const(rw.d_eval_table_mono), ctx1, B.succ(m_old), B.succ(s1), wm_o, hmo_lt, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(wm_o, u)), B.succ(wm_o), pr.add(B.nat_lit(2), pr.add(n, B.succ(m_old))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(m_old))), B.succ(wm_o), B.app(B.const(ut.d_add_succ_r_2), n, m_old)), B.app(B.const(pr.nat_le_refl_d), B.succ(wm_o)))),
                                                            B.app(B.const(rw.d_eval_table_mono), ctx1, m_old, B.succ(s1), rw_m, B.app(B.const(pr.nat_le_trans_d), m_old, B.succ(m_old), B.succ(s1), B.app(B.const(rw.d_le_succ_self), m_old), hmo_lt), hrwm_lt),
                                                            B.app(B.const(rw.d_eval_table_mono), ctx2, m_new, s1, rw_m2, B.app(B.const(pr.nat_le_trans_d), m_new, B.succ(m_new), s1, B.app(B.const(rw.d_le_succ_self), m_new), hmn_lt), hrwm2_lt),
                                                            B.app(hev_all, wm_o, hm_old_lt_lim, x, B.app(B.fst(heqs), x)),
                                                            B.app(hev_all, rw_m, hrwm_lt_lim, x, B.app(B.fst(heqs), x)),
                                                        )
                                                    )(
                                                            pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), x)),
                                                            pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, g2, x)),
                                                            pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(B.nat_lit(2), pr.add(n, B.succ(s1))))), pr.add(B.nat_lit(2), pr.add(n, B.succ(m_old))), B.succ(wm_o), B.app(B.const(ut.d_add_succ_r_2), n, m_old), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, B.succ(m_old)), pr.add(n, B.succ(s1)), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, B.succ(m_old), B.succ(s1), B.app(B.const(pr.nat_le_refl_d), n), hmo_lt))),
                                                            B.app(B.const(pr.nat_le_trans_d), B.succ(rw_m), wm_o, pr.add(B.nat_lit(2), pr.add(n, B.succ(s1))), hrwm_lt, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, m_old), pr.add(n, B.succ(s1)), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, m_old, B.succ(s1), B.app(B.const(pr.nat_le_refl_d), n), B.app(B.const(pr.nat_le_trans_d), m_old, B.succ(m_old), B.succ(s1), B.app(B.const(rw.d_le_succ_self), m_old), hmo_lt)))),
                                                        ),
                                                )
                                            )(B.fst(rm_p), B.snd(rm_p))
                                        )(
                                            pr.add(B.nat_lit(2), pr.add(n, m_old)),
                                            pr.add(B.nat_lit(2), pr.add(n, m_new)),
                                            B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, rw_m),
                                            B.fst(B.fst(hb)), B.snd(B.fst(hb)), B.fst(B.snd(hb)), B.snd(B.snd(hb)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # ------------------------------------------------------------------
        # 2. Pure-BVAR Arithmetic Helpers (ZERO `mul 17` inside branches!)
        # ------------------------------------------------------------------
        self.d_ihs_arith = sb.add_import_def(
            B.pis(
                [("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("F1", B.nat()), ("F2", B.nat())],
                lambda A17, D, s1, F1, F2: B.arrow(
                    and_f(pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), D)), pr.nat_le(F2, pr.add(F1, B.nat_lit(1)))),
                    pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), F1), D)),
                ),
            ),
            B.lams(
                [("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("F1", B.nat()), ("F2", B.nat())],
                lambda A17, D, s1, F1, F2: B.lam(
                    "hh", and_f(pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), D)), pr.nat_le(F2, pr.add(F1, B.nat_lit(1)))),
                    lambda hh: B.app(
                        B.const(pr.nat_le_trans_d), A17, pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), D), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), F1), D),
                        B.fst(hh),
                        B.app(
                            B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), s1), F2), pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), F1), D, D,
                            B.app(
                                B.const(pr.nat_le_trans_d), pr.add(pr.mul(B.nat_lit(5), s1), F2), pr.add(pr.mul(B.nat_lit(5), s1), pr.add(F1, B.nat_lit(1))), pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), F1),
                                B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), s1), pr.mul(B.nat_lit(5), s1), F2, pr.add(F1, B.nat_lit(1)), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), s1)), B.snd(hh)),
                                pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.mul(B.nat_lit(5), s1), pr.add(F1, B.nat_lit(1))), pr.add(u, F1))),
                                    pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), pr.mul(B.nat_lit(5), B.succ(s1)),
                                    pr.sym(B.nat(), pr.mul(B.nat_lit(5), B.succ(s1)), pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), B.app(B.const(ut.d_mul5_succ), s1)),
                                    pr.transport(
                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), F1))),
                                        pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(1)), F1), pr.add(pr.mul(B.nat_lit(5), s1), pr.add(F1, B.nat_lit(1))),
                                        pr.trans(B.nat(), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(1)), F1), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F1), B.nat_lit(1)), pr.add(pr.mul(B.nat_lit(5), s1), pr.add(F1, B.nat_lit(1))), B.app(B.const(fg.d_add_rswap), pr.mul(B.nat_lit(5), s1), B.nat_lit(1), F1), B.app(B.const(pr.nat_add_assoc), pr.mul(B.nat_lit(5), s1), F1, B.nat_lit(1))),
                                        B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(1)), pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), F1, F1, B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), s1), pr.mul(B.nat_lit(5), s1), B.nat_lit(1), B.nat_lit(5), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), s1)), pr.nat_le_const(1, 5)), B.app(B.const(pr.nat_le_refl_d), F1)),
                                    ),
                                ),
                            ),
                            B.app(B.const(pr.nat_le_refl_d), D),
                        ),
                    ),
                ),
            ),
        )

        # `d_drain3_arith`: `A + 4*K <= 5*s1 + F2 + D /\ 3 <= K /\ F2 + 1 <= F1 -> A + 17 <= 5*(succ s1) + F1 + D`
        self.d_drain3_arith = sb.add_import_def(
            B.pis(
                [("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("K", B.nat()), ("F1", B.nat()), ("F2", B.nat())],
                lambda A, D, s1, K, F1, F2: B.arrow(
                    and_f(pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), K)), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), D)), and_f(pr.nat_le(B.nat_lit(3), K), pr.nat_le(pr.add(F2, B.nat_lit(1)), F1))),
                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), F1), D)),
                ),
            ),
            B.lams(
                [("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("K", B.nat()), ("F1", B.nat()), ("F2", B.nat())],
                lambda A, D, s1, K, F1, F2: B.lam(
                    "hh", and_f(pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), K)), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), D)), and_f(pr.nat_le(B.nat_lit(3), K), pr.nat_le(pr.add(F2, B.nat_lit(1)), F1))),
                    lambda hh: B.app(
                        B.const(pr.nat_le_trans_d), pr.add(A, B.nat_lit(17)), pr.add(pr.add(A, pr.mul(B.nat_lit(4), K)), B.nat_lit(6)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), F1), D),
                        B.app(
                            B.const(pr.nat_le_trans_d), pr.add(A, B.nat_lit(17)), pr.add(pr.add(A, B.nat_lit(12)), B.nat_lit(6)), pr.add(pr.add(A, pr.mul(B.nat_lit(4), K)), B.nat_lit(6)),
                            pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(A, B.nat_lit(17)), u)), pr.add(A, B.nat_lit(18)), pr.add(pr.add(A, B.nat_lit(12)), B.nat_lit(6)), pr.sym(B.nat(), pr.add(pr.add(A, B.nat_lit(12)), B.nat_lit(6)), pr.add(A, B.nat_lit(18)), B.app(B.const(pr.nat_add_assoc), A, B.nat_lit(12), B.nat_lit(6))), B.app(B.const(pr.nat_le_mono_add_d), A, A, B.nat_lit(17), B.nat_lit(18), B.app(B.const(pr.nat_le_refl_d), A), pr.nat_le_const(17, 18))),
                            B.app(B.const(pr.nat_le_mono_add_d), pr.add(A, B.nat_lit(12)), pr.add(A, pr.mul(B.nat_lit(4), K)), B.nat_lit(6), B.nat_lit(6), B.app(B.const(pr.nat_le_mono_add_d), A, A, B.nat_lit(12), pr.mul(B.nat_lit(4), K), B.app(B.const(pr.nat_le_refl_d), A), B.app(B.const(ut.d_mul4_mono), B.nat_lit(3), K, B.fst(B.snd(hh)))), pr.nat_le_const(6, 6)),
                        ),
                        B.app(
                            B.const(pr.nat_le_trans_d), pr.add(pr.add(A, pr.mul(B.nat_lit(4), K)), B.nat_lit(6)), pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), D), B.nat_lit(6)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), F1), D),
                            B.app(B.const(pr.nat_le_mono_add_d), pr.add(A, pr.mul(B.nat_lit(4), K)), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), D), B.nat_lit(6), B.nat_lit(6), B.fst(hh), pr.nat_le_const(6, 6)),
                            pr.transport(
                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), F1), D))),
                                pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), pr.add(F2, B.nat_lit(1))), D),
                                pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), D), B.nat_lit(6)),
                                pr.trans(
                                    B.nat(),
                                    pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), pr.add(F2, B.nat_lit(1))), D),
                                    pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), B.nat_lit(6)), D),
                                    pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), D), B.nat_lit(6)),
                                    pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, D)), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), pr.add(F2, B.nat_lit(1))), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), B.nat_lit(6)), pr.trans(B.nat(), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)), pr.add(F2, B.nat_lit(1))), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), pr.add(B.nat_lit(5), B.nat_lit(1))), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), B.nat_lit(6)), B.app(B.const(fg.d_add4_swap), pr.mul(B.nat_lit(5), s1), B.nat_lit(5), F2, B.nat_lit(1)), B.refl_f(B.nat(), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), F2), B.nat_lit(6))))),
                                    B.app(B.const(fg.d_add_rswap), pr.add(pr.mul(B.nat_lit(5), s1), F2), B.nat_lit(6), D),
                                ),
                                pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.add(u, pr.add(F2, B.nat_lit(1))), D), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), F1), D))),
                                    pr.mul(B.nat_lit(5), B.succ(s1)), pr.add(pr.mul(B.nat_lit(5), s1), B.nat_lit(5)),
                                    B.app(B.const(ut.d_mul5_succ), s1),
                                    B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), pr.add(F2, B.nat_lit(1))), pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), F1), D, D, B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), B.succ(s1)), pr.mul(B.nat_lit(5), B.succ(s1)), pr.add(F2, B.nat_lit(1)), F1, B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), B.succ(s1))), B.snd(B.snd(hh))), B.app(B.const(pr.nat_le_refl_d), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # `d_drain2_del2_arith`: `A + 4*K <= 5*s2 + F3 + D /\ 2 <= K /\ F3 <= F1 -> A + 17 <= 5*(succ(succ s2)) + F1 + D`
        self.d_drain2_del2_arith = sb.add_import_def(
            B.pis(
                [("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("K", B.nat()), ("F1", B.nat()), ("F3", B.nat())],
                lambda A, D, s2, K, F1, F3: B.arrow(
                    and_f(pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), K)), pr.add(pr.add(pr.mul(B.nat_lit(5), s2), F3), D)), and_f(pr.nat_le(B.nat_lit(2), K), pr.nat_le(F3, F1))),
                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), F1), D)),
                ),
            ),
            B.lams(
                [("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("K", B.nat()), ("F1", B.nat()), ("F3", B.nat())],
                lambda A, D, s2, K, F1, F3: B.lam(
                    "hh", and_f(pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), K)), pr.add(pr.add(pr.mul(B.nat_lit(5), s2), F3), D)), and_f(pr.nat_le(B.nat_lit(2), K), pr.nat_le(F3, F1))),
                    lambda hh: (
                        lambda h5ss: B.app(
                            B.const(pr.nat_le_trans_d), pr.add(A, B.nat_lit(17)), pr.add(pr.add(A, pr.mul(B.nat_lit(4), K)), B.nat_lit(10)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), F1), D),
                            B.app(
                                B.const(pr.nat_le_trans_d), pr.add(A, B.nat_lit(17)), pr.add(pr.add(A, B.nat_lit(8)), B.nat_lit(10)), pr.add(pr.add(A, pr.mul(B.nat_lit(4), K)), B.nat_lit(10)),
                                pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(A, B.nat_lit(17)), u)), pr.add(A, B.nat_lit(18)), pr.add(pr.add(A, B.nat_lit(8)), B.nat_lit(10)), pr.sym(B.nat(), pr.add(pr.add(A, B.nat_lit(8)), B.nat_lit(10)), pr.add(A, B.nat_lit(18)), B.app(B.const(pr.nat_add_assoc), A, B.nat_lit(8), B.nat_lit(10))), B.app(B.const(pr.nat_le_mono_add_d), A, A, B.nat_lit(17), B.nat_lit(18), B.app(B.const(pr.nat_le_refl_d), A), pr.nat_le_const(17, 18))),
                                B.app(B.const(pr.nat_le_mono_add_d), pr.add(A, B.nat_lit(8)), pr.add(A, pr.mul(B.nat_lit(4), K)), B.nat_lit(10), B.nat_lit(10), B.app(B.const(pr.nat_le_mono_add_d), A, A, B.nat_lit(8), pr.mul(B.nat_lit(4), K), B.app(B.const(pr.nat_le_refl_d), A), B.app(B.const(ut.d_mul4_mono), B.nat_lit(2), K, B.fst(B.snd(hh)))), pr.nat_le_const(10, 10)),
                            ),
                            B.app(
                                B.const(pr.nat_le_trans_d), pr.add(pr.add(A, pr.mul(B.nat_lit(4), K)), B.nat_lit(10)), pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s2), F3), D), B.nat_lit(10)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), F1), D),
                                B.app(B.const(pr.nat_le_mono_add_d), pr.add(A, pr.mul(B.nat_lit(4), K)), pr.add(pr.add(pr.mul(B.nat_lit(5), s2), F3), D), B.nat_lit(10), B.nat_lit(10), B.fst(hh), pr.nat_le_const(10, 10)),
                                pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), F1), D))),
                                    pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s2), B.nat_lit(10)), F3), D),
                                    pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s2), F3), D), B.nat_lit(10)),
                                    pr.trans(B.nat(), pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s2), B.nat_lit(10)), F3), D), pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s2), F3), B.nat_lit(10)), D), pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s2), F3), D), B.nat_lit(10)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, D)), pr.add(pr.add(pr.mul(B.nat_lit(5), s2), B.nat_lit(10)), F3), pr.add(pr.add(pr.mul(B.nat_lit(5), s2), F3), B.nat_lit(10)), B.app(B.const(fg.d_add_rswap), pr.mul(B.nat_lit(5), s2), B.nat_lit(10), F3)), B.app(B.const(fg.d_add_rswap), pr.add(pr.mul(B.nat_lit(5), s2), F3), B.nat_lit(10), D)),
                                    pr.transport(
                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.add(u, F3), D), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), F1), D))),
                                        pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), pr.add(pr.mul(B.nat_lit(5), s2), B.nat_lit(10)),
                                        h5ss,
                                        B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), F3), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), F1), D, D, B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), F3, F1, B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), B.succ(B.succ(s2)))), B.snd(B.snd(hh))), B.app(B.const(pr.nat_le_refl_d), D)),
                                    ),
                                ),
                            ),
                        )
                    )(pr.trans(B.nat(), pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), pr.add(pr.mul(B.nat_lit(5), B.succ(s2)), B.nat_lit(5)), pr.add(pr.mul(B.nat_lit(5), s2), B.nat_lit(10)), B.app(B.const(ut.d_mul5_succ), B.succ(s2)), pr.trans(B.nat(), pr.add(pr.mul(B.nat_lit(5), B.succ(s2)), B.nat_lit(5)), pr.add(pr.add(pr.mul(B.nat_lit(5), s2), B.nat_lit(5)), B.nat_lit(5)), pr.add(pr.mul(B.nat_lit(5), s2), B.nat_lit(10)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, B.nat_lit(5))), pr.mul(B.nat_lit(5), B.succ(s2)), pr.add(pr.mul(B.nat_lit(5), s2), B.nat_lit(5)), B.app(B.const(ut.d_mul5_succ), s2)), B.app(B.const(pr.nat_add_assoc), pr.mul(B.nat_lit(5), s2), B.nat_lit(5), B.nat_lit(5))))),
                ),
            ),
        )

        # `d_del3_drop2_arith`: `A <= 5*s3 + F4 + D /\ F4 + 2 <= F1 -> A + 17 <= 5*(succ(succ(succ s3))) + F1 + D`
        self.d_del3_drop2_arith = sb.add_import_def(
            B.pis(
                [("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("F1", B.nat()), ("F4", B.nat())],
                lambda A, D, s3, F1, F4: B.arrow(
                    and_f(pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), F4), D)), pr.nat_le(pr.add(F4, B.nat_lit(2)), F1)),
                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), F1), D)),
                ),
            ),
            B.lams(
                [("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("F1", B.nat()), ("F4", B.nat())],
                lambda A, D, s3, F1, F4: B.lam(
                    "hh", and_f(pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), F4), D)), pr.nat_le(pr.add(F4, B.nat_lit(2)), F1)),
                    lambda hh: (
                        lambda h5sss: B.app(
                            B.const(pr.nat_le_trans_d), pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s3), F4), D), B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), F1), D),
                            B.app(B.const(pr.nat_le_mono_add_d), A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), F4), D), B.nat_lit(17), B.nat_lit(17), B.fst(hh), pr.nat_le_const(17, 17)),
                            pr.transport(
                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), F1), D))),
                                pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s3), B.nat_lit(15)), pr.add(F4, B.nat_lit(2))), D),
                                pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s3), F4), D), B.nat_lit(17)),
                                pr.trans(B.nat(), pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s3), B.nat_lit(15)), pr.add(F4, B.nat_lit(2))), D), pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s3), F4), B.nat_lit(17)), D), pr.add(pr.add(pr.add(pr.mul(B.nat_lit(5), s3), F4), D), B.nat_lit(17)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, D)), pr.add(pr.add(pr.mul(B.nat_lit(5), s3), B.nat_lit(15)), pr.add(F4, B.nat_lit(2))), pr.add(pr.add(pr.mul(B.nat_lit(5), s3), F4), B.nat_lit(17)), B.app(B.const(fg.d_add4_swap), pr.mul(B.nat_lit(5), s3), B.nat_lit(15), F4, B.nat_lit(2))), B.app(B.const(fg.d_add_rswap), pr.add(pr.mul(B.nat_lit(5), s3), F4), B.nat_lit(17), D)),
                                pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.add(u, pr.add(F4, B.nat_lit(2))), D), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), F1), D))),
                                    pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.add(pr.mul(B.nat_lit(5), s3), B.nat_lit(15)),
                                    h5sss,
                                    B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.add(F4, B.nat_lit(2))), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), F1), D, D, B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.add(F4, B.nat_lit(2)), F1, B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3))))), B.snd(hh)), B.app(B.const(pr.nat_le_refl_d), D)),
                                ),
                            ),
                        )
                    )(pr.trans(B.nat(), pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s3))), B.nat_lit(5)), pr.add(pr.mul(B.nat_lit(5), s3), B.nat_lit(15)), B.app(B.const(ut.d_mul5_succ), B.succ(B.succ(s3))), pr.trans(B.nat(), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s3))), B.nat_lit(5)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s3)), B.nat_lit(5)), B.nat_lit(5)), pr.add(pr.mul(B.nat_lit(5), s3), B.nat_lit(15)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, B.nat_lit(5))), pr.mul(B.nat_lit(5), B.succ(B.succ(s3))), pr.add(pr.mul(B.nat_lit(5), B.succ(s3)), B.nat_lit(5)), B.app(B.const(ut.d_mul5_succ), B.succ(s3))), pr.trans(B.nat(), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s3)), B.nat_lit(5)), B.nat_lit(5)), pr.add(pr.mul(B.nat_lit(5), B.succ(s3)), B.nat_lit(10)), pr.add(pr.mul(B.nat_lit(5), s3), B.nat_lit(15)), B.app(B.const(pr.nat_add_assoc), pr.mul(B.nat_lit(5), B.succ(s3)), B.nat_lit(5), B.nat_lit(5)), pr.trans(B.nat(), pr.add(pr.mul(B.nat_lit(5), B.succ(s3)), B.nat_lit(10)), pr.add(pr.add(pr.mul(B.nat_lit(5), s3), B.nat_lit(5)), B.nat_lit(10)), pr.add(pr.mul(B.nat_lit(5), s3), B.nat_lit(15)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, B.nat_lit(10))), pr.mul(B.nat_lit(5), B.succ(s3)), pr.add(pr.mul(B.nat_lit(5), s3), B.nat_lit(5)), B.app(B.const(ut.d_mul5_succ), s3)), B.app(B.const(pr.nat_add_assoc), pr.mul(B.nat_lit(5), s3), B.nat_lit(5), B.nat_lit(10))))))),
                ),
            ),
        )

        # `d_mul_add_succ_r`: generic `k * succ m = k * m + k` (used for `17` and `16` at top level ONLY!)
        self.d_mul_succ_r = sb.add_import_def(
            B.pis([("k", B.nat()), ("m", B.nat())], lambda k, m: B.idf(B.nat(), pr.mul(k, B.succ(m)), pr.add(pr.mul(k, m), k))),
            B.lams(
                [("k", B.nat()), ("m", B.nat())],
                lambda k, m: B.nat_rec(
                    B.lam("j", B.nat(), lambda j: B.idf(B.nat(), pr.mul(j, B.succ(m)), pr.add(pr.mul(j, m), j))),
                    B.refl_f(B.nat(), B.zero()),
                    B.lam(
                        "j", B.nat(),
                        lambda j: B.lam(
                            "ih", B.idf(B.nat(), pr.mul(j, B.succ(m)), pr.add(pr.mul(j, m), j)),
                            lambda ih: pr.trans(
                                B.nat(),
                                pr.add(B.succ(m), pr.mul(j, B.succ(m))),
                                pr.add(B.succ(m), pr.add(pr.mul(j, m), j)),
                                pr.add(pr.add(m, pr.mul(j, m)), B.succ(j)),
                                pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.succ(m), u)), pr.mul(j, B.succ(m)), pr.add(pr.mul(j, m), j), ih),
                                pr.trans(
                                    B.nat(),
                                    B.succ(pr.add(m, pr.add(pr.mul(j, m), j))),
                                    B.succ(pr.add(pr.add(m, pr.mul(j, m)), j)),
                                    pr.add(pr.add(m, pr.mul(j, m)), B.succ(j)),
                                    pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(m, pr.add(pr.mul(j, m), j)), pr.add(pr.add(m, pr.mul(j, m)), j), pr.sym(B.nat(), pr.add(pr.add(m, pr.mul(j, m)), j), pr.add(m, pr.add(pr.mul(j, m), j)), B.app(B.const(pr.nat_add_assoc), m, pr.mul(j, m), j))),
                                    pr.sym(B.nat(), pr.add(pr.add(m, pr.mul(j, m)), B.succ(j)), B.succ(pr.add(pr.add(m, pr.mul(j, m)), j)), B.app(B.const(rw.d_add_succ_r), pr.add(m, pr.mul(j, m)), j)),
                                ),
                            ),
                        ),
                    ),
                    k,
                ),
            ),
        )
        # Cancel `n` from `16*n + n <= X + n` -> `16*n <= X` (generic `a + c <= b + c -> a <= b`)
        self.d_le_cancel_r = sb.add_import_def(
            B.pis([("c", B.nat()), ("a", B.nat()), ("b", B.nat())], lambda c, a, b: B.arrow(pr.nat_le(pr.add(a, c), pr.add(b, c)), pr.nat_le(a, b))),
            B.lams(
                [("c", B.nat()), ("a", B.nat()), ("b", B.nat())],
                lambda c, a, b: B.nat_rec(
                    B.lam("cv", B.nat(), lambda cv: B.arrow(pr.nat_le(pr.add(a, cv), pr.add(b, cv)), pr.nat_le(a, b))),
                    B.lam("h", pr.nat_le(pr.add(a, B.zero()), pr.add(b, B.zero())), lambda h: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(a, u)), pr.add(b, B.zero()), b, B.app(B.const(rw.d_add_zero_r), b), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(b, B.zero()))), pr.add(a, B.zero()), a, B.app(B.const(rw.d_add_zero_r), a), h))),
                    B.lam(
                        "cv", B.nat(),
                        lambda cv: B.lam(
                            "ih", B.arrow(pr.nat_le(pr.add(a, cv), pr.add(b, cv)), pr.nat_le(a, b)),
                            lambda ih: B.lam(
                                "h", pr.nat_le(pr.add(a, B.succ(cv)), pr.add(b, B.succ(cv))),
                                lambda h: B.app(ih, B.app(B.const(pr.nat_le_pred_both_d), pr.add(a, cv), pr.add(b, cv), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(pr.add(a, cv)), u)), pr.add(b, B.succ(cv)), B.succ(pr.add(b, cv)), B.app(B.const(rw.d_add_succ_r), b, cv), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(b, B.succ(cv)))), pr.add(a, B.succ(cv)), B.succ(pr.add(a, cv)), B.app(B.const(rw.d_add_succ_r), a, cv), h)))),
                            ),
                        ),
                    ),
                    c,
                ),
            ),
        )

        # ------------------------------------------------------------------
        # 3. General Evaluation-Agreement & `Is2Mixed` Contradiction Tools
        # ------------------------------------------------------------------
        d_nr_of_reads_b_false = sb.add_import_def(
            B.pis(
                [("g", cc.gate_ty), ("w", B.nat())],
                lambda g, w: B.arrow(B.idf(B.bool_t(), fg.reads_b(g, w), F), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(g)), w)), not_f(B.idf(B.nat(), B.snd(B.snd(g)), w)))),
            ),
            B.lams(
                [("g", cc.gate_ty), ("w", B.nat())],
                lambda g, w: B.lam(
                    "hf", B.idf(B.bool_t(), fg.reads_b(g, w), F),
                    lambda hf: pair_f(
                        not_f(B.idf(B.nat(), B.fst(B.snd(g)), w)), not_f(B.idf(B.nat(), B.snd(B.snd(g)), w)),
                        B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g)), w), lambda hu: pr.true_ne_false(pr.trans(B.bool_t(), T, fg.reads_b(g, w), F, pr.sym(B.bool_t(), fg.reads_b(g, w), T, B.app(B.const(fg.d_reads_b_true), g, w, inl_f(B.idf(B.nat(), B.fst(B.snd(g)), w), B.idf(B.nat(), B.snd(B.snd(g)), w), hu))), hf))),
                        B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g)), w), lambda hv: pr.true_ne_false(pr.trans(B.bool_t(), T, fg.reads_b(g, w), F, pr.sym(B.bool_t(), fg.reads_b(g, w), T, B.app(B.const(fg.d_reads_b_true), g, w, inr_f(B.idf(B.nat(), B.fst(B.snd(g)), w), B.idf(B.nat(), B.snd(B.snd(g)), w), hv))), hf))),
                    ),
                ),
            ),
        )
        self.d_nr_of_reads_b_false = d_nr_of_reads_b_false

        # Tiny `eval_table_d` step equalities (prevents NBE from unfolding `eval_table_d` + `eval_b2` inside big proofs!)
        self.d_eval_table_at = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("gates", rw.gates_ty), ("x", cc.assign_ty), ("t", B.nat())],
                lambda n, gates, x, t: (
                    lambda gt_e, tw: B.idf(
                        B.bool_t(),
                        B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(t), tw),
                        B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(B.const(cc.eval_table_d), n, gates, x, t, B.fst(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x, t, B.snd(B.snd(gt_e)))),
                    )
                )(B.app(gates, t), pr.add(B.nat_lit(2), pr.add(n, t))),
            ),
            B.lams(
                [("n", B.nat()), ("gates", rw.gates_ty), ("x", cc.assign_ty), ("t", B.nat())],
                lambda n, gates, x, t: (
                    lambda gt_e, tw: pr.cong(
                        B.bool_t(), B.bool_t(),
                        B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, t, tw), B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(B.const(cc.eval_table_d), n, gates, x, t, B.fst(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x, t, B.snd(B.snd(gt_e)))), c)),
                        pr.eq_b(tw, tw), T, B.app(B.const(pr.nat_eq_b_refl_d), tw),
                    )
                )(B.app(gates, t), pr.add(B.nat_lit(2), pr.add(n, t))),
            ),
        )
        self.d_eval_table_ne = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("gates", rw.gates_ty), ("x", cc.assign_ty), ("t", B.nat()), ("w", B.nat())],
                lambda n, gates, x, t, w: B.arrow(
                    not_f(B.idf(B.nat(), w, pr.add(B.nat_lit(2), pr.add(n, t)))),
                    B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(t), w), B.app(B.const(cc.eval_table_d), n, gates, x, t, w)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("gates", rw.gates_ty), ("x", cc.assign_ty), ("t", B.nat()), ("w", B.nat())],
                lambda n, gates, x, t, w: B.lam(
                    "hne", not_f(B.idf(B.nat(), w, pr.add(B.nat_lit(2), pr.add(n, t)))),
                    lambda hne: (
                        lambda gt_e, tw: pr.cong(
                            B.bool_t(), B.bool_t(),
                            B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, t, w), B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(B.const(cc.eval_table_d), n, gates, x, t, B.fst(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x, t, B.snd(B.snd(gt_e)))), c)),
                            pr.eq_b(w, tw), F, B.app(B.const(rw.d_eq_b_false_of_ne), w, tw, hne),
                        )
                    )(B.app(gates, t), pr.add(B.nat_lit(2), pr.add(n, t))),
                ),
            ),
        )

        d_eval_agree_exc2_step = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s", B.nat()), ("t", B.nat()), ("w1", B.nat()), ("w2", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                lambda n, s, t, w1, w2, gates, x1, x2: B.arrow(
                    pr.nat_lt(t, s),
                    B.arrow(
                        B.pi("w", B.nat(), lambda w: B.arrow(and_f(not_f(B.idf(B.nat(), w, w1)), not_f(B.idf(B.nat(), w, w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, t, w), B.app(B.const(cc.eval_table_d), n, gates, x2, t, w)))),
                        B.arrow(
                            B.pi("g", B.nat(), lambda g: B.arrow(and_f(pr.nat_lt(g, s), or_f(fg.reads_w(B.app(gates, g), w1), fg.reads_w(B.app(gates, g), w2))), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), w1), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), w2), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g)))))))),
                            B.pi("w", B.nat(), lambda w: B.arrow(and_f(not_f(B.idf(B.nat(), w, w1)), not_f(B.idf(B.nat(), w, w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, B.succ(t), w), B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(t), w)))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s", B.nat()), ("t", B.nat()), ("w1", B.nat()), ("w2", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                lambda n, s, t, w1, w2, gates, x1, x2: B.lam(
                    "ht", pr.nat_lt(t, s),
                    lambda ht: B.lam(
                        "ih_t", B.pi("w", B.nat(), lambda w: B.arrow(and_f(not_f(B.idf(B.nat(), w, w1)), not_f(B.idf(B.nat(), w, w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, t, w), B.app(B.const(cc.eval_table_d), n, gates, x2, t, w)))),
                        lambda ih_t: B.lam(
                            "hstep", B.pi("g", B.nat(), lambda g: B.arrow(and_f(pr.nat_lt(g, s), or_f(fg.reads_w(B.app(gates, g), w1), fg.reads_w(B.app(gates, g), w2))), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), w1), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), w2), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g)))))))),
                            lambda hstep: B.lam(
                                "w", B.nat(),
                                lambda w: B.lam(
                                    "hne", and_f(not_f(B.idf(B.nat(), w, w1)), not_f(B.idf(B.nat(), w, w2))),
                                    lambda hne: (
                                        lambda gt_e, tw: pr.or_elim(
                                            B.idf(B.nat(), w, tw), not_f(B.idf(B.nat(), w, tw)),
                                            B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, B.succ(t), w), B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(t), w)),
                                            B.lam(
                                                "hw_eq", B.idf(B.nat(), w, tw),
                                                lambda hw_eq: (
                                                    lambda goal_tw: pr.transport(
                                                        B.nat(), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, B.succ(t), u), B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(t), u))),
                                                        tw, w, pr.sym(B.nat(), w, tw, hw_eq),
                                                        pr.bool_cases_eq(
                                                            fg.reads_b(gt_e, w1), goal_tw,
                                                            lambda hr1f: pr.bool_cases_eq(
                                                                fg.reads_b(gt_e, w2), goal_tw,
                                                                lambda hr2f: (
                                                                    lambda h1, h2: pr.trans(
                                                                        B.bool_t(),
                                                                        B.app(B.const(cc.eval_table_d), n, gates, x1, B.succ(t), tw),
                                                                        B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(B.const(cc.eval_table_d), n, gates, x1, t, B.fst(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x1, t, B.snd(B.snd(gt_e)))),
                                                                        B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(t), tw),
                                                                        B.app(B.const(self.d_eval_table_at), n, gates, x1, t),
                                                                        pr.trans(
                                                                            B.bool_t(),
                                                                            B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(B.const(cc.eval_table_d), n, gates, x1, t, B.fst(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x1, t, B.snd(B.snd(gt_e)))),
                                                                            B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(B.const(cc.eval_table_d), n, gates, x2, t, B.fst(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x2, t, B.snd(B.snd(gt_e)))),
                                                                            B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(t), tw),
                                                                            pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(B.const(cc.eval_table_d), n, gates, x1, t, B.fst(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x1, t, B.snd(B.snd(gt_e)))), B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(B.const(cc.eval_table_d), n, gates, x2, t, B.fst(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x1, t, B.snd(B.snd(gt_e)))), B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(B.const(cc.eval_table_d), n, gates, x2, t, B.fst(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x2, t, B.snd(B.snd(gt_e)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gt_e), a, B.app(B.const(cc.eval_table_d), n, gates, x1, t, B.snd(B.snd(gt_e))))), B.app(B.const(cc.eval_table_d), n, gates, x1, t, B.fst(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x2, t, B.fst(B.snd(gt_e))), B.app(ih_t, B.fst(B.snd(gt_e)), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(gt_e)), w1)), not_f(B.idf(B.nat(), B.fst(B.snd(gt_e)), w2)), B.fst(h1), B.fst(h2)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(B.const(cc.eval_table_d), n, gates, x2, t, B.fst(B.snd(gt_e))), b)), B.app(B.const(cc.eval_table_d), n, gates, x1, t, B.snd(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x2, t, B.snd(B.snd(gt_e))), B.app(ih_t, B.snd(B.snd(gt_e)), pair_f(not_f(B.idf(B.nat(), B.snd(B.snd(gt_e)), w1)), not_f(B.idf(B.nat(), B.snd(B.snd(gt_e)), w2)), B.snd(h1), B.snd(h2))))),
                                                                            pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(t), tw), B.app(B.const(cc.eval_b2), B.fst(gt_e), B.app(B.const(cc.eval_table_d), n, gates, x2, t, B.fst(B.snd(gt_e))), B.app(B.const(cc.eval_table_d), n, gates, x2, t, B.snd(B.snd(gt_e)))), B.app(B.const(self.d_eval_table_at), n, gates, x2, t)),
                                                                        ),
                                                                    )
                                                                )(B.app(B.const(d_nr_of_reads_b_false), gt_e, w1, hr1f), B.app(B.const(d_nr_of_reads_b_false), gt_e, w2, hr2f)),
                                                                lambda hr2t: pr.or_elim(
                                                                    B.idf(B.nat(), tw, w1), or_f(B.idf(B.nat(), tw, w2), goal_tw), goal_tw,
                                                                    B.lam("h1", B.idf(B.nat(), tw, w1), lambda h1: exfalso_f(goal_tw, B.app(B.fst(hne), pr.trans(B.nat(), w, tw, w1, hw_eq, h1)))),
                                                                    B.lam("h23", or_f(B.idf(B.nat(), tw, w2), goal_tw), lambda h23: pr.or_elim(B.idf(B.nat(), tw, w2), goal_tw, goal_tw, B.lam("h2", B.idf(B.nat(), tw, w2), lambda h2: exfalso_f(goal_tw, B.app(B.snd(hne), pr.trans(B.nat(), w, tw, w2, hw_eq, h2)))), B.lam("h3", goal_tw, lambda h3: h3), h23)),
                                                                    B.app(hstep, t, pair_f(pr.nat_lt(t, s), or_f(fg.reads_w(gt_e, w1), fg.reads_w(gt_e, w2)), ht, inr_f(fg.reads_w(gt_e, w1), fg.reads_w(gt_e, w2), B.app(B.const(fg.d_reads_b_sound), gt_e, w2, hr2t)))),
                                                                ),
                                                            ),
                                                            lambda hr1t: pr.or_elim(
                                                                B.idf(B.nat(), tw, w1), or_f(B.idf(B.nat(), tw, w2), goal_tw), goal_tw,
                                                                B.lam("h1", B.idf(B.nat(), tw, w1), lambda h1: exfalso_f(goal_tw, B.app(B.fst(hne), pr.trans(B.nat(), w, tw, w1, hw_eq, h1)))),
                                                                B.lam("h23", or_f(B.idf(B.nat(), tw, w2), goal_tw), lambda h23: pr.or_elim(B.idf(B.nat(), tw, w2), goal_tw, goal_tw, B.lam("h2", B.idf(B.nat(), tw, w2), lambda h2: exfalso_f(goal_tw, B.app(B.snd(hne), pr.trans(B.nat(), w, tw, w2, hw_eq, h2)))), B.lam("h3", goal_tw, lambda h3: h3), h23)),
                                                                B.app(hstep, t, pair_f(pr.nat_lt(t, s), or_f(fg.reads_w(gt_e, w1), fg.reads_w(gt_e, w2)), ht, inl_f(fg.reads_w(gt_e, w1), fg.reads_w(gt_e, w2), B.app(B.const(fg.d_reads_b_sound), gt_e, w1, hr1t)))),
                                                            ),
                                                        ),
                                                    )
                                                )(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, B.succ(t), tw), B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(t), tw))),
                                            ),
                                            B.lam(
                                                "hw_ne", not_f(B.idf(B.nat(), w, tw)),
                                                lambda hw_ne: pr.trans(
                                                    B.bool_t(),
                                                    B.app(B.const(cc.eval_table_d), n, gates, x1, B.succ(t), w),
                                                    B.app(B.const(cc.eval_table_d), n, gates, x1, t, w),
                                                    B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(t), w),
                                                    B.app(B.const(self.d_eval_table_ne), n, gates, x1, t, w, hw_ne),
                                                    pr.trans(
                                                        B.bool_t(),
                                                        B.app(B.const(cc.eval_table_d), n, gates, x1, t, w),
                                                        B.app(B.const(cc.eval_table_d), n, gates, x2, t, w),
                                                        B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(t), w),
                                                        B.app(ih_t, w, hne),
                                                        pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(t), w), B.app(B.const(cc.eval_table_d), n, gates, x2, t, w), B.app(B.const(self.d_eval_table_ne), n, gates, x2, t, w, hw_ne)),
                                                    ),
                                                ),
                                            ),
                                            B.app(B.const(pr.nat_eq_dec_d), w, tw),
                                        )
                                    )(B.app(gates, t), pr.add(B.nat_lit(2), pr.add(n, t))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_eval_agree_exc2 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s", B.nat()), ("w1", B.nat()), ("w2", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                lambda n, s, w1, w2, gates, x1, x2: B.arrow(
                    B.pi("w", B.nat(), lambda w: B.arrow(and_f(not_f(B.idf(B.nat(), w, w1)), not_f(B.idf(B.nat(), w, w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, w), B.app(B.const(cc.eval_init_d), x2, w)))),
                    B.arrow(
                        B.pi("g", B.nat(), lambda g: B.arrow(and_f(pr.nat_lt(g, s), or_f(fg.reads_w(B.app(gates, g), w1), fg.reads_w(B.app(gates, g), w2))), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), w1), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), w2), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g)))))))),
                        B.pi("w", B.nat(), lambda w: B.arrow(and_f(not_f(B.idf(B.nat(), w, w1)), not_f(B.idf(B.nat(), w, w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, s, w), B.app(B.const(cc.eval_table_d), n, gates, x2, s, w)))),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s", B.nat()), ("w1", B.nat()), ("w2", B.nat()), ("gates", rw.gates_ty), ("x1", cc.assign_ty), ("x2", cc.assign_ty)],
                lambda n, s, w1, w2, gates, x1, x2: B.lam(
                    "hinit", B.pi("w", B.nat(), lambda w: B.arrow(and_f(not_f(B.idf(B.nat(), w, w1)), not_f(B.idf(B.nat(), w, w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x1, w), B.app(B.const(cc.eval_init_d), x2, w)))),
                    lambda hinit: B.lam(
                        "hstep", B.pi("g", B.nat(), lambda g: B.arrow(and_f(pr.nat_lt(g, s), or_f(fg.reads_w(B.app(gates, g), w1), fg.reads_w(B.app(gates, g), w2))), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), w1), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), w2), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, gates, x2, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g)))))))),
                        lambda hstep: B.app(
                            B.nat_rec(
                                B.lam("tv", B.nat(), lambda tv: B.arrow(pr.nat_le(tv, s), B.pi("w", B.nat(), lambda w: B.arrow(and_f(not_f(B.idf(B.nat(), w, w1)), not_f(B.idf(B.nat(), w, w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, tv, w), B.app(B.const(cc.eval_table_d), n, gates, x2, tv, w)))))),
                                lam_const(pr.nat_le(B.zero(), s), hinit),
                                B.lam(
                                    "t", B.nat(),
                                    lambda t: B.lam(
                                        "ih", B.arrow(pr.nat_le(t, s), B.pi("w", B.nat(), lambda w: B.arrow(and_f(not_f(B.idf(B.nat(), w, w1)), not_f(B.idf(B.nat(), w, w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x1, t, w), B.app(B.const(cc.eval_table_d), n, gates, x2, t, w))))),
                                        lambda ih: B.lam(
                                            "ht", pr.nat_lt(t, s),
                                            lambda ht: B.app(B.const(d_eval_agree_exc2_step), n, s, t, w1, w2, gates, x1, x2, ht, B.app(ih, B.app(B.const(pr.nat_le_trans_d), t, B.succ(t), s, B.app(B.const(rw.d_le_succ_self), t), ht)), hstep),
                                        ),
                                    ),
                                ),
                                s,
                            ),
                            B.app(B.const(pr.nat_le_refl_d), s),
                        ),
                    ),
                ),
            ),
        )

        # `d_other_var`: `2 <= n -> r < n -> Σ j, (j < n /\ r != j)`
        self.d_other_var = sb.add_import_def(
            B.pis([("n", B.nat()), ("r", B.nat())], lambda n, r: B.arrow(and_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(r, n)), B.sigma("j", B.nat(), lambda j: and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), r, j)))))),
            B.lams(
                [("n", B.nat()), ("r", B.nat())],
                lambda n, r: B.lam(
                    "hh", and_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(r, n)),
                    lambda hh: B.nat_rec(
                        B.lam("rv", B.nat(), lambda rv: B.sigma("j", B.nat(), lambda j: and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), rv, j))))),
                        B.pair(B.sigma("j", B.nat(), lambda j: and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), B.zero(), j)))), B.nat_lit(1), pair_f(pr.nat_lt(B.nat_lit(1), n), not_f(B.idf(B.nat(), B.zero(), B.nat_lit(1))), B.fst(hh), B.lam("h", B.idf(B.nat(), B.zero(), B.nat_lit(1)), lambda h: B.app(B.const(pr.nat_zero_ne_succ), B.zero(), h)))),
                        B.lam("r1", B.nat(), lambda r1: lam_const(B.sigma("j", B.nat(), lambda j: and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), r1, j)))), B.pair(B.sigma("j", B.nat(), lambda j: and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), B.succ(r1), j)))), B.zero(), pair_f(pr.nat_lt(B.zero(), n), not_f(B.idf(B.nat(), B.succ(r1), B.zero())), B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.nat_lit(2), n, pr.nat_le_const(1, 2), B.fst(hh)), B.lam("h", B.idf(B.nat(), B.succ(r1), B.zero()), lambda h: B.app(B.const(pr.nat_zero_ne_succ), r1, pr.sym(B.nat(), B.succ(r1), B.zero(), h))))))),
                        r,
                    ),
                ),
            ),
        )
        # `d_out_ne_var`: `2 <= n -> r < n -> Is2Mixed n f -> Computes n s C f -> out_w != 2+r`
        self.d_out_ne_var = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty), ("r", B.nat())],
                lambda n, s, f, r: B.pi(
                    "C", cc.circuit_ty(n, s),
                    lambda C: B.arrow(
                        and_f(and_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(r, n)), and_f(hm.is_2mixed(n, f), cc.computes(n, s, C, f))),
                        not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), r))),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty), ("r", B.nat())],
                lambda n, s, f, r: B.lam(
                    "C", cc.circuit_ty(n, s),
                    lambda C: B.lam(
                        "hh", and_f(and_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(r, n)), and_f(hm.is_2mixed(n, f), cc.computes(n, s, C, f))),
                        lambda hh: B.lam(
                            "how", B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), r)),
                            lambda how: (
                                lambda pj: (
                                    lambda j, hj: (
                                        lambda pxy: (
                                            lambda x, y, hdiff, hfne: (
                                                lambda h2r_lt: B.app(
                                                    hfne,
                                                    pr.trans(
                                                        B.bool_t(), B.app(f, x), B.app(x, r), B.app(f, y),
                                                        pr.trans(B.bool_t(), B.app(f, x), cc.eval_circuit(n, s, C, x), B.app(x, r), pr.sym(B.bool_t(), cc.eval_circuit(n, s, C, x), B.app(f, x), B.app(B.snd(B.snd(hh)), x)), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, s, B.fst(B.snd(C))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, s, pr.add(B.nat_lit(2), r)), B.app(x, r), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, s, u)), B.fst(B.snd(C)), pr.add(B.nat_lit(2), r), how), B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), x)), B.zero(), s, pr.add(B.nat_lit(2), r), B.pair(pr.nat_le(B.zero(), s), s, B.refl_f(B.nat(), s)), h2r_lt))),
                                                        pr.trans(B.bool_t(), B.app(x, r), F, B.app(f, y), B.fst(B.fst(hdiff)), pr.trans(B.bool_t(), F, B.app(y, r), B.app(f, y), pr.sym(B.bool_t(), B.app(y, r), F, B.fst(B.fst(B.snd(hdiff)))), pr.trans(B.bool_t(), B.app(y, r), cc.eval_circuit(n, s, C, y), B.app(f, y), pr.sym(B.bool_t(), cc.eval_circuit(n, s, C, y), B.app(y, r), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, s, B.fst(B.snd(C))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, s, pr.add(B.nat_lit(2), r)), B.app(y, r), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), y, s, u)), B.fst(B.snd(C)), pr.add(B.nat_lit(2), r), how), B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), y)), B.zero(), s, pr.add(B.nat_lit(2), r), B.pair(pr.nat_le(B.zero(), s), s, B.refl_f(B.nat(), s)), h2r_lt))), B.app(B.snd(B.snd(hh)), y)))),
                                                    ),
                                                )
                                            )(pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), u))), n, pr.add(n, B.zero()), pr.sym(B.nat(), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(r), n, pr.nat_le_const(2, 2), B.snd(B.fst(hh)))))
                                        )(B.fst(pxy), B.fst(B.snd(pxy)), B.fst(B.snd(B.snd(pxy))), B.snd(B.snd(B.snd(pxy))))
                                    )(B.app(B.fst(B.snd(hh)), r, j, pair_f(pr.nat_lt(r, n), and_f(pr.nat_lt(j, n), not_f(B.idf(B.nat(), r, j))), B.snd(B.fst(hh)), hj), F, F, F, T, B.lam("h", and_f(B.idf(B.bool_t(), F, F), B.idf(B.bool_t(), F, T)), lambda h: pr.false_ne_true(B.snd(h)))))
                                )(B.fst(pj), B.snd(pj))
                            )(B.app(B.const(self.d_other_var), n, r, B.fst(hh))),
                        ),
                    ),
                ),
            ),
        )
        # `d_size0_absurd_2mixed`: `2 <= n -> Is2Mixed n f -> Computes n 0 C f -> Empty`
        self.d_size0_absurd_2mixed = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("f", cc.boolfn_ty)],
                lambda n, f: B.pi(
                    "C", cc.circuit_ty(n, B.zero()),
                    lambda C: B.arrow(and_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.zero(), C, f))), B.empty()),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("f", cc.boolfn_ty)],
                lambda n, f: B.lam(
                    "C", cc.circuit_ty(n, B.zero()),
                    lambda C: B.lam(
                        "hh", and_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.zero(), C, f))),
                        lambda hh: (
                            lambda ow: pr.bool_cases_eq(
                                ge.lt_b(ow, B.nat_lit(2)), B.empty(),
                                # `2 <= ow < 2 + n` -> `ow = 2 + r` with `r < n` -> contradicts `d_out_ne_var`!
                                lambda hlf: (
                                    lambda h2ow: (
                                        lambda r, heq: B.app(
                                            B.const(self.d_out_ne_var), n, B.zero(), f, r, C,
                                            pair_f(and_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(r, n)), and_f(hm.is_2mixed(n, f), cc.computes(n, B.zero(), C, f)), pair_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(r, n), B.fst(hh), B.app(B.const(pr.nat_le_pred_both_d), B.succ(r), n, B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(r)), B.succ(n), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, pr.add(B.nat_lit(2), n))), ow, pr.add(B.nat_lit(2), r), pr.sym(B.nat(), pr.add(B.nat_lit(2), r), ow, heq), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(ow, pr.add(B.nat_lit(2), u))), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n), B.snd(B.snd(B.snd(C)))))))), B.snd(hh)),
                                            pr.sym(B.nat(), pr.add(B.nat_lit(2), r), ow, heq),
                                        )
                                    )(B.fst(h2ow), B.snd(h2ow))
                                )(B.app(B.const(ge.d_lt_b_false_le), ow, B.nat_lit(2), hlf)),
                                # `ow < 2` -> `f` is constant (`F` if `ow=0`, `T` if `ow=1`) -> contradicts `hm.d_2mixed_not_const`!
                                lambda hlt: (
                                    lambda how_lt2: B.app(
                                        B.nat_rec(
                                            B.lam("w", B.nat(), lambda w: B.arrow(and_f(B.idf(B.nat(), ow, w), pr.nat_lt(w, B.nat_lit(2))), B.empty())),
                                            B.lam("hw0", and_f(B.idf(B.nat(), ow, B.zero()), pr.nat_lt(B.zero(), B.nat_lit(2))), lambda hw0: B.app(B.const(hm.d_2mixed_not_const), n, f, F, B.fst(hh), B.fst(B.snd(hh)), B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(f, x), B.app(B.const(cc.eval_init_d), x, ow), F, pr.sym(B.bool_t(), cc.eval_circuit(n, B.zero(), C, x), B.app(f, x), B.app(B.snd(B.snd(hh)), x)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_init_d), x, u)), ow, B.zero(), B.fst(hw0)))))),
                                            B.lam(
                                                "w1", B.nat(),
                                                lambda w1: lam_const(
                                                    B.arrow(and_f(B.idf(B.nat(), ow, w1), pr.nat_lt(w1, B.nat_lit(2))), B.empty()),
                                                    B.nat_rec(
                                                        B.lam("u", B.nat(), lambda u: B.arrow(and_f(B.idf(B.nat(), ow, B.succ(u)), pr.nat_lt(B.succ(u), B.nat_lit(2))), B.empty())),
                                                        B.lam("hw1", and_f(B.idf(B.nat(), ow, B.nat_lit(1)), pr.nat_lt(B.nat_lit(1), B.nat_lit(2))), lambda hw1: B.app(B.const(hm.d_2mixed_not_const), n, f, T, B.fst(hh), B.fst(B.snd(hh)), B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(f, x), B.app(B.const(cc.eval_init_d), x, ow), T, pr.sym(B.bool_t(), cc.eval_circuit(n, B.zero(), C, x), B.app(f, x), B.app(B.snd(B.snd(hh)), x)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_init_d), x, u)), ow, B.nat_lit(1), B.fst(hw1)))))),
                                                        B.lam("u1", B.nat(), lambda u1: lam_const(B.arrow(and_f(B.idf(B.nat(), ow, B.succ(u1)), pr.nat_lt(B.succ(u1), B.nat_lit(2))), B.empty()), B.lam("hw2", and_f(B.idf(B.nat(), ow, B.succ(B.succ(u1))), pr.nat_lt(B.succ(B.succ(u1)), B.nat_lit(2))), lambda hw2: B.app(B.const(pr.nat_not_succ_le_zero_d), u1, B.app(B.const(pr.nat_le_pred_both_d), B.succ(u1), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(u1)), B.nat_lit(1), B.snd(hw2))))))),
                                                        w1,
                                                    ),
                                                ),
                                            ),
                                            ow,
                                        ),
                                        pair_f(B.idf(B.nat(), ow, ow), pr.nat_lt(ow, B.nat_lit(2)), B.refl_f(B.nat(), ow), how_lt2),
                                    )
                                )(B.app(B.const(ge.d_lt_b_sound), ow, B.nat_lit(2), hlt)),
                            )
                        )(B.fst(B.snd(C))),
                    ),
                ),
            ),
        )
        # `d_out_ne_g0`: if `g0` reads `(2+p, 2+q)` (`p != q < n`) and `u2_nondeg_ty(op0)`, then `out_w != 2+n`!
        self.d_out_ne_g0 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty), ("p", B.nat()), ("q", B.nat())],
                lambda n, s1, f, p, q: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(
                            and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))),
                            and_f(
                                and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                and_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.zero()))), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))),
                            ),
                        ),
                        not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n))),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty), ("p", B.nat()), ("q", B.nat())],
                lambda n, s1, f, p, q: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh",
                        and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.zero()))), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))))),
                        lambda hh: B.lam(
                            "how", B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)),
                            lambda how: (
                                lambda g0, hnd0, hu0, hv0, hm2, hcomp: (
                                    lambda bi, c0, hrow: (
                                        lambda pxy: (
                                            lambda x, y, hdiff, hfne: (
                                                lambda ev_at: B.app(hfne, pr.trans(B.bool_t(), B.app(f, x), c0, B.app(f, y), ev_at(x, B.fst(B.fst(hdiff))), pr.sym(B.bool_t(), B.app(f, y), c0, ev_at(y, B.fst(B.fst(B.snd(hdiff)))))))
                                            )(
                                                lambda z, hzp: (
                                                    lambda tw0, h2n_lt: pr.trans(
                                                        B.bool_t(), B.app(f, z), B.app(B.const(cc.eval_table_d), n, B.fst(C), z, B.nat_lit(1), tw0), c0,
                                                        pr.trans(B.bool_t(), B.app(f, z), B.app(B.const(cc.eval_table_d), n, B.fst(C), z, B.succ(s1), tw0), B.app(B.const(cc.eval_table_d), n, B.fst(C), z, B.nat_lit(1), tw0), pr.trans(B.bool_t(), B.app(f, z), cc.eval_circuit(n, B.succ(s1), C, z), B.app(B.const(cc.eval_table_d), n, B.fst(C), z, B.succ(s1), tw0), pr.sym(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, z), B.app(f, z), B.app(hcomp, z)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), z, B.succ(s1), u)), B.fst(B.snd(C)), tw0, pr.trans(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n), tw0, how, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), n, pr.add(n, B.zero()), pr.sym(B.nat(), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)))))), B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), z)), B.nat_lit(1), B.succ(s1), tw0, B.pair(pr.nat_le(B.nat_lit(1), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1))), h2n_lt)),
                                                        pr.trans(
                                                            B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), z, B.nat_lit(1), tw0),
                                                            B.app(B.const(cc.eval_b2), B.fst(g0), bi, B.app(z, q)), c0,
                                                            pr.trans(
                                                                B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), z, B.nat_lit(1), tw0),
                                                                B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), z, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), z, B.snd(B.snd(g0)))),
                                                                B.app(B.const(cc.eval_b2), B.fst(g0), bi, B.app(z, q)),
                                                                pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), z, tw0), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), z, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), z, B.snd(B.snd(g0)))), c)), pr.eq_b(tw0, tw0), T, B.app(B.const(pr.nat_eq_b_refl_d), tw0)),
                                                                pr.trans(
                                                                    B.bool_t(),
                                                                    B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), z, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), z, B.snd(B.snd(g0)))),
                                                                    B.app(B.const(cc.eval_b2), B.fst(g0), bi, B.app(B.const(cc.eval_init_d), z, B.snd(B.snd(g0)))),
                                                                    B.app(B.const(cc.eval_b2), B.fst(g0), bi, B.app(z, q)),
                                                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(g0), a, B.app(B.const(cc.eval_init_d), z, B.snd(B.snd(g0))))), B.app(B.const(cc.eval_init_d), z, B.fst(B.snd(g0))), bi, pr.trans(B.bool_t(), B.app(B.const(cc.eval_init_d), z, B.fst(B.snd(g0))), B.app(z, p), bi, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_init_d), z, u)), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p), hu0), hzp)),
                                                                    pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_b2), B.fst(g0), bi, B.app(B.const(cc.eval_init_d), z, u))), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q), hv0),
                                                                ),
                                                            ),
                                                            B.app(hrow, B.app(z, q)),
                                                        ),
                                                    )
                                                )(pr.add(B.nat_lit(2), pr.add(n, B.zero())), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), pr.add(n, B.zero())), u)), B.succ(pr.add(B.nat_lit(2), pr.add(n, B.zero()))), pr.add(B.nat_lit(2), pr.add(n, B.nat_lit(1))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.nat_lit(1))), B.succ(pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(ut.d_add_succ_r_2), n, B.zero())), B.app(B.const(pr.nat_le_refl_d), B.succ(pr.add(B.nat_lit(2), pr.add(n, B.zero()))))))
                                            )
                                        )(B.fst(pxy), B.fst(B.snd(pxy)), B.fst(B.snd(B.snd(pxy))), B.snd(B.snd(B.snd(pxy))))
                                    )(B.app(hm2, p, q, B.fst(hh), bi, F, bi, T, B.lam("h", and_f(B.idf(B.bool_t(), bi, bi), B.idf(B.bool_t(), F, T)), lambda h: pr.false_ne_true(B.snd(h)))))
                                )(B.fst(hnd0), B.fst(B.snd(B.snd(hnd0))), B.fst(B.fst(B.snd(B.snd(B.snd(hnd0))))))
                            )(B.app(B.fst(C), B.zero()), B.fst(B.snd(B.snd(hh))), B.fst(B.fst(B.snd(hh))), B.snd(B.fst(B.snd(hh))), B.fst(B.snd(B.snd(B.snd(hh)))), B.snd(B.snd(B.snd(B.snd(hh))))),
                        ),
                    ),
                ),
            ),
        )
        # Reusable `d_eval_init_agree_exc2`: bridges `diff_on_2` to `d_eval_agree_exc2`'s `hinit` for ALL 3 contra proofs!
        self.d_eval_init_agree_exc2 = sb.add_import_def(
            B.pis(
                [("p", B.nat()), ("q", B.nat()), ("w1", B.nat()), ("w2", B.nat()), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda p, q, w1, w2, x, y: B.arrow(
                    and_f(
                        B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, p)), B.arrow(not_f(B.idf(B.nat(), k, q)), B.idf(B.bool_t(), B.app(x, k), B.app(y, k))))),
                        and_f(
                            or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), p), w1), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), p), w2), B.idf(B.bool_t(), B.app(x, p), B.app(y, p)))),
                            or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), w1), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), w2), B.idf(B.bool_t(), B.app(x, q), B.app(y, q)))),
                        ),
                    ),
                    B.pi("w", B.nat(), lambda w: B.arrow(and_f(not_f(B.idf(B.nat(), w, w1)), not_f(B.idf(B.nat(), w, w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x, w), B.app(B.const(cc.eval_init_d), y, w)))),
                ),
            ),
            B.lams(
                [("p", B.nat()), ("q", B.nat()), ("w1", B.nat()), ("w2", B.nat()), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda p, q, w1, w2, x, y: B.lam(
                    "hh",
                    and_f(B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, p)), B.arrow(not_f(B.idf(B.nat(), k, q)), B.idf(B.bool_t(), B.app(x, k), B.app(y, k))))), and_f(or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), p), w1), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), p), w2), B.idf(B.bool_t(), B.app(x, p), B.app(y, p)))), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), w1), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), w2), B.idf(B.bool_t(), B.app(x, q), B.app(y, q)))))),
                    lambda hh: B.lam(
                        "w", B.nat(),
                        lambda w: B.nat_rec(
                            B.lam("wv", B.nat(), lambda wv: B.arrow(and_f(not_f(B.idf(B.nat(), wv, w1)), not_f(B.idf(B.nat(), wv, w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x, wv), B.app(B.const(cc.eval_init_d), y, wv)))),
                            lam_const(and_f(not_f(B.idf(B.nat(), B.zero(), w1)), not_f(B.idf(B.nat(), B.zero(), w2))), B.refl_f(B.bool_t(), F)),
                            B.lam(
                                "w_1", B.nat(),
                                lambda w_1: lam_const(
                                    B.arrow(and_f(not_f(B.idf(B.nat(), w_1, w1)), not_f(B.idf(B.nat(), w_1, w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x, w_1), B.app(B.const(cc.eval_init_d), y, w_1))),
                                    B.nat_rec(
                                        B.lam("u", B.nat(), lambda u: B.arrow(and_f(not_f(B.idf(B.nat(), B.succ(u), w1)), not_f(B.idf(B.nat(), B.succ(u), w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x, B.succ(u)), B.app(B.const(cc.eval_init_d), y, B.succ(u))))),
                                        lam_const(and_f(not_f(B.idf(B.nat(), B.nat_lit(1), w1)), not_f(B.idf(B.nat(), B.nat_lit(1), w2))), B.refl_f(B.bool_t(), T)),
                                        B.lam(
                                            "k", B.nat(),
                                            lambda k: lam_const(
                                                B.arrow(and_f(not_f(B.idf(B.nat(), B.succ(k), w1)), not_f(B.idf(B.nat(), B.succ(k), w2))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), x, B.succ(k)), B.app(B.const(cc.eval_init_d), y, B.succ(k)))),
                                                B.lam(
                                                    "hn", and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), k), w1)), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), k), w2))),
                                                    lambda hn: pr.or_elim(
                                                        B.idf(B.nat(), k, p), not_f(B.idf(B.nat(), k, p)), B.idf(B.bool_t(), B.app(x, k), B.app(y, k)),
                                                        B.lam("hkp", B.idf(B.nat(), k, p), lambda hkp: pr.transport(B.nat(), B.lam("v", B.nat(), lambda v: B.idf(B.bool_t(), B.app(x, v), B.app(y, v))), p, k, pr.sym(B.nat(), k, p, hkp), pr.or_elim(B.idf(B.nat(), pr.add(B.nat_lit(2), p), w1), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), p), w2), B.idf(B.bool_t(), B.app(x, p), B.app(y, p))), B.idf(B.bool_t(), B.app(x, p), B.app(y, p)), B.lam("h1", B.idf(B.nat(), pr.add(B.nat_lit(2), p), w1), lambda h1: exfalso_f(B.idf(B.bool_t(), B.app(x, p), B.app(y, p)), B.app(B.fst(hn), pr.trans(B.nat(), pr.add(B.nat_lit(2), k), pr.add(B.nat_lit(2), p), w1, pr.cong(B.nat(), B.nat(), B.lam("v", B.nat(), lambda v: pr.add(B.nat_lit(2), v)), k, p, hkp), h1)))), B.lam("h23", or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), p), w2), B.idf(B.bool_t(), B.app(x, p), B.app(y, p))), lambda h23: pr.or_elim(B.idf(B.nat(), pr.add(B.nat_lit(2), p), w2), B.idf(B.bool_t(), B.app(x, p), B.app(y, p)), B.idf(B.bool_t(), B.app(x, p), B.app(y, p)), B.lam("h2", B.idf(B.nat(), pr.add(B.nat_lit(2), p), w2), lambda h2: exfalso_f(B.idf(B.bool_t(), B.app(x, p), B.app(y, p)), B.app(B.snd(hn), pr.trans(B.nat(), pr.add(B.nat_lit(2), k), pr.add(B.nat_lit(2), p), w2, pr.cong(B.nat(), B.nat(), B.lam("v", B.nat(), lambda v: pr.add(B.nat_lit(2), v)), k, p, hkp), h2)))), B.lam("h3", B.idf(B.bool_t(), B.app(x, p), B.app(y, p)), lambda h3: h3), h23)), B.fst(B.snd(hh))))),
                                                        B.lam(
                                                            "hkp_ne", not_f(B.idf(B.nat(), k, p)),
                                                            lambda hkp_ne: pr.or_elim(
                                                                B.idf(B.nat(), k, q), not_f(B.idf(B.nat(), k, q)), B.idf(B.bool_t(), B.app(x, k), B.app(y, k)),
                                                                B.lam("hkq", B.idf(B.nat(), k, q), lambda hkq: pr.transport(B.nat(), B.lam("v", B.nat(), lambda v: B.idf(B.bool_t(), B.app(x, v), B.app(y, v))), q, k, pr.sym(B.nat(), k, q, hkq), pr.or_elim(B.idf(B.nat(), pr.add(B.nat_lit(2), q), w1), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), w2), B.idf(B.bool_t(), B.app(x, q), B.app(y, q))), B.idf(B.bool_t(), B.app(x, q), B.app(y, q)), B.lam("h1", B.idf(B.nat(), pr.add(B.nat_lit(2), q), w1), lambda h1: exfalso_f(B.idf(B.bool_t(), B.app(x, q), B.app(y, q)), B.app(B.fst(hn), pr.trans(B.nat(), pr.add(B.nat_lit(2), k), pr.add(B.nat_lit(2), q), w1, pr.cong(B.nat(), B.nat(), B.lam("v", B.nat(), lambda v: pr.add(B.nat_lit(2), v)), k, q, hkq), h1)))), B.lam("h23", or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), w2), B.idf(B.bool_t(), B.app(x, q), B.app(y, q))), lambda h23: pr.or_elim(B.idf(B.nat(), pr.add(B.nat_lit(2), q), w2), B.idf(B.bool_t(), B.app(x, q), B.app(y, q)), B.idf(B.bool_t(), B.app(x, q), B.app(y, q)), B.lam("h2", B.idf(B.nat(), pr.add(B.nat_lit(2), q), w2), lambda h2: exfalso_f(B.idf(B.bool_t(), B.app(x, q), B.app(y, q)), B.app(B.snd(hn), pr.trans(B.nat(), pr.add(B.nat_lit(2), k), pr.add(B.nat_lit(2), q), w2, pr.cong(B.nat(), B.nat(), B.lam("v", B.nat(), lambda v: pr.add(B.nat_lit(2), v)), k, q, hkq), h2)))), B.lam("h3", B.idf(B.bool_t(), B.app(x, q), B.app(y, q)), lambda h3: h3), h23)), B.snd(B.snd(hh))))),
                                                                B.lam("hkq_ne", not_f(B.idf(B.nat(), k, q)), lambda hkq_ne: B.app(B.fst(hh), k, hkp_ne, hkq_ne)),
                                                                B.app(B.const(pr.nat_eq_dec_d), k, q),
                                                            ),
                                                        ),
                                                        B.app(B.const(pr.nat_eq_dec_d), k, p),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        w_1,
                                    ),
                                ),
                            ),
                            w,
                        ),
                    ),
                ),
            ),
        )
        # Flat contradiction worker for `d_var_reader_of_g0_const` (keeps arena tiny!)
        d_var_reader_contra = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty), ("p", B.nat()), ("q", B.nat()), ("bj", B.bool_t()), ("cg", B.bool_t()), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda n, s1, f, p, q, bj, cg, x, y: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(hm.diff_on_2(p, q, F, bj, T, bj, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))),
                        B.arrow(
                            and_f(
                                not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))),
                                and_f(
                                    B.pi("z", cc.assign_ty, lambda z: B.arrow(B.idf(B.bool_t(), B.app(z, q), bj), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), z, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), cg))),
                                    and_f(
                                        cc.computes(n, B.succ(s1), C, f),
                                        B.pi("g", B.nat(), lambda g: B.arrow(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), g))), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), g))), pr.add(B.nat_lit(2), p)))))),
                                    ),
                                ),
                            ),
                            B.empty(),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty), ("p", B.nat()), ("q", B.nat()), ("bj", B.bool_t()), ("cg", B.bool_t()), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda n, s1, f, p, q, bj, cg, x, y: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hxy", and_f(hm.diff_on_2(p, q, F, bj, T, bj, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))),
                        lambda hxy: B.lam(
                            "hh",
                            and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), and_f(B.pi("z", cc.assign_ty, lambda z: B.arrow(B.idf(B.bool_t(), B.app(z, q), bj), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), z, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), cg))), and_f(cc.computes(n, B.succ(s1), C, f), B.pi("g", B.nat(), lambda g: B.arrow(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), g))), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), g))), pr.add(B.nat_lit(2), p))))))))),
                            lambda hh: (
                                lambda wp, hdiff, hfne, hne_out, hg0c, hcomp, hnone: B.app(
                                    hfne,
                                    pr.trans(
                                        B.bool_t(), B.app(f, x), cc.eval_circuit(n, B.succ(s1), C, x), B.app(f, y),
                                        pr.sym(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x), B.app(f, x), B.app(hcomp, x)),
                                        pr.trans(
                                            B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x), cc.eval_circuit(n, B.succ(s1), C, y), B.app(f, y),
                                            B.app(
                                                B.const(self.d_eval_agree_exc2), n, B.succ(s1), wp, wp, B.fst(C), x, y,
                                                B.app(
                                                    B.const(self.d_eval_init_agree_exc2), p, q, wp, wp, x, y,
                                                    pair_f(
                                                        B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, p)), B.arrow(not_f(B.idf(B.nat(), k, q)), B.idf(B.bool_t(), B.app(x, k), B.app(y, k))))),
                                                        and_f(or_f(B.idf(B.nat(), wp, wp), or_f(B.idf(B.nat(), wp, wp), B.idf(B.bool_t(), B.app(x, p), B.app(y, p)))), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wp), B.idf(B.bool_t(), B.app(x, q), B.app(y, q))))),
                                                        B.snd(B.snd(hdiff)),
                                                        pair_f(
                                                            or_f(B.idf(B.nat(), wp, wp), or_f(B.idf(B.nat(), wp, wp), B.idf(B.bool_t(), B.app(x, p), B.app(y, p)))),
                                                            or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wp), B.idf(B.bool_t(), B.app(x, q), B.app(y, q)))),
                                                            inl_f(B.idf(B.nat(), wp, wp), or_f(B.idf(B.nat(), wp, wp), B.idf(B.bool_t(), B.app(x, p), B.app(y, p))), B.refl_f(B.nat(), wp)),
                                                            inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wp), B.idf(B.bool_t(), B.app(x, q), B.app(y, q))), inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wp), B.idf(B.bool_t(), B.app(x, q), B.app(y, q)), pr.trans(B.bool_t(), B.app(x, q), bj, B.app(y, q), B.snd(B.fst(hdiff)), pr.sym(B.bool_t(), B.app(y, q), bj, B.snd(B.fst(B.snd(hdiff))))))),
                                                        ),
                                                    ),
                                                ),
                                                B.lam(
                                                    "g", B.nat(),
                                                    lambda g: B.nat_rec(
                                                        B.lam("gv", B.nat(), lambda gv: B.arrow(and_f(pr.nat_lt(gv, B.succ(s1)), or_f(fg.reads_w(B.app(B.fst(C), gv), wp), fg.reads_w(B.app(B.fst(C), gv), wp))), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, gv)), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, gv)), wp), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(gv), pr.add(B.nat_lit(2), pr.add(n, gv))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(gv), pr.add(B.nat_lit(2), pr.add(n, gv)))))))),
                                                        lam_const(
                                                            and_f(pr.nat_lt(B.zero(), B.succ(s1)), or_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), fg.reads_w(B.app(B.fst(C), B.zero()), wp))),
                                                            inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.zero())), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.zero())), wp), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))))), inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.zero())), wp), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), cg, B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(hg0c, x, B.snd(B.fst(hdiff))), pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), cg, B.app(hg0c, y, B.snd(B.fst(B.snd(hdiff)))))))),
                                                        ),
                                                        B.lam(
                                                            "g1", B.nat(),
                                                            lambda g1: lam_const(
                                                                B.arrow(and_f(pr.nat_lt(g1, B.succ(s1)), or_f(fg.reads_w(B.app(B.fst(C), g1), wp), fg.reads_w(B.app(B.fst(C), g1), wp))), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g1)), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g1)), wp), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g1), pr.add(B.nat_lit(2), pr.add(n, g1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g1), pr.add(B.nat_lit(2), pr.add(n, g1))))))),
                                                                B.lam(
                                                                    "hg", and_f(pr.nat_lt(B.succ(g1), B.succ(s1)), or_f(fg.reads_w(B.app(B.fst(C), B.succ(g1)), wp), fg.reads_w(B.app(B.fst(C), B.succ(g1)), wp))),
                                                                    lambda hg: (
                                                                        lambda hnr, r_ty: exfalso_f(
                                                                            r_ty,
                                                                            pr.or_elim(fg.reads_w(B.app(B.fst(C), B.succ(g1)), wp), fg.reads_w(B.app(B.fst(C), B.succ(g1)), wp), B.empty(), B.lam("hr", fg.reads_w(B.app(B.fst(C), B.succ(g1)), wp), lambda hr: pr.or_elim(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(g1)))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(g1)))), wp), B.empty(), B.fst(hnr), B.snd(hnr), hr)), B.lam("hr", fg.reads_w(B.app(B.fst(C), B.succ(g1)), wp), lambda hr: pr.or_elim(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(g1)))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(g1)))), wp), B.empty(), B.fst(hnr), B.snd(hnr), hr)), B.snd(hg)),
                                                                        )
                                                                    )(B.app(hnone, B.succ(g1), pair_f(pr.nat_le(B.nat_lit(1), B.succ(g1)), pr.nat_lt(B.succ(g1), B.succ(s1)), B.pair(pr.nat_le(B.nat_lit(1), B.succ(g1)), g1, B.refl_f(B.nat(), B.succ(g1))), B.fst(hg))), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(g1))), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.succ(g1))), wp), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(B.succ(g1)), pr.add(B.nat_lit(2), pr.add(n, B.succ(g1)))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(B.succ(g1)), pr.add(B.nat_lit(2), pr.add(n, B.succ(g1)))))))),
                                                                ),
                                                            ),
                                                        ),
                                                        g,
                                                    ),
                                                ),
                                                B.fst(B.snd(C)), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), hne_out, hne_out),
                                            ),
                                            B.app(hcomp, y),
                                        ),
                                    ),
                                )
                            )(pr.add(B.nat_lit(2), p), B.fst(hxy), B.snd(hxy), B.fst(hh), B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh)))),
                        ),
                    ),
                ),
            ),
        )
        # `d_var_reader_of_g0_const`: symmetric extractor of a second reader `k1 >= 1` for `2+p` (works for BOTH `p` and `q`!)
        self.d_var_reader_of_g0_const = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty), ("p", B.nat()), ("q", B.nat()), ("bj", B.bool_t()), ("cg", B.bool_t())],
                lambda n, s1, f, p, q, bj, cg: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(
                            and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))),
                            and_f(
                                B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), cg))),
                                and_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))),
                            ),
                        ),
                        B.sigma("k1", B.nat(), lambda k1: and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)))),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty), ("p", B.nat()), ("q", B.nat()), ("bj", B.bool_t()), ("cg", B.bool_t())],
                lambda n, s1, f, p, q, bj, cg: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh",
                        and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), cg))), and_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))))),
                        lambda hh: (
                            lambda wp, goal_ty: pr.or_elim(
                                goal_ty,
                                B.pi("g", B.nat(), lambda g: B.arrow(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), g))), wp)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), g))), wp))))),
                                goal_ty,
                                B.lam("hex", goal_ty, lambda hex: hex),
                                B.lam(
                                    "hnone", B.pi("g", B.nat(), lambda g: B.arrow(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), g))), wp)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), g))), wp))))),
                                    lambda hnone: (
                                        lambda pxy: exfalso_f(
                                            goal_ty,
                                            B.app(
                                                B.const(d_var_reader_contra), n, s1, f, p, q, bj, cg, B.fst(pxy), B.fst(B.snd(pxy)), C, B.snd(B.snd(pxy)),
                                                pair_f(
                                                    not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)),
                                                    and_f(B.pi("z", cc.assign_ty, lambda z: B.arrow(B.idf(B.bool_t(), B.app(z, q), bj), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), z, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), cg))), and_f(cc.computes(n, B.succ(s1), C, f), B.pi("g", B.nat(), lambda g: B.arrow(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), g))), wp)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), g))), wp))))))),
                                                    B.app(B.const(self.d_out_ne_var), n, B.succ(s1), f, p, C, pair_f(and_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(p, n)), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)), pair_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(p, n), B.fst(B.snd(B.snd(hh))), B.fst(B.fst(hh))), B.snd(B.snd(B.snd(hh))))),
                                                    pair_f(B.pi("z", cc.assign_ty, lambda z: B.arrow(B.idf(B.bool_t(), B.app(z, q), bj), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), z, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), cg))), and_f(cc.computes(n, B.succ(s1), C, f), B.pi("g", B.nat(), lambda g: B.arrow(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), g))), wp)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), g))), wp)))))), B.fst(B.snd(hh)), pair_f(cc.computes(n, B.succ(s1), C, f), B.pi("g", B.nat(), lambda g: B.arrow(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), g))), wp)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), g))), wp))))), B.snd(B.snd(B.snd(B.snd(hh)))), hnone)),
                                                ),
                                            ),
                                        )
                                    )(B.app(B.fst(B.snd(B.snd(B.snd(hh)))), p, q, B.fst(hh), F, bj, T, bj, B.lam("h", and_f(B.idf(B.bool_t(), F, T), B.idf(B.bool_t(), bj, bj)), lambda h: pr.false_ne_true(B.fst(h))))),
                                ),
                                B.app(B.const(gt.d_find_reader), B.fst(C), B.nat_lit(1), B.succ(s1), wp),
                            )
                        )(pr.add(B.nat_lit(2), p), B.sigma("k1", B.nat(), lambda k1: and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p))))),
                    ),
                ),
            ),
        )

        # ------------------------------------------------------------------
        # 4. Wire, `kpins`, `swap_op`, and `sub` Helpers
        # ------------------------------------------------------------------
        self.d_all_live_mono = sb.add_import_def(
            B.pis(
                [("lo1", B.nat()), ("lo2", B.nat()), ("n", B.nat()), ("s", B.nat())],
                lambda lo1, lo2, n, s: B.pi("C", cc.circuit_ty(n, s), lambda C: B.arrow(pr.nat_le(lo1, lo2), B.arrow(ut.all_live_from(lo1, n, s, C), ut.all_live_from(lo2, n, s, C)))),
            ),
            B.lams(
                [("lo1", B.nat()), ("lo2", B.nat()), ("n", B.nat()), ("s", B.nat())],
                lambda lo1, lo2, n, s: B.lam(
                    "C", cc.circuit_ty(n, s),
                    lambda C: B.lam(
                        "hle", pr.nat_le(lo1, lo2),
                        lambda hle: B.lam(
                            "hl", ut.all_live_from(lo1, n, s, C),
                            lambda hl: B.lam(
                                "j", B.nat(),
                                lambda j: B.lam(
                                    "hj", and_f(pr.nat_le(lo2, j), and_f(pr.nat_lt(j, s), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, j)), B.fst(B.snd(C)))))),
                                    lambda hj: B.app(hl, j, pair_f(pr.nat_le(lo1, j), and_f(pr.nat_lt(j, s), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, j)), B.fst(B.snd(C))))), B.app(B.const(pr.nat_le_trans_d), lo1, lo2, j, hle, B.fst(hj)), B.snd(hj))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # `d_lt_of_le_ne`: `a <= b -> a != b -> a < b`
        self.d_lt_of_le_ne = sb.add_import_def(
            B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(pr.nat_le(a, b), B.arrow(not_f(B.idf(B.nat(), a, b)), pr.nat_lt(a, b)))),
            B.lams(
                [("a", B.nat()), ("b", B.nat())],
                lambda a, b: B.lam(
                    "hle", pr.nat_le(a, b),
                    lambda hle: B.lam(
                        "hne", not_f(B.idf(B.nat(), a, b)),
                        lambda hne: B.app(B.const(rw.d_lt_of_lt_succ_ne), a, b, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), a, b, pr.nat_le_const(1, 1), hle), B.app(B.const(rw.d_eq_b_false_of_ne), a, b, hne)),
                    ),
                ),
            ),
        )
        # `d_remap_ge2_of_ne`: `2 <= w -> w != tw -> 2 <= tw -> 2 <= fst(d_remap_w tw c rn w)`
        self.d_remap_ge2_of_ne = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("c", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda tw, c, rn, w: B.arrow(and_f(pr.nat_le(B.nat_lit(2), w), and_f(pr.nat_le(B.nat_lit(2), tw), not_f(B.idf(B.nat(), w, tw)))), pr.nat_le(B.nat_lit(2), B.fst(B.app(B.const(rw.d_remap_w), tw, c, rn, w)))),
            ),
            B.lams(
                [("tw", B.nat()), ("c", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda tw, c, rn, w: B.lam(
                    "hh", and_f(pr.nat_le(B.nat_lit(2), w), and_f(pr.nat_le(B.nat_lit(2), tw), not_f(B.idf(B.nat(), w, tw)))),
                    lambda hh: pr.bool_cases_eq(
                        ge.lt_b(w, tw), pr.nat_le(B.nat_lit(2), B.fst(B.app(B.const(rw.d_remap_w), tw, c, rn, w))),
                        # `tw <= w` and `w != tw` -> `succ tw <= w`, so `2 <= tw <= pred w`!
                        lambda hlf: (
                            lambda htw_lt: (
                                lambda hpred_eq: pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)),
                                    pr.pred(w), B.fst(B.app(B.const(rw.d_remap_w), tw, c, rn, w)),
                                    pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, c, rn, w)), pr.pred(w), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, c, rn, w)), B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), F), pair_f(B.nat(), B.bool_t(), c, rn), pr.eq_b(w, tw))), pr.pred(w), pr.cong(B.bool_t(), B.nat(), B.lam("b", B.bool_t(), lambda b: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), F), pair_f(B.nat(), B.bool_t(), c, rn), pr.eq_b(w, tw)), pair_f(B.nat(), B.bool_t(), w, F), b))), ge.lt_b(w, tw), F, hlf), pr.cong(B.bool_t(), B.nat(), B.lam("b", B.bool_t(), lambda b: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), F), pair_f(B.nat(), B.bool_t(), c, rn), b))), pr.eq_b(w, tw), F, B.app(B.const(rw.d_eq_b_false_of_ne), w, tw, B.snd(B.snd(hh)))))),
                                    B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), tw, pr.pred(w), B.fst(B.snd(hh)), B.app(B.const(pr.nat_le_pred_both_d), tw, pr.pred(w), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(tw), u)), w, B.succ(pr.pred(w)), pr.sym(B.nat(), B.succ(pr.pred(w)), w, hpred_eq), htw_lt))),
                                )
                            )(B.app(B.const(rw.d_succ_pred_of_pos), w, B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.nat_lit(2), w, pr.nat_le_const(1, 2), B.fst(hh))))
                        )(B.app(B.const(self.d_lt_of_le_ne), tw, w, B.app(B.const(ge.d_lt_b_false_le), w, tw, hlf), B.lam("heq", B.idf(B.nat(), tw, w), lambda heq: B.app(B.snd(B.snd(hh)), pr.sym(B.nat(), tw, w, heq))))),
                        lambda hlt: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), w, B.fst(B.app(B.const(rw.d_remap_w), tw, c, rn, w)), pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, c, rn, w)), w, B.app(B.const(fg.d_remap_fst_lt), tw, c, rn, w, B.app(B.const(ge.d_lt_b_sound), w, tw, hlt))), B.fst(hh)),
                    ),
                ),
            ),
        )
        # `d_remap_ne_lt`: `ow != w -> w < tw -> rw_w < 2 -> 2 <= w -> fst(d_remap_w tw rw_w rn ow) != w`
        self.d_remap_ne_lt = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("ow", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, ow, w: B.arrow(
                    and_f(not_f(B.idf(B.nat(), ow, w)), and_f(pr.nat_lt(w, tw), and_f(pr.nat_lt(rw_w, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), w)))),
                    not_f(B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, ow)), w)),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("ow", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, ow, w: B.lam(
                    "hh", and_f(not_f(B.idf(B.nat(), ow, w)), and_f(pr.nat_lt(w, tw), and_f(pr.nat_lt(rw_w, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), w)))),
                    lambda hh: B.lam(
                        "heq", B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, ow)), w),
                        lambda heq: pr.bool_cases_eq(
                            ge.lt_b(ow, tw), B.empty(),
                            lambda hlf: pr.or_elim(
                                B.idf(B.nat(), ow, tw), not_f(B.idf(B.nat(), ow, tw)), B.empty(),
                                B.lam("h_ow_tw", B.idf(B.nat(), ow, tw), lambda h_ow_tw: B.app(B.const(ge.d_lt_ne), rw_w, w, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_w), B.nat_lit(2), w, B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh)))), pr.trans(B.nat(), rw_w, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, ow)), w, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, ow)), rw_w, pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, ow)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, tw)), rw_w, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, u))), ow, tw, h_ow_tw), B.app(B.const(ut.d_remap_fst_eq), tw, rw_w, rn))), heq))),
                                B.lam("h_ow_ne", not_f(B.idf(B.nat(), ow, tw)), lambda h_ow_ne: (
                                    lambda htw_lt: (
                                        lambda hpred_eq, hrm: B.app(
                                            B.const(ge.d_lt_ne), w, w,
                                            B.app(B.const(pr.nat_le_trans_d), B.succ(w), tw, w, B.fst(B.snd(hh)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(tw, u)), pr.pred(ow), w, pr.trans(B.nat(), pr.pred(ow), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, ow)), w, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, ow)), pr.pred(ow), hrm), heq), B.app(B.const(pr.nat_le_pred_both_d), tw, pr.pred(ow), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(tw), u)), ow, B.succ(pr.pred(ow)), pr.sym(B.nat(), B.succ(pr.pred(ow)), ow, hpred_eq), htw_lt)))),
                                            B.refl_f(B.nat(), w),
                                        )
                                    )(
                                        B.app(B.const(rw.d_succ_pred_of_pos), ow, B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.succ(tw), ow, B.pair(pr.nat_le(B.nat_lit(1), B.succ(tw)), tw, B.refl_f(B.nat(), B.succ(tw))), htw_lt)),
                                        pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, ow)), B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(ow), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(ow, tw))), pr.pred(ow), pr.cong(B.bool_t(), B.nat(), B.lam("b", B.bool_t(), lambda b: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(ow), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(ow, tw)), pair_f(B.nat(), B.bool_t(), ow, F), b))), ge.lt_b(ow, tw), F, hlf), pr.cong(B.bool_t(), B.nat(), B.lam("b", B.bool_t(), lambda b: B.fst(bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(ow), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), b))), pr.eq_b(ow, tw), F, B.app(B.const(rw.d_eq_b_false_of_ne), ow, tw, h_ow_ne))),
                                    )
                                )(B.app(B.const(self.d_lt_of_le_ne), tw, ow, B.app(B.const(ge.d_lt_b_false_le), ow, tw, hlf), B.lam("h", B.idf(B.nat(), tw, ow), lambda h: B.app(h_ow_ne, pr.sym(B.nat(), tw, ow, h)))))),
                                B.app(B.const(pr.nat_eq_dec_d), ow, tw),
                            ),
                            lambda hlt: B.app(B.fst(hh), pr.trans(B.nat(), ow, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, ow)), w, pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, ow)), ow, B.app(B.const(fg.d_remap_fst_lt), tw, rw_w, rn, ow, B.app(B.const(ge.d_lt_b_sound), ow, tw, hlt))), heq)),
                        ),
                    ),
                ),
            ),
        )

        # `d_kpins_sub_ge_wcnt`: `wcnt g s (2+p) <= kpins_from 0 s (d_sub_gates g p b)`
        self.d_kpins_sub_ge_wcnt = sb.add_import_def(
            B.pis(
                [("g", rw.gates_ty), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t())],
                lambda g, s, p, b: pr.nat_le(fg.wcnt(g, s, pr.add(B.nat_lit(2), p)), ut.kpins_from(B.zero(), s, B.app(B.const(rw.d_sub_gates), g, p, b))),
            ),
            B.lams(
                [("g", rw.gates_ty), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t())],
                lambda g, s, p, b: (
                    lambda wp, cw, sg: B.nat_rec(
                        B.lam("sv", B.nat(), lambda sv: pr.nat_le(fg.wcnt(g, sv, wp), ut.kpins_from(B.zero(), sv, sg))),
                        pr.nat_le_const(0, 0),
                        B.lam(
                            "j", B.nat(),
                            lambda j: B.lam(
                                "ih", pr.nat_le(fg.wcnt(g, j, wp), ut.kpins_from(B.zero(), j, sg)),
                                lambda ih: pr.transport(
                                    B.bool_t(),
                                    B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(fg.wcnt(g, j, wp), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(g, j), wp))), pr.add(ut.kpins_from(B.zero(), j, sg), bool_if(B.nat(), ut.pin_cnt(B.app(sg, j)), B.zero(), c)))),
                                    F, ge.lt_b(j, B.zero()),
                                    pr.sym(B.bool_t(), ge.lt_b(j, B.zero()), F, B.app(B.const(rw.d_lt_b_false_of_ge), j, B.zero(), B.pair(pr.nat_le(B.zero(), j), j, B.refl_f(B.nat(), j)))),
                                    B.app(
                                        B.const(pr.nat_le_mono_add_d), fg.wcnt(g, j, wp), ut.kpins_from(B.zero(), j, sg),
                                        bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(g, j), wp)), ut.pin_cnt(B.app(sg, j)),
                                        ih,
                                        pr.bool_cases_eq(
                                            fg.reads_b(B.app(g, j), wp),
                                            pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(g, j), wp)), ut.pin_cnt(B.app(sg, j))),
                                            lambda hrf: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), c), ut.pin_cnt(B.app(sg, j)))), F, fg.reads_b(B.app(g, j), wp), pr.sym(B.bool_t(), fg.reads_b(B.app(g, j), wp), F, hrf), B.pair(pr.nat_le(B.zero(), ut.pin_cnt(B.app(sg, j))), ut.pin_cnt(B.app(sg, j)), B.refl_f(B.nat(), ut.pin_cnt(B.app(sg, j))))),
                                            lambda hrt: (
                                                lambda hcw_lt2: pr.transport(
                                                    B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(bool_if(B.nat(), B.zero(), B.nat_lit(1), c), ut.pin_cnt(B.app(sg, j)))),
                                                    T, fg.reads_b(B.app(g, j), wp), pr.sym(B.bool_t(), fg.reads_b(B.app(g, j), wp), T, hrt),
                                                    pr.or_elim(
                                                        B.idf(B.nat(), B.fst(B.snd(B.app(g, j))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(g, j))), wp),
                                                        pr.nat_le(B.nat_lit(1), ut.pin_cnt(B.app(sg, j))),
                                                        B.lam("hu", B.idf(B.nat(), B.fst(B.snd(B.app(g, j))), wp), lambda hu: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(B.nat_lit(1), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), c), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(B.app(sg, j))), B.nat_lit(2)))))), T, ge.lt_b(B.fst(B.snd(B.app(sg, j))), B.nat_lit(2)), pr.sym(B.bool_t(), ge.lt_b(B.fst(B.snd(B.app(sg, j))), B.nat_lit(2)), T, B.app(B.const(fg.d_lt_b_true), B.fst(B.snd(B.app(sg, j))), B.nat_lit(2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), cw, B.fst(B.snd(B.app(sg, j))), pr.sym(B.nat(), B.fst(B.snd(B.app(sg, j))), cw, pr.trans(B.nat(), B.fst(B.snd(B.app(sg, j))), B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wp)), cw, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, u))), B.fst(B.snd(B.app(g, j))), wp, hu), B.app(B.const(ut.d_remap_fst_eq), wp, cw, F))), hcw_lt2))), B.pair(pr.nat_le(B.nat_lit(1), pr.add(B.nat_lit(1), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(B.app(sg, j))), B.nat_lit(2))))), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(B.app(sg, j))), B.nat_lit(2))), B.refl_f(B.nat(), pr.add(B.nat_lit(1), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(B.app(sg, j))), B.nat_lit(2)))))))),
                                                        B.lam("hv", B.idf(B.nat(), B.snd(B.snd(B.app(g, j))), wp), lambda hv: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(B.nat_lit(1), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(B.app(sg, j))), B.nat_lit(2))), bool_if(B.nat(), B.zero(), B.nat_lit(1), c)))), T, ge.lt_b(B.snd(B.snd(B.app(sg, j))), B.nat_lit(2)), pr.sym(B.bool_t(), ge.lt_b(B.snd(B.snd(B.app(sg, j))), B.nat_lit(2)), T, B.app(B.const(fg.d_lt_b_true), B.snd(B.snd(B.app(sg, j))), B.nat_lit(2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), cw, B.snd(B.snd(B.app(sg, j))), pr.sym(B.nat(), B.snd(B.snd(B.app(sg, j))), cw, pr.trans(B.nat(), B.snd(B.snd(B.app(sg, j))), B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wp)), cw, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, u))), B.snd(B.snd(B.app(g, j))), wp, hv), B.app(B.const(ut.d_remap_fst_eq), wp, cw, F))), hcw_lt2))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(1), u)), pr.add(B.nat_lit(1), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(B.app(sg, j))), B.nat_lit(2)))), pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(B.app(sg, j))), B.nat_lit(2))), B.nat_lit(1)), B.app(B.const(pr.nat_add_comm), B.nat_lit(1), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(B.app(sg, j))), B.nat_lit(2)))), B.pair(pr.nat_le(B.nat_lit(1), pr.add(B.nat_lit(1), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(B.app(sg, j))), B.nat_lit(2))))), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(B.app(sg, j))), B.nat_lit(2))), B.refl_f(B.nat(), pr.add(B.nat_lit(1), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.fst(B.snd(B.app(sg, j))), B.nat_lit(2))))))))),
                                                        B.app(B.const(fg.d_reads_b_sound), B.app(g, j), wp, hrt),
                                                    ),
                                                )
                                            )(B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(bool_if(B.nat(), B.zero(), B.nat_lit(1), bv), B.nat_lit(2))), pr.nat_le_const(1, 2), pr.nat_le_const(2, 2), b)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                        s,
                    )
                )(pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), B.app(B.const(rw.d_sub_gates), g, p, b)),
            ),
        )

        # Step helper for `d_kpins_del_const_ge` (flat BVARs -> tiny arena!)
        d_kpins_del_const_step = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("lo", B.nat()), ("j", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, lo, j, g1, g2, k, rw_w, rn: B.arrow(
                    and_f(
                        and_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, j), pr.nat_lt(rw_w, B.nat_lit(2)))),
                        and_f(
                            fg.del_wires_at(pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(g1, B.succ(j)), B.app(g2, j)),
                            pr.nat_le(pr.add(ut.kpins_from(lo, B.succ(j), g1), fg.wcnt(g1, B.succ(j), pr.add(B.nat_lit(2), pr.add(n, k)))), pr.add(ut.kpins_from(k, j, g2), ut.pin_cnt(B.app(g1, k)))),
                        ),
                    ),
                    pr.nat_le(pr.add(ut.kpins_from(lo, B.succ(B.succ(j)), g1), fg.wcnt(g1, B.succ(B.succ(j)), pr.add(B.nat_lit(2), pr.add(n, k)))), pr.add(ut.kpins_from(k, B.succ(j), g2), ut.pin_cnt(B.app(g1, k)))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("lo", B.nat()), ("j", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, lo, j, g1, g2, k, rw_w, rn: B.lam(
                    "hh",
                    and_f(and_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, j), pr.nat_lt(rw_w, B.nat_lit(2)))), and_f(fg.del_wires_at(pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.app(g1, B.succ(j)), B.app(g2, j)), pr.nat_le(pr.add(ut.kpins_from(lo, B.succ(j), g1), fg.wcnt(g1, B.succ(j), pr.add(B.nat_lit(2), pr.add(n, k)))), pr.add(ut.kpins_from(k, j, g2), ut.pin_cnt(B.app(g1, k)))))),
                    lambda hh: (
                        lambda tw, h2tw, pk, hkj: pr.transport(
                            B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(pr.add(ut.kpins_from(lo, B.succ(j), g1), bool_if(B.nat(), ut.pin_cnt(B.app(g1, B.succ(j))), B.zero(), c)), pr.add(fg.wcnt(g1, B.succ(j), tw), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(g1, B.succ(j)), tw)))), pr.add(ut.kpins_from(k, B.succ(j), g2), pk))),
                            F, ge.lt_b(B.succ(j), lo),
                            pr.sym(B.bool_t(), ge.lt_b(B.succ(j), lo), F, B.app(B.const(rw.d_lt_b_false_of_ge), B.succ(j), lo, B.app(B.const(pr.nat_le_trans_d), lo, k, B.succ(j), B.fst(B.fst(hh)), B.app(B.const(pr.nat_le_succ_r_d), k, j, hkj)))),
                            pr.transport(
                                B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(pr.add(ut.kpins_from(lo, B.succ(j), g1), ut.pin_cnt(B.app(g1, B.succ(j)))), pr.add(fg.wcnt(g1, B.succ(j), tw), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(g1, B.succ(j)), tw)))), pr.add(pr.add(ut.kpins_from(k, j, g2), bool_if(B.nat(), ut.pin_cnt(B.app(g2, j)), B.zero(), c)), pk))),
                                F, ge.lt_b(j, k),
                                pr.sym(B.bool_t(), ge.lt_b(j, k), F, B.app(B.const(rw.d_lt_b_false_of_ge), j, k, hkj)),
                                pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(ut.kpins_from(k, j, g2), ut.pin_cnt(B.app(g2, j))), pk))),
                                    pr.add(pr.add(ut.kpins_from(lo, B.succ(j), g1), fg.wcnt(g1, B.succ(j), tw)), pr.add(ut.pin_cnt(B.app(g1, B.succ(j))), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(g1, B.succ(j)), tw)))),
                                    pr.add(pr.add(ut.kpins_from(lo, B.succ(j), g1), ut.pin_cnt(B.app(g1, B.succ(j)))), pr.add(fg.wcnt(g1, B.succ(j), tw), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(g1, B.succ(j)), tw)))),
                                    B.app(B.const(fg.d_add4_swap), ut.kpins_from(lo, B.succ(j), g1), fg.wcnt(g1, B.succ(j), tw), ut.pin_cnt(B.app(g1, B.succ(j))), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(g1, B.succ(j)), tw))),
                                    pr.transport(
                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.add(ut.kpins_from(lo, B.succ(j), g1), fg.wcnt(g1, B.succ(j), tw)), pr.add(ut.pin_cnt(B.app(g1, B.succ(j))), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(g1, B.succ(j)), tw)))), u)),
                                        pr.add(pr.add(ut.kpins_from(k, j, g2), pk), ut.pin_cnt(B.app(g2, j))),
                                        pr.add(pr.add(ut.kpins_from(k, j, g2), ut.pin_cnt(B.app(g2, j))), pk),
                                        B.app(B.const(fg.d_add_rswap), ut.kpins_from(k, j, g2), pk, ut.pin_cnt(B.app(g2, j))),
                                        B.app(
                                            B.const(pr.nat_le_mono_add_d),
                                            pr.add(ut.kpins_from(lo, B.succ(j), g1), fg.wcnt(g1, B.succ(j), tw)), pr.add(ut.kpins_from(k, j, g2), pk),
                                            pr.add(ut.pin_cnt(B.app(g1, B.succ(j))), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(g1, B.succ(j)), tw))), ut.pin_cnt(B.app(g2, j)),
                                            B.snd(B.snd(hh)),
                                            pr.bool_cases_eq(
                                                fg.reads_b(B.app(g1, B.succ(j)), tw),
                                                pr.nat_le(pr.add(ut.pin_cnt(B.app(g1, B.succ(j))), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(g1, B.succ(j)), tw))), ut.pin_cnt(B.app(g2, j))),
                                                lambda hrf: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(ut.pin_cnt(B.app(g1, B.succ(j))), bool_if(B.nat(), B.zero(), B.nat_lit(1), c)), ut.pin_cnt(B.app(g2, j)))), F, fg.reads_b(B.app(g1, B.succ(j)), tw), pr.sym(B.bool_t(), fg.reads_b(B.app(g1, B.succ(j)), tw), F, hrf), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, ut.pin_cnt(B.app(g2, j)))), ut.pin_cnt(B.app(g1, B.succ(j))), pr.add(ut.pin_cnt(B.app(g1, B.succ(j))), B.zero()), pr.sym(B.nat(), pr.add(ut.pin_cnt(B.app(g1, B.succ(j))), B.zero()), ut.pin_cnt(B.app(g1, B.succ(j))), B.app(B.const(rw.d_add_zero_r), ut.pin_cnt(B.app(g1, B.succ(j))))), B.app(B.const(ut.d_pin_cnt_del_mono), tw, rw_w, rn, B.app(g1, B.succ(j)), B.app(g2, j), pair_f(pr.nat_le(B.nat_lit(2), tw), fg.del_wires_at(tw, rw_w, rn, B.app(g1, B.succ(j)), B.app(g2, j)), h2tw, B.fst(B.snd(hh)))))),
                                                lambda hrt: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(pr.add(ut.pin_cnt(B.app(g1, B.succ(j))), bool_if(B.nat(), B.zero(), B.nat_lit(1), c)), ut.pin_cnt(B.app(g2, j)))), T, fg.reads_b(B.app(g1, B.succ(j)), tw), pr.sym(B.bool_t(), fg.reads_b(B.app(g1, B.succ(j)), tw), T, hrt), B.app(B.const(ut.d_pin_cnt_del_gain1), tw, rw_w, rn, B.app(g1, B.succ(j)), B.app(g2, j), pair_f(and_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(rw_w, B.nat_lit(2))), and_f(fg.reads_w(B.app(g1, B.succ(j)), tw), fg.del_wires_at(tw, rw_w, rn, B.app(g1, B.succ(j)), B.app(g2, j))), pair_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(rw_w, B.nat_lit(2)), h2tw, B.snd(B.snd(B.fst(hh)))), pair_f(fg.reads_w(B.app(g1, B.succ(j)), tw), fg.del_wires_at(tw, rw_w, rn, B.app(g1, B.succ(j)), B.app(g2, j)), B.app(B.const(fg.d_reads_b_sound), B.app(g1, B.succ(j)), tw, hrt), B.fst(B.snd(hh)))))),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        )
                    )(pr.add(B.nat_lit(2), pr.add(n, k)), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n, k))), pr.add(n, k), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k)))), ut.pin_cnt(B.app(g1, k)), B.fst(B.snd(B.fst(hh)))),
                ),
            ),
        )
        # `d_kpins_del_const_ge`: Master kpins-gain theorem!
        # `kpins_from lo (succ s1) g1 + wcnt g1 (succ s1) (2+n+k) <= kpins_from k s1 g2 + pin_cnt (g1 k)`
        self.d_kpins_del_const_ge = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, lo, s1, g1, g2, k, rw_w, rn: B.arrow(
                    and_f(
                        and_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, B.nat_lit(2)))),
                        and_f(
                            B.app(B.const(cc.acyclic_d), n, B.succ(s1), g1),
                            and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), ut.pin_cnt(B.app(g1, j)), B.zero()))), fg.del_wire_spec(n, g1, k, rw_w, rn, g2)),
                        ),
                    ),
                    pr.nat_le(pr.add(ut.kpins_from(lo, B.succ(s1), g1), fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k)))), pr.add(ut.kpins_from(k, s1, g2), ut.pin_cnt(B.app(g1, k)))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("lo", B.nat()), ("s1", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, lo, s1, g1, g2, k, rw_w, rn: B.lam(
                    "hh",
                    and_f(and_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, B.nat_lit(2)))), and_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), g1), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(lo, j), pr.nat_lt(j, k)), B.idf(B.nat(), ut.pin_cnt(B.app(g1, j)), B.zero()))), fg.del_wire_spec(n, g1, k, rw_w, rn, g2)))),
                    lambda hh: (
                        lambda tw, pk: B.app(
                            B.nat_rec(
                                B.lam("mv", B.nat(), lambda mv: B.arrow(and_f(pr.nat_le(k, mv), pr.nat_le(mv, s1)), pr.nat_le(pr.add(ut.kpins_from(lo, B.succ(mv), g1), fg.wcnt(g1, B.succ(mv), tw)), pr.add(ut.kpins_from(k, mv, g2), pk)))),
                                B.lam(
                                    "hm0", and_f(pr.nat_le(k, B.zero()), pr.nat_le(B.zero(), s1)),
                                    lambda hm0: (
                                        lambda hk0, hlo0: pr.transport(
                                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(ut.kpins_from(u, B.nat_lit(1), g1), fg.wcnt(g1, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, k)))), pr.add(ut.kpins_from(k, B.zero(), g2), pk))),
                                            B.zero(), lo, pr.sym(B.nat(), lo, B.zero(), hlo0),
                                            pr.transport(
                                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(ut.kpins_from(B.zero(), B.nat_lit(1), g1), fg.wcnt(g1, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, u)))), pr.add(ut.kpins_from(u, B.zero(), g2), ut.pin_cnt(B.app(g1, u))))),
                                                B.zero(), k, pr.sym(B.nat(), k, B.zero(), hk0),
                                                pr.transport(
                                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(ut.pin_cnt(B.app(g1, B.zero())), u), ut.pin_cnt(B.app(g1, B.zero())))),
                                                    B.zero(), fg.wcnt(g1, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))),
                                                    pr.sym(B.nat(), fg.wcnt(g1, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.zero(), B.app(B.const(ut.d_wcnt_zero_of_all_nr), g1, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())), B.lam("m", B.nat(), lambda m: B.lam("hm_lt", pr.nat_lt(m, B.nat_lit(1)), lambda hm_lt: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), fg.reads_b(B.app(g1, u), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), F)), B.zero(), m, pr.sym(B.nat(), m, B.zero(), B.app(B.const(fg.d_le_zero_eq), m, B.app(B.const(pr.nat_le_pred_both_d), m, B.zero(), hm_lt))), B.app(B.const(ut.d_reads_b_false_of_lt), B.app(g1, B.zero()), pr.add(B.nat_lit(2), pr.add(n, B.zero())), B.app(B.fst(B.snd(hh)), B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1)))))))))),
                                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, ut.pin_cnt(B.app(g1, B.zero())))), ut.pin_cnt(B.app(g1, B.zero())), pr.add(ut.pin_cnt(B.app(g1, B.zero())), B.zero()), pr.sym(B.nat(), pr.add(ut.pin_cnt(B.app(g1, B.zero())), B.zero()), ut.pin_cnt(B.app(g1, B.zero())), B.app(B.const(rw.d_add_zero_r), ut.pin_cnt(B.app(g1, B.zero())))), B.app(B.const(pr.nat_le_refl_d), ut.pin_cnt(B.app(g1, B.zero())))),
                                                ),
                                            ),
                                        )
                                    )(B.app(B.const(fg.d_le_zero_eq), k, B.fst(hm0)), B.app(B.const(fg.d_le_zero_eq), lo, B.app(B.const(pr.nat_le_trans_d), lo, k, B.zero(), B.fst(B.fst(hh)), B.fst(hm0)))),
                                ),
                                B.lam(
                                    "j", B.nat(),
                                    lambda j: B.lam(
                                        "ih", B.arrow(and_f(pr.nat_le(k, j), pr.nat_le(j, s1)), pr.nat_le(pr.add(ut.kpins_from(lo, B.succ(j), g1), fg.wcnt(g1, B.succ(j), tw)), pr.add(ut.kpins_from(k, j, g2), pk))),
                                        lambda ih: B.lam(
                                            "hm", and_f(pr.nat_le(k, B.succ(j)), pr.nat_le(B.succ(j), s1)),
                                            lambda hm: pr.or_elim(
                                                B.idf(B.nat(), k, B.succ(j)), not_f(B.idf(B.nat(), k, B.succ(j))),
                                                pr.nat_le(pr.add(ut.kpins_from(lo, B.succ(B.succ(j)), g1), fg.wcnt(g1, B.succ(B.succ(j)), tw)), pr.add(ut.kpins_from(k, B.succ(j), g2), pk)),
                                                B.lam(
                                                    "heq", B.idf(B.nat(), k, B.succ(j)),
                                                    lambda heq: pr.transport(
                                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(ut.kpins_from(lo, B.succ(u), g1), fg.wcnt(g1, B.succ(u), tw)), pr.add(ut.kpins_from(k, u, g2), pk))),
                                                        k, B.succ(j), heq,
                                                        pr.transport(
                                                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(u, fg.wcnt(g1, B.succ(k), tw)), pr.add(ut.kpins_from(k, k, g2), pk))),
                                                            pk, ut.kpins_from(lo, B.succ(k), g1),
                                                            pr.sym(B.nat(), ut.kpins_from(lo, B.succ(k), g1), pk, pr.trans(B.nat(), pr.add(ut.kpins_from(lo, k, g1), bool_if(B.nat(), pk, B.zero(), ge.lt_b(k, lo))), pr.add(B.zero(), bool_if(B.nat(), pk, B.zero(), ge.lt_b(k, lo))), pk, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), pk, B.zero(), ge.lt_b(k, lo)))), ut.kpins_from(lo, k, g1), B.zero(), B.app(B.const(ut.d_kpins_zero_prefix), lo, k, g1, B.fst(B.snd(B.snd(hh))))), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), pk, B.zero(), c)), ge.lt_b(k, lo), F, B.app(B.const(rw.d_lt_b_false_of_ge), k, lo, B.fst(B.fst(hh)))))),
                                                            pr.transport(
                                                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pk, u), pr.add(ut.kpins_from(k, k, g2), pk))),
                                                                B.zero(), fg.wcnt(g1, B.succ(k), tw),
                                                                pr.sym(B.nat(), fg.wcnt(g1, B.succ(k), tw), B.zero(), B.app(B.const(ut.d_wcnt_zero_of_all_nr), g1, B.succ(k), tw, B.lam("m", B.nat(), lambda m: B.lam("hm_lt", pr.nat_lt(m, B.succ(k)), lambda hm_lt: B.app(B.const(ut.d_reads_b_false_of_lt), B.app(g1, m), tw, pair_f(pr.nat_lt(B.fst(B.snd(B.app(g1, m))), tw), pr.nat_lt(B.snd(B.snd(B.app(g1, m))), tw), B.app(B.const(pr.nat_le_trans_d), B.succ(B.fst(B.snd(B.app(g1, m)))), pr.add(B.nat_lit(2), pr.add(n, m)), tw, B.fst(B.app(B.fst(B.snd(hh)), m, B.app(B.const(pr.nat_le_trans_d), B.succ(m), B.succ(k), B.succ(s1), hm_lt, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k, s1, pr.nat_le_const(1, 1), B.fst(B.snd(B.fst(hh))))))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, m), pr.add(n, k), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, m, k, B.app(B.const(pr.nat_le_refl_d), n), B.app(B.const(pr.nat_le_pred_both_d), m, k, hm_lt)))), B.app(B.const(pr.nat_le_trans_d), B.succ(B.snd(B.snd(B.app(g1, m)))), pr.add(B.nat_lit(2), pr.add(n, m)), tw, B.snd(B.app(B.fst(B.snd(hh)), m, B.app(B.const(pr.nat_le_trans_d), B.succ(m), B.succ(k), B.succ(s1), hm_lt, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k, s1, pr.nat_le_const(1, 1), B.fst(B.snd(B.fst(hh))))))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n, m), pr.add(n, k), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n, n, m, k, B.app(B.const(pr.nat_le_refl_d), n), B.app(B.const(pr.nat_le_pred_both_d), m, k, hm_lt)))))))))),
                                                                pr.transport(
                                                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pk, B.zero()), pr.add(u, pk))),
                                                                    B.zero(), ut.kpins_from(k, k, g2),
                                                                    pr.sym(B.nat(), ut.kpins_from(k, k, g2), B.zero(), B.app(B.const(ut.d_kpins_self_zero), k, g2)),
                                                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pk)), pk, pr.add(pk, B.zero()), pr.sym(B.nat(), pr.add(pk, B.zero()), pk, B.app(B.const(rw.d_add_zero_r), pk)), B.app(B.const(pr.nat_le_refl_d), pk)),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                                B.lam(
                                                    "hne", not_f(B.idf(B.nat(), k, B.succ(j))),
                                                    lambda hne: (
                                                        lambda hkj: B.app(
                                                            B.const(d_kpins_del_const_step), n, lo, j, g1, g2, k, rw_w, rn,
                                                            pair_f(
                                                                and_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, j), pr.nat_lt(rw_w, B.nat_lit(2)))),
                                                                and_f(fg.del_wires_at(tw, rw_w, rn, B.app(g1, B.succ(j)), B.app(g2, j)), pr.nat_le(pr.add(ut.kpins_from(lo, B.succ(j), g1), fg.wcnt(g1, B.succ(j), tw)), pr.add(ut.kpins_from(k, j, g2), pk))),
                                                                pair_f(pr.nat_le(lo, k), and_f(pr.nat_le(k, j), pr.nat_lt(rw_w, B.nat_lit(2))), B.fst(B.fst(hh)), pair_f(pr.nat_le(k, j), pr.nat_lt(rw_w, B.nat_lit(2)), hkj, B.snd(B.snd(B.fst(hh))))),
                                                                pair_f(fg.del_wires_at(tw, rw_w, rn, B.app(g1, B.succ(j)), B.app(g2, j)), pr.nat_le(pr.add(ut.kpins_from(lo, B.succ(j), g1), fg.wcnt(g1, B.succ(j), tw)), pr.add(ut.kpins_from(k, j, g2), pk)), B.app(B.snd(B.snd(B.snd(B.snd(hh)))), j, hkj), B.app(ih, pair_f(pr.nat_le(k, j), pr.nat_le(j, s1), hkj, B.app(B.const(pr.nat_le_trans_d), j, B.succ(j), s1, B.app(B.const(rw.d_le_succ_self), j), B.snd(hm))))),
                                                            ),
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
                            pair_f(pr.nat_le(k, s1), pr.nat_le(s1, s1), B.fst(B.snd(B.fst(hh))), B.app(B.const(pr.nat_le_refl_d), s1)),
                        )
                    )(pr.add(B.nat_lit(2), pr.add(n, k)), ut.pin_cnt(B.app(g1, k))),
                ),
            ),
        )
        # Corollary `d_kpins_del_const_self`: `wcnt g1 (succ s1) (2+n+k) <= kpins_from k s1 g2`!
        self.d_kpins_del_const_self = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, g1, g2, k, rw_w, rn: B.arrow(
                    and_f(and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, B.nat_lit(2))), and_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), g1), fg.del_wire_spec(n, g1, k, rw_w, rn, g2))),
                    pr.nat_le(fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), ut.kpins_from(k, s1, g2)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, g1, g2, k, rw_w, rn: B.lam(
                    "hh", and_f(and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, B.nat_lit(2))), and_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), g1), fg.del_wire_spec(n, g1, k, rw_w, rn, g2))),
                    lambda hh: (
                        lambda pk, hk_le_kpins: B.app(
                            B.const(self.d_le_cancel_r), pk, fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), ut.kpins_from(k, s1, g2),
                            B.app(
                                B.const(pr.nat_le_trans_d),
                                pr.add(fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), pk),
                                pr.add(ut.kpins_from(k, B.succ(s1), g1), fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k)))),
                                pr.add(ut.kpins_from(k, s1, g2), pk),
                                pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(ut.kpins_from(k, B.succ(s1), g1), fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k)))))), pr.add(pk, fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k)))), pr.add(fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), pk), B.app(B.const(pr.nat_add_comm), pk, fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k)))), B.app(B.const(pr.nat_le_mono_add_d), pk, ut.kpins_from(k, B.succ(s1), g1), fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), hk_le_kpins, B.app(B.const(pr.nat_le_refl_d), fg.wcnt(g1, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k)))))),
                                B.app(B.const(self.d_kpins_del_const_ge), n, k, s1, g1, g2, k, rw_w, rn, pair_f(and_f(pr.nat_le(k, k), and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, B.nat_lit(2)))), and_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), g1), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(k, j), pr.nat_lt(j, k)), B.idf(B.nat(), ut.pin_cnt(B.app(g1, j)), B.zero()))), fg.del_wire_spec(n, g1, k, rw_w, rn, g2))), pair_f(pr.nat_le(k, k), and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, B.nat_lit(2))), B.app(B.const(pr.nat_le_refl_d), k), B.fst(hh)), pair_f(B.app(B.const(cc.acyclic_d), n, B.succ(s1), g1), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(k, j), pr.nat_lt(j, k)), B.idf(B.nat(), ut.pin_cnt(B.app(g1, j)), B.zero()))), fg.del_wire_spec(n, g1, k, rw_w, rn, g2)), B.fst(B.snd(hh)), pair_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(k, j), pr.nat_lt(j, k)), B.idf(B.nat(), ut.pin_cnt(B.app(g1, j)), B.zero()))), fg.del_wire_spec(n, g1, k, rw_w, rn, g2), B.lam("j", B.nat(), lambda j: B.lam("hj", and_f(pr.nat_le(k, j), pr.nat_lt(j, k)), lambda hj: exfalso_f(B.idf(B.nat(), ut.pin_cnt(B.app(g1, j)), B.zero()), B.app(B.const(ge.d_lt_ne), j, j, B.app(B.const(pr.nat_le_trans_d), B.succ(j), k, j, B.snd(hj), B.fst(hj)), B.refl_f(B.nat(), j))))), B.snd(B.snd(hh)))))),
                            ),
                        )
                    )(
                        ut.pin_cnt(B.app(g1, k)),
                        B.app(
                            B.nat_rec(
                                B.lam("mv", B.nat(), lambda mv: B.arrow(pr.nat_le(k, mv), pr.nat_le(ut.pin_cnt(B.app(g1, k)), ut.kpins_from(k, B.succ(mv), g1)))),
                                B.lam("hk0", pr.nat_le(k, B.zero()), lambda hk0: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(ut.pin_cnt(B.app(g1, u)), ut.kpins_from(u, B.nat_lit(1), g1))), B.zero(), k, pr.sym(B.nat(), k, B.zero(), B.app(B.const(fg.d_le_zero_eq), k, hk0)), B.app(B.const(pr.nat_le_refl_d), ut.pin_cnt(B.app(g1, B.zero()))))),
                                B.lam(
                                    "j", B.nat(),
                                    lambda j: B.lam(
                                        "ih", B.arrow(pr.nat_le(k, j), pr.nat_le(ut.pin_cnt(B.app(g1, k)), ut.kpins_from(k, B.succ(j), g1))),
                                        lambda ih: B.lam(
                                            "hkj", pr.nat_le(k, B.succ(j)),
                                            lambda hkj: pr.or_elim(
                                                B.idf(B.nat(), k, B.succ(j)), not_f(B.idf(B.nat(), k, B.succ(j))),
                                                pr.nat_le(ut.pin_cnt(B.app(g1, k)), ut.kpins_from(k, B.succ(B.succ(j)), g1)),
                                                B.lam("heq", B.idf(B.nat(), k, B.succ(j)), lambda heq: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(ut.pin_cnt(B.app(g1, k)), ut.kpins_from(k, B.succ(u), g1))), k, B.succ(j), heq, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(ut.pin_cnt(B.app(g1, k)), u)), ut.pin_cnt(B.app(g1, k)), ut.kpins_from(k, B.succ(k), g1), pr.sym(B.nat(), ut.kpins_from(k, B.succ(k), g1), ut.pin_cnt(B.app(g1, k)), pr.trans(B.nat(), pr.add(ut.kpins_from(k, k, g1), bool_if(B.nat(), ut.pin_cnt(B.app(g1, k)), B.zero(), ge.lt_b(k, k))), pr.add(B.zero(), bool_if(B.nat(), ut.pin_cnt(B.app(g1, k)), B.zero(), ge.lt_b(k, k))), ut.pin_cnt(B.app(g1, k)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(u, bool_if(B.nat(), ut.pin_cnt(B.app(g1, k)), B.zero(), ge.lt_b(k, k)))), ut.kpins_from(k, k, g1), B.zero(), B.app(B.const(ut.d_kpins_self_zero), k, g1)), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), ut.pin_cnt(B.app(g1, k)), B.zero(), c)), ge.lt_b(k, k), F, B.app(B.const(rw.d_lt_b_false_of_ge), k, k, B.app(B.const(pr.nat_le_refl_d), k))))), B.app(B.const(pr.nat_le_refl_d), ut.pin_cnt(B.app(g1, k)))))),
                                                B.lam("hne", not_f(B.idf(B.nat(), k, B.succ(j))), lambda hne: B.app(B.const(pr.nat_le_trans_d), ut.pin_cnt(B.app(g1, k)), ut.kpins_from(k, B.succ(j), g1), ut.kpins_from(k, B.succ(B.succ(j)), g1), B.app(ih, B.app(B.const(pr.nat_le_pred_both_d), k, j, B.app(B.const(rw.d_lt_of_lt_succ_ne), k, B.succ(j), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k, B.succ(j), pr.nat_le_const(1, 1), hkj), B.app(B.const(rw.d_eq_b_false_of_ne), k, B.succ(j), hne)))), B.pair(pr.nat_le(ut.kpins_from(k, B.succ(j), g1), pr.add(ut.kpins_from(k, B.succ(j), g1), bool_if(B.nat(), ut.pin_cnt(B.app(g1, B.succ(j))), B.zero(), ge.lt_b(B.succ(j), k)))), bool_if(B.nat(), ut.pin_cnt(B.app(g1, B.succ(j))), B.zero(), ge.lt_b(B.succ(j), k)), B.refl_f(B.nat(), pr.add(ut.kpins_from(k, B.succ(j), g1), bool_if(B.nat(), ut.pin_cnt(B.app(g1, B.succ(j))), B.zero(), ge.lt_b(B.succ(j), k))))))),
                                                B.app(B.const(pr.nat_eq_dec_d), k, B.succ(j)),
                                            ),
                                        ),
                                    ),
                                ),
                                s1,
                            ),
                            B.fst(B.fst(hh)),
                        ),
                    ),
                ),
            ),
        )

        # `d_kpins_del_shift_le`: `k <= lo1 -> kpins_from (succ lo1) (succ s2) g1 <= kpins_from lo1 s2 g2` (for Branch 5a-ii!)
        self.d_kpins_del_shift_le = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("lo1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, lo1, s2, g1, g2, k, rw_w, rn: B.arrow(
                    and_f(pr.nat_le(k, lo1), fg.del_wire_spec(n, g1, k, rw_w, rn, g2)),
                    pr.nat_le(ut.kpins_from(B.succ(lo1), B.succ(s2), g1), ut.kpins_from(lo1, s2, g2)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("lo1", B.nat()), ("s2", B.nat()), ("g1", rw.gates_ty), ("g2", rw.gates_ty), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t())],
                lambda n, lo1, s2, g1, g2, k, rw_w, rn: B.lam(
                    "hh", and_f(pr.nat_le(k, lo1), fg.del_wire_spec(n, g1, k, rw_w, rn, g2)),
                    lambda hh: (
                        lambda tw, h2tw: B.nat_rec(
                            B.lam("mv", B.nat(), lambda mv: pr.nat_le(ut.kpins_from(B.succ(lo1), B.succ(mv), g1), ut.kpins_from(lo1, mv, g2))),
                            pr.nat_le_const(0, 0),
                            B.lam(
                                "j", B.nat(),
                                lambda j: B.lam(
                                    "ih", pr.nat_le(ut.kpins_from(B.succ(lo1), B.succ(j), g1), ut.kpins_from(lo1, j, g2)),
                                    lambda ih: B.app(
                                        B.const(pr.nat_le_mono_add_d),
                                        ut.kpins_from(B.succ(lo1), B.succ(j), g1), ut.kpins_from(lo1, j, g2),
                                        bool_if(B.nat(), ut.pin_cnt(B.app(g1, B.succ(j))), B.zero(), ge.lt_b(B.succ(j), B.succ(lo1))),
                                        bool_if(B.nat(), ut.pin_cnt(B.app(g2, j)), B.zero(), ge.lt_b(j, lo1)),
                                        ih,
                                        pr.bool_cases_eq(
                                            ge.lt_b(j, lo1),
                                            pr.nat_le(bool_if(B.nat(), ut.pin_cnt(B.app(g1, B.succ(j))), B.zero(), ge.lt_b(j, lo1)), bool_if(B.nat(), ut.pin_cnt(B.app(g2, j)), B.zero(), ge.lt_b(j, lo1))),
                                            lambda hlf: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(bool_if(B.nat(), ut.pin_cnt(B.app(g1, B.succ(j))), B.zero(), c), bool_if(B.nat(), ut.pin_cnt(B.app(g2, j)), B.zero(), c))), F, ge.lt_b(j, lo1), pr.sym(B.bool_t(), ge.lt_b(j, lo1), F, hlf), B.app(B.const(ut.d_pin_cnt_del_mono), tw, rw_w, rn, B.app(g1, B.succ(j)), B.app(g2, j), pair_f(pr.nat_le(B.nat_lit(2), tw), fg.del_wires_at(tw, rw_w, rn, B.app(g1, B.succ(j)), B.app(g2, j)), h2tw, B.app(B.snd(B.snd(hh)), j, B.app(B.const(pr.nat_le_trans_d), k, lo1, j, B.fst(hh), B.app(B.const(ge.d_lt_b_false_le), j, lo1, hlf)))))),
                                            lambda hlt: pr.transport(B.bool_t(), B.lam("c", B.bool_t(), lambda c: pr.nat_le(bool_if(B.nat(), ut.pin_cnt(B.app(g1, B.succ(j))), B.zero(), c), bool_if(B.nat(), ut.pin_cnt(B.app(g2, j)), B.zero(), c))), T, ge.lt_b(j, lo1), pr.sym(B.bool_t(), ge.lt_b(j, lo1), T, hlt), pr.nat_le_const(0, 0)),
                                        ),
                                    ),
                                ),
                            ),
                            s2,
                        )
                    )(pr.add(B.nat_lit(2), pr.add(n, k)), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n, k))), pr.add(n, k), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k))))),
                ),
            ),
        )

        # `d_ge2_of_ne_lt`: `a < s1 -> b < s1 -> a != b -> Σ s3, s1 = succ(succ s3)`
        self.d_ge2_of_ne_lt = sb.add_import_def(
            B.pis(
                [("s1", B.nat()), ("a", B.nat()), ("b", B.nat())],
                lambda s1, a, b: B.arrow(and_f(pr.nat_lt(a, s1), and_f(pr.nat_lt(b, s1), not_f(B.idf(B.nat(), a, b)))), B.sigma("s3", B.nat(), lambda s3: B.idf(B.nat(), s1, B.succ(B.succ(s3))))),
            ),
            B.lams(
                [("s1", B.nat()), ("a", B.nat()), ("b", B.nat())],
                lambda s1, a, b: B.nat_rec(
                    B.lam("sv", B.nat(), lambda sv: B.arrow(and_f(pr.nat_lt(a, sv), and_f(pr.nat_lt(b, sv), not_f(B.idf(B.nat(), a, b)))), B.sigma("s3", B.nat(), lambda s3: B.idf(B.nat(), sv, B.succ(B.succ(s3)))))),
                    B.lam("hh", and_f(pr.nat_lt(a, B.zero()), and_f(pr.nat_lt(b, B.zero()), not_f(B.idf(B.nat(), a, b)))), lambda hh: exfalso_f(B.sigma("s3", B.nat(), lambda s3: B.idf(B.nat(), B.zero(), B.succ(B.succ(s3)))), B.app(B.const(pr.nat_not_succ_le_zero_d), a, B.fst(hh)))),
                    B.lam(
                        "s2", B.nat(),
                        lambda s2: lam_const(
                            B.arrow(and_f(pr.nat_lt(a, s2), and_f(pr.nat_lt(b, s2), not_f(B.idf(B.nat(), a, b)))), B.sigma("s3", B.nat(), lambda s3: B.idf(B.nat(), s2, B.succ(B.succ(s3))))),
                            B.nat_rec(
                                B.lam("u", B.nat(), lambda u: B.arrow(and_f(pr.nat_lt(a, B.succ(u)), and_f(pr.nat_lt(b, B.succ(u)), not_f(B.idf(B.nat(), a, b)))), B.sigma("s3", B.nat(), lambda s3: B.idf(B.nat(), B.succ(u), B.succ(B.succ(s3)))))),
                                B.lam("hh", and_f(pr.nat_lt(a, B.nat_lit(1)), and_f(pr.nat_lt(b, B.nat_lit(1)), not_f(B.idf(B.nat(), a, b)))), lambda hh: exfalso_f(B.sigma("s3", B.nat(), lambda s3: B.idf(B.nat(), B.nat_lit(1), B.succ(B.succ(s3)))), B.app(B.snd(B.snd(hh)), pr.trans(B.nat(), a, B.zero(), b, B.app(B.const(fg.d_le_zero_eq), a, B.app(B.const(pr.nat_le_pred_both_d), a, B.zero(), B.fst(hh))), pr.sym(B.nat(), b, B.zero(), B.app(B.const(fg.d_le_zero_eq), b, B.app(B.const(pr.nat_le_pred_both_d), b, B.zero(), B.fst(B.snd(hh))))))))),
                                B.lam("s3", B.nat(), lambda s3: lam_const(B.arrow(and_f(pr.nat_lt(a, B.succ(s3)), and_f(pr.nat_lt(b, B.succ(s3)), not_f(B.idf(B.nat(), a, b)))), B.sigma("s4", B.nat(), lambda s4: B.idf(B.nat(), B.succ(s3), B.succ(B.succ(s4))))), lam_const(and_f(pr.nat_lt(a, B.succ(B.succ(s3))), and_f(pr.nat_lt(b, B.succ(B.succ(s3))), not_f(B.idf(B.nat(), a, b)))), B.pair(B.sigma("s4", B.nat(), lambda s4: B.idf(B.nat(), B.succ(B.succ(s3)), B.succ(B.succ(s4)))), s3, B.refl_f(B.nat(), B.succ(B.succ(s3))))))),
                                s2,
                            ),
                        ),
                    ),
                    s1,
                ),
            ),
        )

        # `swap_op`: swaps the two arguments of an `OpB2`, preserves `U2`!
        self.swap_op = lambda op: pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), B.fst(B.fst(op)), B.fst(B.snd(op))), pair_f(B.bool_t(), B.bool_t(), B.snd(B.fst(op)), B.snd(B.snd(op))))
        self.d_swap_op_eval = sb.add_import_def(
            B.pis([("op", cc.op_b2_ty), ("a", B.bool_t()), ("b", B.bool_t())], lambda op, a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), self.swap_op(op), a, b), B.app(B.const(cc.eval_b2), op, b, a))),
            B.lams(
                [("op", cc.op_b2_ty), ("a", B.bool_t()), ("b", B.bool_t())],
                lambda op, a, b: B.bool_rec(
                    B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), self.swap_op(op), av, b), B.app(B.const(cc.eval_b2), op, b, av))),
                    B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), self.swap_op(op), F, bv), B.app(B.const(cc.eval_b2), op, bv, F))), B.refl_f(B.bool_t(), B.fst(B.fst(op))), B.refl_f(B.bool_t(), B.fst(B.snd(op))), b),
                    B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), self.swap_op(op), T, bv), B.app(B.const(cc.eval_b2), op, bv, T))), B.refl_f(B.bool_t(), B.snd(B.fst(op))), B.refl_f(B.bool_t(), B.snd(B.snd(op))), b),
                    a,
                ),
            ),
        )
        self.d_swap_op_u2 = sb.add_import_def(
            B.pi("op", cc.op_b2_ty, lambda op: B.arrow(B.app(B.const(cc.basis_u2_d), op), B.app(B.const(cc.basis_u2_d), self.swap_op(op)))),
            B.lam(
                "op", cc.op_b2_ty,
                lambda op: B.lam(
                    "hu2", B.app(B.const(cc.basis_u2_d), op),
                    lambda hu2: pair_f(
                        not_f(B.idf(cc.op_b2_ty, self.swap_op(op), cc.op_xor)),
                        not_f(B.idf(cc.op_b2_ty, self.swap_op(op), cc.op_xnor)),
                        B.lam("h", B.idf(cc.op_b2_ty, self.swap_op(op), cc.op_xor), lambda h: B.app(B.fst(hu2), pr.cong(cc.op_b2_ty, cc.op_b2_ty, B.lam("o", cc.op_b2_ty, self.swap_op), self.swap_op(op), cc.op_xor, h))),
                        B.lam("h", B.idf(cc.op_b2_ty, self.swap_op(op), cc.op_xnor), lambda h: B.app(B.snd(hu2), pr.cong(cc.op_b2_ty, cc.op_b2_ty, B.lam("o", cc.op_b2_ty, self.swap_op), self.swap_op(op), cc.op_xnor, h))),
                    ),
                ),
            ),
        )

        # `d_sub_computes`: `Computes (succ n1) s C f -> ... -> Computes n1 s C1 (restrict_fn f p b)`
        self.d_sub_computes = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda n1, s, p, b, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), s),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, s),
                        lambda C1: B.arrow(
                            pr.nat_lt(p, B.succ(n1)),
                            B.arrow(
                                B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, b)),
                                B.arrow(
                                    B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, B.fst(B.snd(C))))),
                                    B.arrow(cc.computes(B.succ(n1), s, C, f), cc.computes(n1, s, C1, hm.restrict_fn(f, p, b))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s", B.nat()), ("p", B.nat()), ("b", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda n1, s, p, b, f: B.lam(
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
                                        "hcomp", cc.computes(B.succ(n1), s, C, f),
                                        lambda hcomp: B.lam(
                                            "x", cc.assign_ty,
                                            lambda x: pr.trans(
                                                B.bool_t(),
                                                cc.eval_circuit(n1, s, C1, x),
                                                cc.eval_circuit(B.succ(n1), s, C, B.app(B.const(rw.d_insert_bit), x, p, b)),
                                                B.app(f, B.app(B.const(rw.d_insert_bit), x, p, b)),
                                                B.app(B.const(ut.d_eval_of_sub_eq), n1, s, p, b, C, C1, hp, hfst, how, x),
                                                B.app(hcomp, B.app(B.const(rw.d_insert_bit), x, p, b)),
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
        # `d_sub_eval_gate_const`: if `eval_table (succ n1) (fst C) (insert_bit x p b) (succ k) (2+succ n1+k) = cg` for all `x`,
        # then in `C1 = sub C p b`, `eval_table n1 (fst C1) x (succ k) (2+n1+k) = d_eval_wn (eval_table n1 (fst C1) x k) (bool_if 0 1 cg) F`!
        self.d_sub_eval_gate_const = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s", B.nat()), ("k", B.nat()), ("p", B.nat()), ("b", B.bool_t()), ("cg", B.bool_t())],
                lambda n1, s, k, p, b, cg: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), s),
                    lambda C: B.pi(
                        "g1", rw.gates_ty,
                        lambda g1: B.arrow(
                            and_f(and_f(pr.nat_lt(p, B.succ(n1)), pr.nat_lt(k, s)), B.idf(rw.gates_ty, g1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, b))),
                            B.arrow(
                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), B.app(B.const(rw.d_insert_bit), x, p, b), B.succ(k), pr.add(B.nat_lit(2), pr.add(B.succ(n1), k))), cg)),
                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, g1, x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n1, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, g1, x, k), bool_if(B.nat(), B.zero(), B.nat_lit(1), cg), F))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s", B.nat()), ("k", B.nat()), ("p", B.nat()), ("b", B.bool_t()), ("cg", B.bool_t())],
                lambda n1, s, k, p, b, cg: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), s),
                    lambda C: B.lam(
                        "g1", rw.gates_ty,
                        lambda g1: B.lam(
                            "hh", and_f(and_f(pr.nat_lt(p, B.succ(n1)), pr.nat_lt(k, s)), B.idf(rw.gates_ty, g1, B.app(B.const(rw.d_sub_gates), B.fst(C), p, b))),
                            lambda hh: B.lam(
                                "hcg", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), B.app(B.const(rw.d_insert_bit), x, p, b), B.succ(k), pr.add(B.nat_lit(2), pr.add(B.succ(n1), k))), cg)),
                                lambda hcg: B.lam(
                                    "x", cc.assign_ty,
                                    lambda x: (
                                        lambda w1, w_old, sg, cw_cg, h2p_lt: (
                                            lambda hrm_w, hacyc_k, hw_lt_k: pr.trans(
                                                B.bool_t(),
                                                B.app(B.const(cc.eval_table_d), n1, g1, x, B.succ(k), w1),
                                                cg,
                                                B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, g1, x, k), cw_cg, F),
                                                pr.trans(
                                                    B.bool_t(),
                                                    B.app(B.const(cc.eval_table_d), n1, g1, x, B.succ(k), w1),
                                                    B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), B.app(B.const(rw.d_insert_bit), x, p, b), B.succ(k), w_old),
                                                    cg,
                                                    pr.trans(
                                                        B.bool_t(),
                                                        B.app(B.const(cc.eval_table_d), n1, g1, x, B.succ(k), w1),
                                                        B.app(B.const(cc.eval_table_d), n1, sg, x, B.succ(k), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, w_old))),
                                                        B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), B.app(B.const(rw.d_insert_bit), x, p, b), B.succ(k), w_old),
                                                        pr.trans(
                                                            B.bool_t(),
                                                            B.app(B.const(cc.eval_table_d), n1, g1, x, B.succ(k), w1),
                                                            B.app(B.const(cc.eval_table_d), n1, sg, x, B.succ(k), w1),
                                                            B.app(B.const(cc.eval_table_d), n1, sg, x, B.succ(k), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, w_old))),
                                                            pr.cong(rw.gates_ty, B.bool_t(), B.lam("gs", rw.gates_ty, lambda gs: B.app(B.const(cc.eval_table_d), n1, gs, x, B.succ(k), w1)), g1, sg, B.snd(hh)),
                                                            pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n1, sg, x, B.succ(k), u)), w1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, w_old)), pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, w_old)), w1, hrm_w)),
                                                        ),
                                                        B.app(
                                                            B.const(rw.d_sub_eval),
                                                            pair_f(B.prod(B.nat(), cc.assign_ty), B.prod(rw.gates_ty, B.prod(B.nat(), B.bool_t())), pair_f(B.nat(), cc.assign_ty, n1, x), pair_f(rw.gates_ty, B.prod(B.nat(), B.bool_t()), B.fst(C), pair_f(B.nat(), B.bool_t(), p, b))),
                                                            B.succ(k), w_old,
                                                            pair_f(pr.nat_lt(p, B.succ(n1)), and_f(B.app(B.const(cc.acyclic_d), B.succ(n1), B.succ(k), B.fst(C)), pr.nat_lt(w_old, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k))))), B.fst(B.fst(hh)), pair_f(B.app(B.const(cc.acyclic_d), B.succ(n1), B.succ(k), B.fst(C)), pr.nat_lt(w_old, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k)))), hacyc_k, hw_lt_k)),
                                                        ),
                                                    ),
                                                    B.app(hcg, x),
                                                ),
                                                B.bool_rec(
                                                    B.lam("cv", B.bool_t(), lambda cv: B.idf(B.bool_t(), cv, B.app(B.const(cc.eval_table_d), n1, g1, x, k, bool_if(B.nat(), B.zero(), B.nat_lit(1), cv)))),
                                                    pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, g1, x, k, B.zero()), F, B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n1, pair_f(rw.gates_ty, cc.assign_ty, g1, x)), B.zero(), k, B.zero(), B.pair(pr.nat_le(B.zero(), k), k, B.refl_f(B.nat(), k)), B.pair(pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.succ(pr.add(n1, B.zero())), B.refl_f(B.nat(), B.succ(B.succ(pr.add(n1, B.zero()))))))),
                                                    pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, g1, x, k, B.nat_lit(1)), T, B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n1, pair_f(rw.gates_ty, cc.assign_ty, g1, x)), B.zero(), k, B.nat_lit(1), B.pair(pr.nat_le(B.zero(), k), k, B.refl_f(B.nat(), k)), B.pair(pr.nat_lt(B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), pr.add(n1, B.zero()), B.refl_f(B.nat(), B.succ(B.succ(pr.add(n1, B.zero()))))))),
                                                    cg,
                                                ),
                                            )
                                        )(
                                            B.app(B.const(fg.d_remap_fst_succ_ge), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), b), F, w1, h2p_lt),
                                            B.lam("j", B.nat(), lambda j: B.lam("hj", pr.nat_lt(j, B.succ(k)), lambda hj: B.app(B.fst(B.snd(B.snd(C))), j, B.app(B.const(pr.nat_le_trans_d), B.succ(j), B.succ(k), s, hj, B.snd(B.fst(hh)))))),
                                            pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(w_old, u)), B.succ(w_old), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k))), B.succ(w_old), B.app(B.const(ut.d_add_succ_r_2), B.succ(n1), k)), B.app(B.const(pr.nat_le_refl_d), B.succ(w_old))),
                                        )
                                    )(
                                        pr.add(B.nat_lit(2), pr.add(n1, k)),
                                        pr.add(B.nat_lit(2), pr.add(B.succ(n1), k)),
                                        B.app(B.const(rw.d_sub_gates), B.fst(C), p, b),
                                        bool_if(B.nat(), B.zero(), B.nat_lit(1), cg),
                                        B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), p, pr.add(n1, k), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_trans_d), p, n1, pr.add(n1, k), B.app(B.const(pr.nat_le_pred_both_d), p, n1, B.fst(B.fst(hh))), B.pair(pr.nat_le(n1, pr.add(n1, k)), k, B.refl_f(B.nat(), pr.add(n1, k))))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # ------------------------------------------------------------------
        # 5. Flat Shared `ihs` Deletion Worker (`d_del_ihs_body` + `d_del_ihs_go`)
        #    Used by Pre-pass 2 (wire-deg & op-deg) AND Branch 3a Right!
        # ------------------------------------------------------------------
        d_del_ihs_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("out_neg", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, k, rw_w, rn, out_neg, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        self.p_u2_at_s(d, n, A17, D, s1),
                        B.arrow(
                            and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                            B.arrow(
                                and_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f)),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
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
                                                        pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D)),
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
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("out_neg", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, k, rw_w, rn, out_neg, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", self.p_u2_at_s(d, n, A17, D, s1),
                        lambda ihs: B.lam(
                            "hh_del", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                            lambda hh_del: B.lam(
                                "hfc", and_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f)),
                                lambda hfc: B.lam(
                                    "heq_k", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    lambda heq_k: B.lam(
                                        "C2", cc.circuit_ty(n, s1),
                                        lambda C2: B.lam(
                                            "dws", fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)),
                                            lambda dws: B.lam(
                                                "how2", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C))))),
                                                lambda how2: B.lam(
                                                    "hu2_2", cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2),
                                                    lambda hu2_2: B.lam(
                                                        "hev2", B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn)), B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), bool_xor(out_neg, cc.eval_circuit(n, B.succ(s1), C, x))))),
                                                        lambda hev2: B.app(
                                                            B.const(self.d_ihs_arith), A17, D, s1, fg.fge2(n, B.succ(s1), B.fst(C)), fg.fge2(n, s1, B.fst(C2)),
                                                            pair_f(
                                                                pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), s1), fg.fge2(n, s1, B.fst(C2))), D)),
                                                                pr.nat_le(fg.fge2(n, s1, B.fst(C2)), pr.add(fg.fge2(n, B.succ(s1), B.fst(C)), B.nat_lit(1))),
                                                                B.app(ihs, ut.xor_fn(out_neg, f), C2, B.app(B.const(ut.d_h2mixed_xor), d, n, out_neg, f, B.fst(hfc)), hu2_2, B.app(B.const(ut.d_comp_of_hev2), n, s1, k, rw_w, rn, out_neg, f, C, C2, B.snd(hfc), heq_k, hev2)),
                                                                B.app(B.const(fg.d_fge2_del_any), n, s1, B.fst(C), B.fst(C2), k, rw_w, rn, pair_f(pr.nat_le(k, s1), fg.del_wire_spec(n, B.fst(C), k, rw_w, rn, B.fst(C2)), B.fst(hh_del), dws)),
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
        self.d_del_ihs_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, k, rw_w, rn, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        self.p_u2_at_s(d, n, A17, D, s1),
                        B.arrow(
                            and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                            B.arrow(
                                and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f))),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, k, rw_w, rn, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", self.p_u2_at_s(d, n, A17, D, s1),
                        lambda ihs: B.lam(
                            "hh_del", and_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, pr.add(B.nat_lit(2), pr.add(n, k)))),
                            lambda hh_del: B.lam(
                                "hc", and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f))),
                                lambda hc: B.lam(
                                    "heq_k", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), rw_w, rn))),
                                    lambda heq_k: B.app(
                                        B.const(ut.d_with_del_ckt), n, s1, k, rw_w, rn, C, hh_del, B.fst(B.snd(hc)),
                                        pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D)),
                                        B.app(B.const(d_del_ihs_body), d, n, A17, D, s1, k, rw_w, rn, B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), rw_w, rn, B.fst(B.snd(C)))), f, C, ihs, hh_del, pair_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f), B.fst(hc), B.snd(B.snd(hc))), heq_k),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

    def _init_prepasses(self) -> None:
        sb, pr, cc, ge, rw, hm, fg, ut, gt = (
            self.sb, self.pr, self.cc, self.ge, self.rw, self.hm, self.fg, self.ut, self.gt
        )
        F, T = B.false_v(), B.true_v()

        # ------------------------------------------------------------------
        # Pre-pass 1 (Dead Gate): eliminates any gate `k` with `2+n+k != out_w` and `wcnt = 0` via `ihs`,
        # else delivers `AllLiveFrom 0 n (succ s1) C` to continuation `cont`!
        # ------------------------------------------------------------------
        d_prepass1_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, k, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        self.p_u2_at_s(d, n, A17, D, s1),
                        B.arrow(
                            and_f(pr.nat_le(k, s1), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero())),
                            B.arrow(
                                and_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f)),
                                B.pi(
                                    "C2", cc.circuit_ty(n, s1),
                                    lambda C2: B.arrow(
                                        fg.del_wire_spec(n, B.fst(C), k, B.zero(), F, B.fst(C2)),
                                        B.arrow(
                                            B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C))))),
                                            B.arrow(
                                                cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2),
                                                B.arrow(
                                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), cc.eval_circuit(n, B.succ(s1), C, x))),
                                                    pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D)),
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
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, k, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", self.p_u2_at_s(d, n, A17, D, s1),
                        lambda ihs: B.lam(
                            "hkw", and_f(pr.nat_le(k, s1), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero())),
                            lambda hkw: B.lam(
                                "hfc", and_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f)),
                                lambda hfc: B.lam(
                                    "C2", cc.circuit_ty(n, s1),
                                    lambda C2: B.lam(
                                        "dws", fg.del_wire_spec(n, B.fst(C), k, B.zero(), F, B.fst(C2)),
                                        lambda dws: B.lam(
                                            "how2", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n, k)), B.zero(), F, B.fst(B.snd(C))))),
                                            lambda how2: B.lam(
                                                "hu2_2", cc.in_basis(n, s1, B.const(cc.basis_u2_d), C2),
                                                lambda hu2_2: B.lam(
                                                    "hdead2", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(n, s1, C2, x), cc.eval_circuit(n, B.succ(s1), C, x))),
                                                    lambda hdead2: B.app(
                                                        B.const(self.d_ihs_arith), A17, D, s1, fg.fge2(n, B.succ(s1), B.fst(C)), fg.fge2(n, s1, B.fst(C2)),
                                                        pair_f(
                                                            pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), s1), fg.fge2(n, s1, B.fst(C2))), D)),
                                                            pr.nat_le(fg.fge2(n, s1, B.fst(C2)), pr.add(fg.fge2(n, B.succ(s1), B.fst(C)), B.nat_lit(1))),
                                                            B.app(ihs, f, C2, B.fst(hfc), hu2_2, B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(n, s1, C2, x), cc.eval_circuit(n, B.succ(s1), C, x), B.app(f, x), B.app(hdead2, x), B.app(B.snd(hfc), x)))),
                                                            B.app(B.const(fg.d_fge2_del_any), n, s1, B.fst(C), B.fst(C2), k, B.zero(), F, pair_f(pr.nat_le(k, s1), fg.del_wire_spec(n, B.fst(C), k, B.zero(), F, B.fst(C2)), B.fst(hkw), dws)),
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
        self.d_prepass1 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        self.p_u2_at_s(d, n, A17, D, s1),
                        B.arrow(
                            and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f))),
                            B.arrow(
                                B.arrow(ut.all_live_from(B.zero(), n, B.succ(s1), C), pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))),
                                pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", self.p_u2_at_s(d, n, A17, D, s1),
                        lambda ihs: B.lam(
                            "hc", and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f))),
                            lambda hc: B.lam(
                                "cont", B.arrow(ut.all_live_from(B.zero(), n, B.succ(s1), C), pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))),
                                lambda cont: (
                                    lambda pred, goal_ty: pr.or_elim(
                                        B.sigma("k", B.nat(), lambda k: and_f(pr.nat_lt(k, B.succ(s1)), B.idf(B.bool_t(), B.app(pred, k), T))),
                                        B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, B.succ(s1)), B.idf(B.bool_t(), B.app(pred, k), F))),
                                        goal_ty,
                                        B.lam(
                                            "hex", B.sigma("k", B.nat(), lambda k: and_f(pr.nat_lt(k, B.succ(s1)), B.idf(B.bool_t(), B.app(pred, k), T))),
                                            lambda hex: (
                                                lambda k, hk_lt, hpt: (
                                                    lambda tw, hks, hne_out, hwc0: B.app(
                                                        B.const(ut.d_with_del_dead_ckt), n, s1, k, C, hks,
                                                        pair_f(ut.unread_after(n, B.fst(C), s1, k), not_f(B.idf(B.nat(), B.fst(B.snd(C)), tw)), B.lam("j", B.nat(), lambda j: B.lam("hj", and_f(pr.nat_le(B.succ(k), j), pr.nat_lt(j, B.succ(s1))), lambda hj: B.app(B.const(ut.d_wcnt_zero_no_reader), B.fst(C), B.succ(s1), tw, hwc0, j, B.snd(hj)))), hne_out),
                                                        B.fst(B.snd(hc)), goal_ty,
                                                        B.app(B.const(d_prepass1_body), d, n, A17, D, s1, k, f, C, ihs, pair_f(pr.nat_le(k, s1), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), tw), B.zero()), hks, hwc0), pair_f(hm.is_h2mixed(d, n, f), cc.computes(n, B.succ(s1), C, f), B.fst(hc), B.snd(B.snd(hc)))),
                                                    )
                                                )(
                                                    pr.add(B.nat_lit(2), pr.add(n, k)),
                                                    B.app(B.const(pr.nat_le_pred_both_d), k, s1, hk_lt),
                                                    B.lam("heq", B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k))), lambda heq: pr.false_ne_true(pr.trans(B.bool_t(), F, B.app(pred, k), T, pr.sym(B.bool_t(), B.app(pred, k), F, pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_and(bool_not(c), pr.eq_b(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero()))), pr.eq_b(pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C))), T, pr.trans(B.bool_t(), pr.eq_b(pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C))), pr.eq_b(B.fst(B.snd(C)), B.fst(B.snd(C))), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: pr.eq_b(u, B.fst(B.snd(C)))), pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C)), pr.sym(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(n, k)), heq)), B.app(B.const(pr.nat_eq_b_refl_d), B.fst(B.snd(C)))))), hpt))),
                                                    B.app(B.const(pr.nat_eq_b_sound_d), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero(), pr.bool_cases_eq(pr.eq_b(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero()), B.idf(B.bool_t(), pr.eq_b(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero()), T), lambda hwf: exfalso_f(B.idf(B.bool_t(), pr.eq_b(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero()), T), pr.false_ne_true(pr.trans(B.bool_t(), F, B.app(pred, k), T, pr.sym(B.bool_t(), B.app(pred, k), F, pr.trans(B.bool_t(), B.app(pred, k), bool_and(bool_not(pr.eq_b(pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C)))), F), F, pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_and(bool_not(pr.eq_b(pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C)))), c)), pr.eq_b(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero()), F, hwf), B.bool_rec(B.lam("a", B.bool_t(), lambda a: B.idf(B.bool_t(), bool_and(a, F), F)), B.refl_f(B.bool_t(), F), B.refl_f(B.bool_t(), F), bool_not(pr.eq_b(pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C))))))), hpt))), lambda hwt: hwt)),
                                                )
                                            )(B.fst(hex), B.fst(B.snd(hex)), B.snd(B.snd(hex))),
                                        ),
                                        B.lam(
                                            "hall", B.pi("k", B.nat(), lambda k: B.arrow(pr.nat_lt(k, B.succ(s1)), B.idf(B.bool_t(), B.app(pred, k), F))),
                                            lambda hall: B.app(
                                                cont,
                                                B.lam(
                                                    "k", B.nat(),
                                                    lambda k: B.lam(
                                                        "hk", and_f(pr.nat_le(B.zero(), k), and_f(pr.nat_lt(k, B.succ(s1)), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C)))))),
                                                        lambda hk: (
                                                            lambda wc: B.app(
                                                                B.nat_rec(
                                                                    B.lam("w", B.nat(), lambda w: B.arrow(B.idf(B.nat(), wc, w), pr.nat_le(B.nat_lit(1), w))),
                                                                    B.lam("hw0", B.idf(B.nat(), wc, B.zero()), lambda hw0: exfalso_f(pr.nat_le(B.nat_lit(1), B.zero()), pr.true_ne_false(pr.trans(B.bool_t(), T, B.app(pred, k), F, pr.sym(B.bool_t(), B.app(pred, k), T, pr.trans(B.bool_t(), B.app(pred, k), bool_and(T, pr.eq_b(wc, B.zero())), T, pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_and(bool_not(c), pr.eq_b(wc, B.zero()))), pr.eq_b(pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C))), F, B.app(B.const(rw.d_eq_b_false_of_ne), pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C)), B.snd(B.snd(hk)))), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: pr.eq_b(u, B.zero())), wc, B.zero(), hw0))), B.app(hall, k, B.fst(B.snd(hk))))))),
                                                                    B.lam("w1", B.nat(), lambda w1: lam_const(B.arrow(B.idf(B.nat(), wc, w1), pr.nat_le(B.nat_lit(1), w1)), lam_const(B.idf(B.nat(), wc, B.succ(w1)), B.pair(pr.nat_le(B.nat_lit(1), B.succ(w1)), w1, B.refl_f(B.nat(), B.succ(w1)))))),
                                                                    wc,
                                                                ),
                                                                B.refl_f(B.nat(), wc),
                                                            )
                                                        )(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k)))),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        B.app(B.const(ge.d_dec_exists_lt), B.succ(s1), pred),
                                    )
                                )(
                                    B.lam("k", B.nat(), lambda k: bool_and(bool_not(pr.eq_b(pr.add(B.nat_lit(2), pr.add(n, k)), B.fst(B.snd(C)))), pr.eq_b(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n, k))), B.zero()))),
                                    pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # ------------------------------------------------------------------
        # Pre-pass 2 (Degenerate Gate): scans `0..s1` for wire-deg (`u<2 \/ v<2 \/ u==v`) or op-deg (`deg_op_ty op`),
        # eliminates via `d_del_ihs_go` -> `ihs`, else delivers `all_nondeg n (succ s1) C`!
        # ------------------------------------------------------------------
        # Tiny helpers for `deg_op_ty` -> `(pick4 u v idx < 2+n+k)` and `heq_k`:
        d_pick4_lt = sb.add_import_def(
            B.pis(
                [("u", B.nat()), ("v", B.nat()), ("idx", B.nat()), ("lim", B.nat())],
                lambda u, v, idx, lim: B.arrow(and_f(pr.nat_le(B.nat_lit(2), lim), and_f(pr.nat_lt(u, lim), pr.nat_lt(v, lim))), pr.nat_lt(B.app(B.const(hm.d_pick4), u, v, idx), lim)),
            ),
            B.lams(
                [("u", B.nat()), ("v", B.nat()), ("idx", B.nat()), ("lim", B.nat())],
                lambda u, v, idx, lim: B.lam(
                    "hh", and_f(pr.nat_le(B.nat_lit(2), lim), and_f(pr.nat_lt(u, lim), pr.nat_lt(v, lim))),
                    lambda hh: B.nat_rec(
                        B.lam("i", B.nat(), lambda i: pr.nat_lt(B.app(B.const(hm.d_pick4), u, v, i), lim)),
                        B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.nat_lit(2), lim, pr.nat_le_const(1, 2), B.fst(hh)),
                        B.lam("i1", B.nat(), lambda i1: lam_const(pr.nat_lt(B.app(B.const(hm.d_pick4), u, v, i1), lim), B.nat_rec(B.lam("i2", B.nat(), lambda i2: pr.nat_lt(B.app(B.const(hm.d_pick4), u, v, B.succ(i2)), lim)), B.fst(hh), B.lam("i2", B.nat(), lambda i2: lam_const(pr.nat_lt(B.app(B.const(hm.d_pick4), u, v, B.succ(i2)), lim), B.nat_rec(B.lam("i3", B.nat(), lambda i3: pr.nat_lt(B.app(B.const(hm.d_pick4), u, v, B.succ(B.succ(i3))), lim)), B.fst(B.snd(hh)), B.lam("_i3", B.nat(), lambda _i3: lam_const(pr.nat_lt(B.app(B.const(hm.d_pick4), u, v, B.succ(B.succ(_i3))), lim), B.snd(B.snd(hh)))), i2))), i1))),
                        idx,
                    ),
                ),
            ),
        )
        d_deg_op_eval_at_k = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("idx", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, idx, rn: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        B.pis([("tbl", B.arrow(B.nat(), B.bool_t())), ("u", B.nat()), ("v", B.nat())], lambda tbl, u, v: B.arrow(and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), k)), B.app(tbl, u), B.app(tbl, v)), B.app(B.const(rw.d_eval_wn), tbl, B.app(B.const(hm.d_pick4), u, v, idx), rn)))),
                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), B.app(B.const(hm.d_pick4), B.fst(B.snd(B.app(B.fst(C), k))), B.snd(B.snd(B.app(B.fst(C), k))), idx), rn))),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("k", B.nat()), ("idx", B.nat()), ("rn", B.bool_t())],
                lambda n, s1, k, idx, rn: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hdeg", B.pis([("tbl", B.arrow(B.nat(), B.bool_t())), ("u", B.nat()), ("v", B.nat())], lambda tbl, u, v: B.arrow(and_f(B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T)), B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), k)), B.app(tbl, u), B.app(tbl, v)), B.app(B.const(rw.d_eval_wn), tbl, B.app(B.const(hm.d_pick4), u, v, idx), rn)))),
                        lambda hdeg: B.lam(
                            "x", cc.assign_ty,
                            lambda x: (
                                lambda gk, tw, tbl, ctx: pr.trans(
                                    B.bool_t(),
                                    B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k), tw),
                                    B.app(B.const(cc.eval_b2), B.fst(gk), B.app(tbl, B.fst(B.snd(gk))), B.app(tbl, B.snd(B.snd(gk)))),
                                    B.app(B.const(rw.d_eval_wn), tbl, B.app(B.const(hm.d_pick4), B.fst(B.snd(gk)), B.snd(B.snd(gk)), idx), rn),
                                    pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(tbl, tw), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(tbl, B.fst(B.snd(gk))), B.app(tbl, B.snd(B.snd(gk)))), c)), pr.eq_b(tw, tw), T, B.app(B.const(pr.nat_eq_b_refl_d), tw)),
                                    B.app(
                                        hdeg, tbl, B.fst(B.snd(gk)), B.snd(B.snd(gk)),
                                        pair_f(
                                            B.idf(B.bool_t(), B.app(tbl, B.zero()), F), B.idf(B.bool_t(), B.app(tbl, B.nat_lit(1)), T),
                                            B.app(B.const(rw.d_eval_table_mono), ctx, B.zero(), k, B.zero(), B.pair(pr.nat_le(B.zero(), k), k, B.refl_f(B.nat(), k)), B.pair(pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.succ(pr.add(n, B.zero())), B.refl_f(B.nat(), B.succ(B.succ(pr.add(n, B.zero())))))),
                                            B.app(B.const(rw.d_eval_table_mono), ctx, B.zero(), k, B.nat_lit(1), B.pair(pr.nat_le(B.zero(), k), k, B.refl_f(B.nat(), k)), B.pair(pr.nat_lt(B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), pr.add(n, B.zero()), B.refl_f(B.nat(), B.succ(B.succ(pr.add(n, B.zero())))))),
                                        ),
                                    ),
                                )
                            )(B.app(B.fst(C), k), pr.add(B.nat_lit(2), pr.add(n, k)), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), x))),
                        ),
                    ),
                ),
            ),
        )

        # Scan `0..m` (`m <= succ s1`) for any degenerate gate via tiny `d_check_gate_nd`!
        d_deg_gate_ty = sb.add_import_def(
            B.arrow(cc.gate_ty, B.sort_f(0)),
            B.lam(
                "g", cc.gate_ty,
                lambda g: or_f(
                    or_f(pr.nat_lt(B.fst(B.snd(g)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g)), B.snd(B.snd(g))))),
                    B.app(B.const(hm.d_deg_op_ty), B.fst(g)),
                ),
            ),
        )
        deg_gate = lambda g: B.app(B.const(d_deg_gate_ty), g)
        d_check_gate_nd = sb.add_import_def(
            B.pi("g", cc.gate_ty, lambda g: B.arrow(B.app(B.const(cc.basis_u2_d), B.fst(g)), or_f(deg_gate(g), self.nondeg_gate(g)))),
            B.lam(
                "g", cc.gate_ty,
                lambda g: B.lam(
                    "hu2", B.app(B.const(cc.basis_u2_d), B.fst(g)),
                    lambda hu2: (
                        lambda op, u, v, res_ty, wd_ty, od_ty: pr.bool_cases_eq(
                            ge.lt_b(u, B.nat_lit(2)), res_ty,
                            lambda huf: pr.bool_cases_eq(
                                ge.lt_b(v, B.nat_lit(2)), res_ty,
                                lambda hvf: pr.or_elim(
                                    B.idf(B.nat(), u, v), not_f(B.idf(B.nat(), u, v)), res_ty,
                                    B.lam("heq", B.idf(B.nat(), u, v), lambda heq: inl_f(deg_gate(g), self.nondeg_gate(g), inl_f(wd_ty, od_ty, inr_f(pr.nat_lt(u, B.nat_lit(2)), or_f(pr.nat_lt(v, B.nat_lit(2)), B.idf(B.nat(), u, v)), inr_f(pr.nat_lt(v, B.nat_lit(2)), B.idf(B.nat(), u, v), heq))))),
                                    B.lam(
                                        "hne", not_f(B.idf(B.nat(), u, v)),
                                        lambda hne: pr.or_elim(
                                            od_ty, hm.u2_nondeg_ty(op), res_ty,
                                            B.lam("hdo", od_ty, lambda hdo: inl_f(deg_gate(g), self.nondeg_gate(g), inr_f(wd_ty, od_ty, hdo))),
                                            B.lam("hnd", hm.u2_nondeg_ty(op), lambda hnd: inr_f(deg_gate(g), self.nondeg_gate(g), pair_f(and_f(pr.nat_le(B.nat_lit(2), u), pr.nat_le(B.nat_lit(2), v)), and_f(not_f(B.idf(B.nat(), u, v)), hm.u2_nondeg_ty(op)), pair_f(pr.nat_le(B.nat_lit(2), u), pr.nat_le(B.nat_lit(2), v), B.app(B.const(ge.d_lt_b_false_le), u, B.nat_lit(2), huf), B.app(B.const(ge.d_lt_b_false_le), v, B.nat_lit(2), hvf)), pair_f(not_f(B.idf(B.nat(), u, v)), hm.u2_nondeg_ty(op), hne, hnd)))),
                                            B.app(B.const(hm.d_classify_u2_op), op, hu2),
                                        ),
                                    ),
                                    B.app(B.const(pr.nat_eq_dec_d), u, v),
                                ),
                                lambda hvt: inl_f(deg_gate(g), self.nondeg_gate(g), inl_f(wd_ty, od_ty, inr_f(pr.nat_lt(u, B.nat_lit(2)), or_f(pr.nat_lt(v, B.nat_lit(2)), B.idf(B.nat(), u, v)), inl_f(pr.nat_lt(v, B.nat_lit(2)), B.idf(B.nat(), u, v), B.app(B.const(ge.d_lt_b_sound), v, B.nat_lit(2), hvt))))),
                            ),
                            lambda hut: inl_f(deg_gate(g), self.nondeg_gate(g), inl_f(wd_ty, od_ty, inl_f(pr.nat_lt(u, B.nat_lit(2)), or_f(pr.nat_lt(v, B.nat_lit(2)), B.idf(B.nat(), u, v)), B.app(B.const(ge.d_lt_b_sound), u, B.nat_lit(2), hut)))),
                        )
                    )(B.fst(g), B.fst(B.snd(g)), B.snd(B.snd(g)), or_f(deg_gate(g), self.nondeg_gate(g)), or_f(pr.nat_lt(B.fst(B.snd(g)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g)), B.snd(B.snd(g))))), B.app(B.const(hm.d_deg_op_ty), B.fst(g))),
                ),
            ),
        )
        d_prepass2_scan = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat())],
                lambda n, s1: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C),
                        or_f(B.sigma("k", B.nat(), lambda k: and_f(pr.nat_lt(k, B.succ(s1)), deg_gate(B.app(B.fst(C), k)))), self.all_nondeg(n, B.succ(s1), C)),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat())],
                lambda n, s1: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hu2", cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C),
                        lambda hu2: (
                            lambda ex_ty: B.app(
                                B.nat_rec(
                                    B.lam("mv", B.nat(), lambda mv: B.arrow(pr.nat_le(mv, B.succ(s1)), or_f(ex_ty, self.all_nondeg(n, mv, C)))),
                                    lam_const(pr.nat_le(B.zero(), B.succ(s1)), inr_f(ex_ty, self.all_nondeg(n, B.zero(), C), B.lam("k", B.nat(), lambda k: B.lam("hk", pr.nat_lt(k, B.zero()), lambda hk: exfalso_f(self.nondeg_gate(B.app(B.fst(C), k)), B.app(B.const(pr.nat_not_succ_le_zero_d), k, hk)))))),
                                    B.lam(
                                        "m", B.nat(),
                                        lambda m: B.lam(
                                            "ih", B.arrow(pr.nat_le(m, B.succ(s1)), or_f(ex_ty, self.all_nondeg(n, m, C))),
                                            lambda ih: B.lam(
                                                "hm_lt", pr.nat_lt(m, B.succ(s1)),
                                                lambda hm_lt: (
                                                    lambda res_ty, gm: pr.or_elim(
                                                        ex_ty, self.all_nondeg(n, m, C), res_ty,
                                                        B.lam("hex", ex_ty, lambda hex: inl_f(ex_ty, self.all_nondeg(n, B.succ(m), C), hex)),
                                                        B.lam(
                                                            "hall", self.all_nondeg(n, m, C),
                                                            lambda hall: pr.or_elim(
                                                                deg_gate(gm), self.nondeg_gate(gm), res_ty,
                                                                B.lam("hdg", deg_gate(gm), lambda hdg: inl_f(ex_ty, self.all_nondeg(n, B.succ(m), C), B.pair(ex_ty, m, pair_f(pr.nat_lt(m, B.succ(s1)), deg_gate(gm), hm_lt, hdg)))),
                                                                B.lam(
                                                                    "hnd", self.nondeg_gate(gm),
                                                                    lambda hnd: inr_f(
                                                                        ex_ty, self.all_nondeg(n, B.succ(m), C),
                                                                        B.lam(
                                                                            "k", B.nat(),
                                                                            lambda k: B.lam(
                                                                                "hk", pr.nat_lt(k, B.succ(m)),
                                                                                lambda hk: pr.or_elim(
                                                                                    B.idf(B.nat(), k, m), not_f(B.idf(B.nat(), k, m)),
                                                                                    self.nondeg_gate(B.app(B.fst(C), k)),
                                                                                    B.lam("hkm", B.idf(B.nat(), k, m), lambda hkm: pr.transport(B.nat(), B.lam("j", B.nat(), lambda j: self.nondeg_gate(B.app(B.fst(C), j))), m, k, pr.sym(B.nat(), k, m, hkm), hnd)),
                                                                                    B.lam("hkne", not_f(B.idf(B.nat(), k, m)), lambda hkne: B.app(hall, k, B.app(B.const(rw.d_lt_of_lt_succ_ne), k, m, hk, B.app(B.const(rw.d_eq_b_false_of_ne), k, m, hkne)))),
                                                                                    B.app(B.const(pr.nat_eq_dec_d), k, m),
                                                                                ),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                ),
                                                                B.app(B.const(d_check_gate_nd), gm, B.app(hu2, m, hm_lt)),
                                                            ),
                                                        ),
                                                        B.app(ih, B.app(B.const(pr.nat_le_trans_d), m, B.succ(m), B.succ(s1), B.app(B.const(rw.d_le_succ_self), m), hm_lt)),
                                                    )
                                                )(or_f(ex_ty, self.all_nondeg(n, B.succ(m), C)), B.app(B.fst(C), m)),
                                            ),
                                        ),
                                    ),
                                    B.succ(s1),
                                ),
                                B.app(B.const(pr.nat_le_refl_d), B.succ(s1)),
                            )
                        )(B.sigma("k", B.nat(), lambda k: and_f(pr.nat_lt(k, B.succ(s1)), deg_gate(B.app(B.fst(C), k))))),
                    ),
                ),
            ),
        )
        self.d_prepass2 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        self.p_u2_at_s(d, n, A17, D, s1),
                        B.arrow(
                            and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f))),
                            B.arrow(
                                B.arrow(self.all_nondeg(n, B.succ(s1), C), pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))),
                                pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", self.p_u2_at_s(d, n, A17, D, s1),
                        lambda ihs: B.lam(
                            "hc", and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f))),
                            lambda hc: B.lam(
                                "cont", B.arrow(self.all_nondeg(n, B.succ(s1), C), pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))),
                                lambda cont: (
                                    lambda ex_ty, goal_ty: pr.or_elim(
                                        ex_ty, self.all_nondeg(n, B.succ(s1), C), goal_ty,
                                        B.lam(
                                            "hex", ex_ty,
                                            lambda hex: (
                                                lambda k, hk_lt, hdeg: (
                                                    lambda gk, tw, hks, h2tw: pr.or_elim(
                                                        or_f(pr.nat_lt(B.fst(B.snd(gk)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(gk)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(gk)), B.snd(B.snd(gk))))),
                                                        B.app(B.const(hm.d_deg_op_ty), B.fst(gk)),
                                                        goal_ty,
                                                        # Wire-degenerate: `gt.d_deg_pair` + `ut.d_deg_eval_at_k` -> `d_del_ihs_go`!
                                                        B.lam(
                                                            "hwd", or_f(pr.nat_lt(B.fst(B.snd(gk)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(gk)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(gk)), B.snd(B.snd(gk))))),
                                                            lambda hwd: (
                                                                lambda rw_w, rn: B.app(
                                                                    B.const(self.d_del_ihs_go), d, n, A17, D, s1, k, rw_w, rn, f, C, ihs,
                                                                    pair_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, tw), hks, B.app(B.const(ut.d_deg_pair_lt_lim), gk, tw, pair_f(pr.nat_le(B.nat_lit(2), tw), and_f(pr.nat_lt(B.fst(B.snd(gk)), tw), pr.nat_lt(B.snd(B.snd(gk)), tw)), h2tw, B.app(B.fst(B.snd(B.snd(C))), k, hk_lt)))),
                                                                    hc, B.app(B.const(ut.d_deg_eval_at_k), n, s1, k, C, hwd),
                                                                )
                                                            )(B.fst(B.app(B.const(gt.d_deg_pair), gk)), B.snd(B.app(B.const(gt.d_deg_pair), gk))),
                                                        ),
                                                        # Op-degenerate: `hm.d_pick4` + `d_deg_op_eval_at_k` -> `d_del_ihs_go`!
                                                        B.lam(
                                                            "hod", B.app(B.const(hm.d_deg_op_ty), B.fst(gk)),
                                                            lambda hod: (
                                                                lambda idx, rn, hp_deg: (
                                                                    lambda rw_w: B.app(
                                                                        B.const(self.d_del_ihs_go), d, n, A17, D, s1, k, rw_w, rn, f, C, ihs,
                                                                        pair_f(pr.nat_le(k, s1), pr.nat_lt(rw_w, tw), hks, B.app(B.const(d_pick4_lt), B.fst(B.snd(gk)), B.snd(B.snd(gk)), idx, tw, pair_f(pr.nat_le(B.nat_lit(2), tw), and_f(pr.nat_lt(B.fst(B.snd(gk)), tw), pr.nat_lt(B.snd(B.snd(gk)), tw)), h2tw, B.app(B.fst(B.snd(B.snd(C))), k, hk_lt)))),
                                                                        hc, B.app(B.const(d_deg_op_eval_at_k), n, s1, k, idx, rn, C, hp_deg),
                                                                    )
                                                                )(B.app(B.const(hm.d_pick4), B.fst(B.snd(gk)), B.snd(B.snd(gk)), idx))
                                                            )(B.fst(hod), B.fst(B.snd(hod)), B.snd(B.snd(hod))),
                                                        ),
                                                        hdeg,
                                                    )
                                                )(B.app(B.fst(C), k), pr.add(B.nat_lit(2), pr.add(n, k)), B.app(B.const(pr.nat_le_pred_both_d), k, s1, hk_lt), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n, k))), pr.add(n, k), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n, k)))))
                                            )(B.fst(hex), B.fst(B.snd(hex)), B.snd(B.snd(hex))),
                                        ),
                                        cont,
                                        B.app(B.const(d_prepass2_scan), n, s1, C, B.fst(B.snd(hc))),
                                    )
                                )(B.sigma("k", B.nat(), lambda k: and_f(pr.nat_lt(k, B.succ(s1)), deg_gate(B.app(B.fst(C), k)))), pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))),
                            ),
                        ),
                    ),
                ),
            ),
        )

    def _init_branches_1_2_3(self) -> None:
        sb, pr, cc, ge, rw, hm, fg, ut, gt = (
            self.sb, self.pr, self.cc, self.ge, self.rw, self.hm, self.fg, self.ut, self.gt
        )
        F, T = B.false_v(), B.true_v()

        # Tiny reusable helpers for Branches 1-5:
        self.d_insert_bit_eq = sb.add_import_def(
            B.pis([("x", cc.assign_ty), ("p", B.nat()), ("b", B.bool_t())], lambda x, p, b: B.idf(B.bool_t(), B.app(B.const(rw.d_insert_bit), x, p, b, p), b)),
            B.lams(
                [("x", cc.assign_ty), ("p", B.nat()), ("b", B.bool_t())],
                lambda x, p, b: pr.trans(
                    B.bool_t(),
                    B.app(B.const(rw.d_insert_bit), x, p, b, p),
                    bool_if(B.bool_t(), B.app(x, pr.pred(p)), b, pr.eq_b(p, p)),
                    b,
                    pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(x, pr.pred(p)), b, pr.eq_b(p, p)), B.app(x, p), c)), ge.lt_b(p, p), F, B.app(B.const(rw.d_lt_b_false_of_ge), p, p, B.app(B.const(pr.nat_le_refl_d), p))),
                    pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(x, pr.pred(p)), b, c)), pr.eq_b(p, p), T, B.app(B.const(pr.nat_eq_b_refl_d), p)),
                ),
            ),
        )
        self.d_remap_pair_lt = sb.add_import_def(
            B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())], lambda tw, rw_w, rn, w: B.arrow(pr.nat_lt(w, tw), B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), tw, rw_w, rn, w), pair_f(B.nat(), B.bool_t(), w, F)))),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda tw, rw_w, rn, w: B.lam(
                    "hlt", pr.nat_lt(w, tw),
                    lambda hlt: pr.cong(B.bool_t(), B.prod(B.nat(), B.bool_t()), B.lam("c", B.bool_t(), lambda c: bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), pr.pred(w), F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(w, tw)), pair_f(B.nat(), B.bool_t(), w, F), c)), ge.lt_b(w, tw), T, B.app(B.const(fg.d_lt_b_true), w, tw, hlt)),
                ),
            ),
        )
        self.d_remap_pair_succ_ge = sb.add_import_def(
            B.pis([("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())], lambda tw, rw_w, rn, w: B.arrow(pr.nat_le(tw, w), B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.succ(w)), pair_f(B.nat(), B.bool_t(), w, F)))),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("w", B.nat())],
                lambda tw, rw_w, rn, w: B.lam(
                    "hle", pr.nat_le(tw, w),
                    lambda hle: pr.trans(
                        B.prod(B.nat(), B.bool_t()),
                        B.app(B.const(rw.d_remap_w), tw, rw_w, rn, B.succ(w)),
                        bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), w, F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(B.succ(w), tw)),
                        pair_f(B.nat(), B.bool_t(), w, F),
                        pr.cong(B.bool_t(), B.prod(B.nat(), B.bool_t()), B.lam("c", B.bool_t(), lambda c: bool_if(B.prod(B.nat(), B.bool_t()), bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), w, F), pair_f(B.nat(), B.bool_t(), rw_w, rn), pr.eq_b(B.succ(w), tw)), pair_f(B.nat(), B.bool_t(), B.succ(w), F), c)), ge.lt_b(B.succ(w), tw), F, B.app(B.const(rw.d_lt_b_false_of_ge), B.succ(w), tw, B.app(B.const(pr.nat_le_succ_r_d), tw, w, hle))),
                        pr.cong(B.bool_t(), B.prod(B.nat(), B.bool_t()), B.lam("c", B.bool_t(), lambda c: bool_if(B.prod(B.nat(), B.bool_t()), pair_f(B.nat(), B.bool_t(), w, F), pair_f(B.nat(), B.bool_t(), rw_w, rn), c)), pr.eq_b(B.succ(w), tw), F, B.app(B.const(rw.d_eq_b_false_of_ne), B.succ(w), tw, B.lam("heq", B.idf(B.nat(), B.succ(w), tw), lambda heq: B.app(B.const(ge.d_lt_ne), w, w, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, w)), tw, B.succ(w), pr.sym(B.nat(), B.succ(w), tw, heq), hle), B.refl_f(B.nat(), w))))),
                    ),
                ),
            ),
        )
        # Helper: `g0` reads `(2+p, 2+q)` or `(2+q, 2+p)` (`p != q`) -> after `sub x_p = bi`, `pin_cnt (d_sub_gates g p bi 0) = 1`!
        d_pin_cnt_sub_g0_eq1 = sb.add_import_def(
            B.pis(
                [("g", rw.gates_ty), ("p", B.nat()), ("q", B.nat()), ("bi", B.bool_t())],
                lambda g, p, q, bi: B.arrow(
                    and_f(
                        not_f(B.idf(B.nat(), p, q)),
                        or_f(
                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(g, B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(g, B.zero()))), pr.add(B.nat_lit(2), q))),
                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(g, B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(g, B.zero()))), pr.add(B.nat_lit(2), p))),
                        ),
                    ),
                    B.idf(B.nat(), ut.pin_cnt(B.app(B.const(rw.d_sub_gates), g, p, bi, B.zero())), B.nat_lit(1)),
                ),
            ),
            B.lams(
                [("g", rw.gates_ty), ("p", B.nat()), ("q", B.nat()), ("bi", B.bool_t())],
                lambda g, p, q, bi: B.lam(
                    "hh",
                    and_f(not_f(B.idf(B.nat(), p, q)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(g, B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(g, B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(g, B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(g, B.zero()))), pr.add(B.nat_lit(2), p))))),
                    lambda hh: (
                        lambda wp, wq, cw, g0, sg0, hcw_lt2, hwq_ge2: (
                            lambda hrm_p, hrm_q: pr.or_elim(
                                and_f(B.idf(B.nat(), B.fst(B.snd(g0)), wp), B.idf(B.nat(), B.snd(B.snd(g0)), wq)),
                                and_f(B.idf(B.nat(), B.fst(B.snd(g0)), wq), B.idf(B.nat(), B.snd(B.snd(g0)), wp)),
                                B.idf(B.nat(), ut.pin_cnt(sg0), B.nat_lit(1)),
                                B.lam(
                                    "hl", and_f(B.idf(B.nat(), B.fst(B.snd(g0)), wp), B.idf(B.nat(), B.snd(B.snd(g0)), wq)),
                                    lambda hl: pr.trans(
                                        B.nat(),
                                        ut.pin_cnt(sg0),
                                        pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), T), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(sg0)), B.nat_lit(2)))),
                                        B.nat_lit(1),
                                        pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), c), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(sg0)), B.nat_lit(2))))), ge.lt_b(B.fst(B.snd(sg0)), B.nat_lit(2)), T, pr.trans(B.bool_t(), ge.lt_b(B.fst(B.snd(sg0)), B.nat_lit(2)), ge.lt_b(B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wp)), B.nat_lit(2)), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, u)), B.nat_lit(2))), B.fst(B.snd(g0)), wp, B.fst(hl)), hrm_p)),
                                        pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(B.nat_lit(1), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), ge.lt_b(B.snd(B.snd(sg0)), B.nat_lit(2)), F, pr.trans(B.bool_t(), ge.lt_b(B.snd(B.snd(sg0)), B.nat_lit(2)), ge.lt_b(B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wq)), B.nat_lit(2)), F, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, u)), B.nat_lit(2))), B.snd(B.snd(g0)), wq, B.snd(hl)), hrm_q)),
                                    ),
                                ),
                                B.lam(
                                    "hr", and_f(B.idf(B.nat(), B.fst(B.snd(g0)), wq), B.idf(B.nat(), B.snd(B.snd(g0)), wp)),
                                    lambda hr: pr.trans(
                                        B.nat(),
                                        ut.pin_cnt(sg0),
                                        pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), F), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(sg0)), B.nat_lit(2)))),
                                        B.nat_lit(1),
                                        pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(bool_if(B.nat(), B.zero(), B.nat_lit(1), c), bool_if(B.nat(), B.zero(), B.nat_lit(1), ge.lt_b(B.snd(B.snd(sg0)), B.nat_lit(2))))), ge.lt_b(B.fst(B.snd(sg0)), B.nat_lit(2)), F, pr.trans(B.bool_t(), ge.lt_b(B.fst(B.snd(sg0)), B.nat_lit(2)), ge.lt_b(B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wq)), B.nat_lit(2)), F, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, u)), B.nat_lit(2))), B.fst(B.snd(g0)), wq, B.fst(hr)), hrm_q)),
                                        pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), B.zero(), B.nat_lit(1), c)), ge.lt_b(B.snd(B.snd(sg0)), B.nat_lit(2)), T, pr.trans(B.bool_t(), ge.lt_b(B.snd(B.snd(sg0)), B.nat_lit(2)), ge.lt_b(B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wp)), B.nat_lit(2)), T, pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, u)), B.nat_lit(2))), B.snd(B.snd(g0)), wp, B.snd(hr)), hrm_p)),
                                    ),
                                ),
                                B.snd(hh),
                            )
                        )(
                            B.app(B.const(fg.d_lt_b_true), B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wp)), B.nat_lit(2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), cw, B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wp)), pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wp)), cw, B.app(B.const(ut.d_remap_fst_eq), wp, cw, F)), hcw_lt2)),
                            B.app(B.const(rw.d_lt_b_false_of_ge), B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wq)), B.nat_lit(2), hwq_ge2),
                        )
                    )(
                        pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), q), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi), B.app(g, B.zero()), B.app(B.const(rw.d_sub_gates), g, p, bi, B.zero()),
                        B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(bool_if(B.nat(), B.zero(), B.nat_lit(1), bv), B.nat_lit(2))), pr.nat_le_const(1, 2), pr.nat_le_const(2, 2), bi),
                        B.app(B.const(self.d_remap_ge2_of_ne), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi), F, pr.add(B.nat_lit(2), q), pair_f(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), q)), and_f(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), p)), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), pr.add(B.nat_lit(2), p)))), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), q)), q, B.refl_f(B.nat(), pr.add(B.nat_lit(2), q))), pair_f(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), p)), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), pr.add(B.nat_lit(2), p))), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), p)), p, B.refl_f(B.nat(), pr.add(B.nat_lit(2), p))), B.lam("heq", B.idf(B.nat(), pr.add(B.nat_lit(2), q), pr.add(B.nat_lit(2), p)), lambda heq: B.app(B.fst(hh), pr.sym(B.nat(), q, p, B.app(B.const(pr.nat_succ_inj), q, p, B.app(B.const(pr.nat_succ_inj), B.succ(q), B.succ(p), heq)))))))),
                    ),
                ),
            ),
        )

        # ------------------------------------------------------------------
        # Unified Branches 1 & 2 (`d_branch12`):
        # Whenever `has_fo2(2+p) = T` and `4 <= wcnt(2+p) + wcnt(2+n)`,
        # `sub x_p = bi` (+1) -> `del const g0` (+5) -> `3 <= kpins` -> `d_drain_k_pins` (+12) -> `18 >= 17`!
        # ------------------------------------------------------------------
        d_branch12_del_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("cw", B.nat()), ("out_neg", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, cw, out_neg, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(s1)),
                    lambda C1: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(
                                    and_f(pr.nat_lt(cw, B.nat_lit(2)), B.idf(B.nat(), ut.pin_cnt(B.app(B.fst(C1), B.zero())), B.nat_lit(1))),
                                    and_f(
                                        pr.nat_le(B.nat_lit(4), pr.add(ut.kpins_from(B.zero(), B.succ(s1), B.fst(C1)), fg.wcnt(B.fst(C1), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))))),
                                        and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(s1), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(s1), C1))),
                                    ),
                                ),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw, F))),
                                    B.pi(
                                        "C2", cc.circuit_ty(n1, s1),
                                        lambda C2: B.arrow(
                                            fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw, F, B.fst(C2)),
                                            B.arrow(
                                                B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw, F, B.fst(B.snd(C1))))),
                                                B.arrow(
                                                    cc.in_basis(n1, s1, B.const(cc.basis_u2_d), C2),
                                                    B.arrow(
                                                        B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw, F)), B.idf(B.bool_t(), cc.eval_circuit(n1, s1, C2, x), bool_xor(out_neg, cc.eval_circuit(n1, B.succ(s1), C1, x))))),
                                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), pr.add(fg.fge2(n1, B.succ(s1), B.fst(C1)), B.nat_lit(1))), D)),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("cw", B.nat()), ("out_neg", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, cw, out_neg, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(s1)),
                    lambda C1: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh",
                                and_f(and_f(pr.nat_lt(cw, B.nat_lit(2)), B.idf(B.nat(), ut.pin_cnt(B.app(B.fst(C1), B.zero())), B.nat_lit(1))), and_f(pr.nat_le(B.nat_lit(4), pr.add(ut.kpins_from(B.zero(), B.succ(s1), B.fst(C1)), fg.wcnt(B.fst(C1), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))))), and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(s1), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(s1), C1))))),
                                lambda hh: B.lam(
                                    "heq0", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw, F))),
                                    lambda heq0: B.lam(
                                        "C2", cc.circuit_ty(n1, s1),
                                        lambda C2: B.lam(
                                            "dws", fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw, F, B.fst(C2)),
                                            lambda dws: B.lam(
                                                "how2", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw, F, B.fst(B.snd(C1))))),
                                                lambda how2: B.lam(
                                                    "hu2_2", cc.in_basis(n1, s1, B.const(cc.basis_u2_d), C2),
                                                    lambda hu2_2: B.lam(
                                                        "hev2", B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw, F)), B.idf(B.bool_t(), cc.eval_circuit(n1, s1, C2, x), bool_xor(out_neg, cc.eval_circuit(n1, B.succ(s1), C1, x))))),
                                                        lambda hev2: (
                                                            lambda f2, hcw_lt, h0_s1, hcw_tw, h3_kpins, hF2_le: B.app(
                                                                B.const(self.d_drain3_arith), A, D, s1, ut.kpins_from(B.zero(), s1, B.fst(C2)), pr.add(fg.fge2(n1, B.succ(s1), B.fst(C1)), B.nat_lit(1)), fg.fge2(n1, s1, B.fst(C2)),
                                                                pair_f(
                                                                    pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), ut.kpins_from(B.zero(), s1, B.fst(C2)))), pr.add(pr.add(pr.mul(B.nat_lit(5), s1), fg.fge2(n1, s1, B.fst(C2))), D)),
                                                                    and_f(pr.nat_le(B.nat_lit(3), ut.kpins_from(B.zero(), s1, B.fst(C2))), pr.nat_le(pr.add(fg.fge2(n1, s1, B.fst(C2)), B.nat_lit(1)), pr.add(fg.fge2(n1, B.succ(s1), B.fst(C1)), B.nat_lit(1)))),
                                                                    B.app(
                                                                        B.const(ut.d_drain_k_pins), d, n1, A, D, s1, hdn, ihn, B.zero(), f2, C2,
                                                                        pair_f(
                                                                            hm.is_h2mixed(d, n1, f2),
                                                                            and_f(cc.in_basis(n1, s1, B.const(cc.basis_u2_d), C2), and_f(cc.computes(n1, s1, C2, f2), ut.all_live_from(B.zero(), n1, s1, C2))),
                                                                            B.app(B.const(ut.d_h2mixed_xor), d, n1, out_neg, f1, B.fst(B.snd(B.snd(hh)))),
                                                                            pair_f(
                                                                                cc.in_basis(n1, s1, B.const(cc.basis_u2_d), C2),
                                                                                and_f(cc.computes(n1, s1, C2, f2), ut.all_live_from(B.zero(), n1, s1, C2)),
                                                                                hu2_2,
                                                                                pair_f(
                                                                                    cc.computes(n1, s1, C2, f2), ut.all_live_from(B.zero(), n1, s1, C2),
                                                                                    B.app(B.const(ut.d_comp_of_hev2), n1, s1, B.zero(), cw, F, out_neg, f1, C1, C2, B.fst(B.snd(B.snd(B.snd(hh)))), heq0, hev2),
                                                                                    B.app(B.const(ut.d_all_live_from_del_go), B.zero(), B.zero(), n1, s1, B.zero(), cw, F, C1, C2, pair_f(pr.nat_le(B.zero(), s1), pr.nat_lt(cw, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), h0_s1, hcw_tw), pair_f(pr.nat_le(B.zero(), B.zero()), and_f(pr.nat_le(B.zero(), B.nat_lit(1)), ut.all_live_from(B.zero(), n1, B.succ(s1), C1)), pr.nat_le_const(0, 0), pair_f(pr.nat_le(B.zero(), B.nat_lit(1)), ut.all_live_from(B.zero(), n1, B.succ(s1), C1), pr.nat_le_const(0, 1), B.snd(B.snd(B.snd(B.snd(hh)))))), dws, how2),
                                                                                ),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                    pair_f(pr.nat_le(B.nat_lit(3), ut.kpins_from(B.zero(), s1, B.fst(C2))), pr.nat_le(pr.add(fg.fge2(n1, s1, B.fst(C2)), B.nat_lit(1)), pr.add(fg.fge2(n1, B.succ(s1), B.fst(C1)), B.nat_lit(1))), h3_kpins, B.app(B.const(pr.nat_le_mono_add_d), fg.fge2(n1, s1, B.fst(C2)), fg.fge2(n1, B.succ(s1), B.fst(C1)), B.nat_lit(1), B.nat_lit(1), hF2_le, pr.nat_le_const(1, 1))),
                                                                ),
                                                            )
                                                        )(
                                                            ut.xor_fn(out_neg, f1), B.fst(B.fst(hh)),
                                                            B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)),
                                                            B.app(B.const(pr.nat_le_trans_d), B.succ(cw), B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.fst(B.fst(hh)), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), pr.add(n1, B.zero()), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))))),
                                                            B.app(
                                                                B.const(fg.d_le_cancel_add1_r), B.nat_lit(3), ut.kpins_from(B.zero(), s1, B.fst(C2)),
                                                                B.app(
                                                                    B.const(pr.nat_le_trans_d), B.nat_lit(4), pr.add(ut.kpins_from(B.zero(), B.succ(s1), B.fst(C1)), fg.wcnt(B.fst(C1), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))), pr.add(ut.kpins_from(B.zero(), s1, B.fst(C2)), B.nat_lit(1)),
                                                                    B.fst(B.snd(hh)),
                                                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(ut.kpins_from(B.zero(), B.succ(s1), B.fst(C1)), fg.wcnt(B.fst(C1), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))), pr.add(ut.kpins_from(B.zero(), s1, B.fst(C2)), u))), ut.pin_cnt(B.app(B.fst(C1), B.zero())), B.nat_lit(1), B.snd(B.fst(hh)), B.app(B.const(self.d_kpins_del_const_ge), n1, B.zero(), s1, B.fst(C1), B.fst(C2), B.zero(), cw, F, pair_f(and_f(pr.nat_le(B.zero(), B.zero()), and_f(pr.nat_le(B.zero(), s1), pr.nat_lt(cw, B.nat_lit(2)))), and_f(B.app(B.const(cc.acyclic_d), n1, B.succ(s1), B.fst(C1)), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.zero(), j), pr.nat_lt(j, B.zero())), B.idf(B.nat(), ut.pin_cnt(B.app(B.fst(C1), j)), B.zero()))), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw, F, B.fst(C2)))), pair_f(pr.nat_le(B.zero(), B.zero()), and_f(pr.nat_le(B.zero(), s1), pr.nat_lt(cw, B.nat_lit(2))), pr.nat_le_const(0, 0), pair_f(pr.nat_le(B.zero(), s1), pr.nat_lt(cw, B.nat_lit(2)), B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)), B.fst(B.fst(hh)))), pair_f(B.app(B.const(cc.acyclic_d), n1, B.succ(s1), B.fst(C1)), and_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.zero(), j), pr.nat_lt(j, B.zero())), B.idf(B.nat(), ut.pin_cnt(B.app(B.fst(C1), j)), B.zero()))), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw, F, B.fst(C2))), B.fst(B.snd(B.snd(C1))), pair_f(B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.zero(), j), pr.nat_lt(j, B.zero())), B.idf(B.nat(), ut.pin_cnt(B.app(B.fst(C1), j)), B.zero()))), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw, F, B.fst(C2)), B.lam("j", B.nat(), lambda j: B.lam("hj", and_f(pr.nat_le(B.zero(), j), pr.nat_lt(j, B.zero())), lambda hj: exfalso_f(B.idf(B.nat(), ut.pin_cnt(B.app(B.fst(C1), j)), B.zero()), B.app(B.const(pr.nat_not_succ_le_zero_d), j, B.snd(hj))))), dws))))),
                                                                ),
                                                            ),
                                                            B.app(B.const(fg.d_fge2_del_const), n1, s1, B.fst(C1), B.fst(C2), B.zero(), cw, F, pair_f(pr.nat_le(B.zero(), s1), and_f(pr.nat_lt(cw, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw, F, B.fst(C2))), B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)), pair_f(pr.nat_lt(cw, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw, F, B.fst(C2)), B.fst(B.fst(hh)), dws))),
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
        b12_hh_ty = lambda d, n1, s1, p, q, bi, cg, f, C: and_f(
            and_f(
                and_f(pr.nat_lt(p, B.succ(n1)), and_f(pr.nat_lt(q, B.succ(n1)), not_f(B.idf(B.nat(), p, q)))),
                or_f(
                    and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                    and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p))),
                ),
            ),
            and_f(
                and_f(
                    B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), cg))),
                    and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), T), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))))),
                ),
                and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(s1), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(s1), C)))),
            ),
        )
        d_branch12_sub_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi", B.bool_t()), ("cg", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi, cg, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                b12_hh_ty(d, n1, s1, p, q, bi, cg, f, C),
                                B.pi(
                                    "C1", cc.circuit_ty(n1, B.succ(s1)),
                                    lambda C1: B.arrow(
                                        B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi)),
                                        B.arrow(
                                            B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi), F, B.fst(B.snd(C))))),
                                            B.arrow(
                                                cc.in_basis(n1, B.succ(s1), B.const(cc.basis_u2_d), C1),
                                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi", B.bool_t()), ("cg", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi, cg, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", b12_hh_ty(d, n1, s1, p, q, bi, cg, f, C),
                                lambda hh: B.lam(
                                    "C1", cc.circuit_ty(n1, B.succ(s1)),
                                    lambda C1: B.lam(
                                        "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi)),
                                        lambda hfst: B.lam(
                                            "how1", B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi), F, B.fst(B.snd(C))))),
                                            lambda how1: B.lam(
                                                "hu2_1", cc.in_basis(n1, B.succ(s1), B.const(cc.basis_u2_d), C1),
                                                lambda hu2_1: (
                                                    lambda cw, f1, hp, hc, hF_eq, hcw_lt2, h4_c1: pr.transport(
                                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), u), D))),
                                                        pr.add(fg.fge2(n1, B.succ(s1), B.fst(C1)), B.nat_lit(1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C)),
                                                        hF_eq,
                                                        B.app(
                                                            B.const(ut.d_with_del_ckt), n1, s1, B.zero(), cw, F, C1,
                                                            pair_f(pr.nat_le(B.zero(), s1), pr.nat_lt(cw, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.pair(pr.nat_le(B.zero(), s1), s1, B.refl_f(B.nat(), s1)), B.app(B.const(pr.nat_le_trans_d), B.succ(cw), B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), hcw_lt2, B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), pr.add(n1, B.zero()), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))))),
                                                            hu2_1,
                                                            pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), pr.add(fg.fge2(n1, B.succ(s1), B.fst(C1)), B.nat_lit(1))), D)),
                                                            B.app(
                                                                B.const(d_branch12_del_body), d, n1, A, D, s1, cw, B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw, F, B.fst(B.snd(C1)))), f1, C1, hdn, ihn,
                                                                pair_f(
                                                                    and_f(pr.nat_lt(cw, B.nat_lit(2)), B.idf(B.nat(), ut.pin_cnt(B.app(B.fst(C1), B.zero())), B.nat_lit(1))),
                                                                    and_f(pr.nat_le(B.nat_lit(4), pr.add(ut.kpins_from(B.zero(), B.succ(s1), B.fst(C1)), fg.wcnt(B.fst(C1), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))))), and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(s1), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(s1), C1)))),
                                                                    pair_f(pr.nat_lt(cw, B.nat_lit(2)), B.idf(B.nat(), ut.pin_cnt(B.app(B.fst(C1), B.zero())), B.nat_lit(1)), hcw_lt2, pr.trans(B.nat(), ut.pin_cnt(B.app(B.fst(C1), B.zero())), ut.pin_cnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi, B.zero())), B.nat_lit(1), pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: ut.pin_cnt(B.app(gs, B.zero()))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi), hfst), B.app(B.const(d_pin_cnt_sub_g0_eq1), B.fst(C), p, q, bi, pair_f(not_f(B.idf(B.nat(), p, q)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))), B.snd(B.snd(B.fst(B.fst(hh)))), B.snd(B.fst(hh)))))),
                                                                    pair_f(
                                                                        pr.nat_le(B.nat_lit(4), pr.add(ut.kpins_from(B.zero(), B.succ(s1), B.fst(C1)), fg.wcnt(B.fst(C1), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))))),
                                                                        and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(s1), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(s1), C1))),
                                                                        h4_c1,
                                                                        pair_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(s1), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(s1), C1)), B.app(B.snd(B.fst(hc)), p, hp, bi), pair_f(cc.computes(n1, B.succ(s1), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(s1), C1), B.app(B.const(self.d_sub_computes), n1, B.succ(s1), p, bi, f, C, C1, hp, hfst, how1, B.fst(B.snd(B.snd(hc)))), B.app(B.const(ut.d_all_live_from_sub_eq), n1, B.succ(s1), p, bi, C, C1, hp, hfst, how1, B.snd(B.snd(B.snd(hc)))))),
                                                                    ),
                                                                ),
                                                                B.app(B.const(self.d_sub_eval_gate_const), n1, B.succ(s1), B.zero(), p, bi, cg, C, B.fst(C1), pair_f(and_f(pr.nat_lt(p, B.succ(n1)), pr.nat_lt(B.zero(), B.succ(s1))), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi)), pair_f(pr.nat_lt(p, B.succ(n1)), pr.nat_lt(B.zero(), B.succ(s1)), hp, B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1)))), hfst), B.lam("x", cc.assign_ty, lambda x: B.app(B.fst(B.fst(B.snd(hh))), B.app(B.const(rw.d_insert_bit), x, p, bi), B.app(B.const(self.d_insert_bit_eq), x, p, bi)))),
                                                            ),
                                                        ),
                                                    )
                                                )(
                                                    bool_if(B.nat(), B.zero(), B.nat_lit(1), cg), hm.restrict_fn(f, p, bi), B.fst(B.fst(B.fst(hh))), B.snd(B.snd(hh)),
                                                    pr.trans(B.nat(), pr.add(fg.fge2(n1, B.succ(s1), B.fst(C1)), B.nat_lit(1)), pr.add(fg.fge2(n1, B.succ(s1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi)), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)))), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C)), pr.trans(B.nat(), pr.add(fg.fge2(n1, B.succ(s1), B.fst(C1)), B.nat_lit(1)), pr.add(fg.fge2(n1, B.succ(s1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi)), B.nat_lit(1)), pr.add(fg.fge2(n1, B.succ(s1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi)), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)))), pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: pr.add(fg.fge2(n1, B.succ(s1), gs), B.nat_lit(1))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi), hfst), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(fg.fge2(n1, B.succ(s1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi)), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), T, fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), pr.sym(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), T, B.fst(B.snd(B.fst(B.snd(hh))))))), B.app(B.const(fg.d_fge2_sub_eq), n1, B.succ(s1), B.fst(C), p, bi, B.fst(B.fst(B.fst(hh))))),
                                                    B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(bool_if(B.nat(), B.zero(), B.nat_lit(1), bv), B.nat_lit(2))), pr.nat_le_const(1, 2), pr.nat_le_const(2, 2), cg),
                                                    B.app(
                                                        B.const(pr.nat_le_trans_d), B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))), pr.add(ut.kpins_from(B.zero(), B.succ(s1), B.fst(C1)), fg.wcnt(B.fst(C1), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))),
                                                        B.snd(B.snd(B.fst(B.snd(hh)))),
                                                        B.app(
                                                            B.const(pr.nat_le_mono_add_d), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), ut.kpins_from(B.zero(), B.succ(s1), B.fst(C1)), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), fg.wcnt(B.fst(C1), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))),
                                                            pr.transport(rw.gates_ty, B.lam("gs", rw.gates_ty, lambda gs: pr.nat_le(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), ut.kpins_from(B.zero(), B.succ(s1), gs))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi), B.fst(C1), pr.sym(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi), hfst), B.app(B.const(self.d_kpins_sub_ge_wcnt), B.fst(C), B.succ(s1), p, bi)),
                                                            pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), u)), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), fg.wcnt(B.fst(C1), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), pr.sym(B.nat(), fg.wcnt(B.fst(C1), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi), B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: fg.wcnt(gs, B.succ(s1), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi), hfst), B.app(B.const(fg.d_wcnt_sub_ge), B.fst(C), B.succ(s1), p, bi, pr.add(n1, B.zero()), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(p, u)), n1, pr.add(n1, B.zero()), pr.sym(B.nat(), pr.add(n1, B.zero()), n1, B.app(B.const(rw.d_add_zero_r), n1)), B.app(B.const(pr.nat_le_pred_both_d), p, n1, B.fst(B.fst(B.fst(hh)))))))), B.app(B.const(pr.nat_le_refl_d), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))),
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
        self.d_branch12 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi", B.bool_t()), ("cg", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi, cg, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                b12_hh_ty(d, n1, s1, p, q, bi, cg, f, C),
                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi", B.bool_t()), ("cg", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi, cg, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", b12_hh_ty(d, n1, s1, p, q, bi, cg, f, C),
                                lambda hh: B.app(
                                    B.const(ut.d_with_sub_ckt), n1, B.succ(s1), p, bi, C, B.fst(B.fst(B.fst(hh))), B.fst(B.snd(B.snd(B.snd(hh)))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                                    B.app(B.const(d_branch12_sub_body), d, n1, A, D, s1, p, q, bi, cg, f, C, hdn, ihn, hh),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # Symmetric unordered 3-reader helper `{0, a, b}` with `1 <= a < s`, `1 <= b < s`, `a != b`:
        self.d_wcnt_3readers_0ab = sb.add_import_def(
            B.pis(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat()), ("a", B.nat()), ("b", B.nat())],
                lambda gates, s, w, a, b: B.arrow(
                    and_f(
                        and_f(and_f(pr.nat_le(B.nat_lit(1), a), pr.nat_lt(a, s)), and_f(and_f(pr.nat_le(B.nat_lit(1), b), pr.nat_lt(b, s)), not_f(B.idf(B.nat(), a, b)))),
                        and_f(fg.reads_w(B.app(gates, B.zero()), w), and_f(fg.reads_w(B.app(gates, a), w), fg.reads_w(B.app(gates, b), w))),
                    ),
                    pr.nat_le(B.nat_lit(3), fg.wcnt(gates, s, w)),
                ),
            ),
            B.lams(
                [("gates", rw.gates_ty), ("s", B.nat()), ("w", B.nat()), ("a", B.nat()), ("b", B.nat())],
                lambda gates, s, w, a, b: B.lam(
                    "hh",
                    and_f(and_f(and_f(pr.nat_le(B.nat_lit(1), a), pr.nat_lt(a, s)), and_f(and_f(pr.nat_le(B.nat_lit(1), b), pr.nat_lt(b, s)), not_f(B.idf(B.nat(), a, b)))), and_f(fg.reads_w(B.app(gates, B.zero()), w), and_f(fg.reads_w(B.app(gates, a), w), fg.reads_w(B.app(gates, b), w)))),
                    lambda hh: pr.bool_cases_eq(
                        ge.lt_b(a, b), pr.nat_le(B.nat_lit(3), fg.wcnt(gates, s, w)),
                        lambda hlf: B.app(
                            B.const(ut.d_wcnt_3readers_ge3), gates, s, w, B.zero(), b, a,
                            pair_f(
                                and_f(pr.nat_lt(B.zero(), b), and_f(pr.nat_lt(b, a), pr.nat_lt(a, s))),
                                and_f(fg.reads_w(B.app(gates, B.zero()), w), and_f(fg.reads_w(B.app(gates, b), w), fg.reads_w(B.app(gates, a), w))),
                                pair_f(pr.nat_lt(B.zero(), b), and_f(pr.nat_lt(b, a), pr.nat_lt(a, s)), B.fst(B.fst(B.snd(B.fst(hh)))), pair_f(pr.nat_lt(b, a), pr.nat_lt(a, s), B.app(B.const(self.d_lt_of_le_ne), b, a, B.app(B.const(ge.d_lt_b_false_le), a, b, hlf), B.lam("heq", B.idf(B.nat(), b, a), lambda heq: B.app(B.snd(B.snd(B.fst(hh))), pr.sym(B.nat(), b, a, heq)))), B.snd(B.fst(B.fst(hh))))),
                                pair_f(fg.reads_w(B.app(gates, B.zero()), w), and_f(fg.reads_w(B.app(gates, b), w), fg.reads_w(B.app(gates, a), w)), B.fst(B.snd(hh)), pair_f(fg.reads_w(B.app(gates, b), w), fg.reads_w(B.app(gates, a), w), B.snd(B.snd(B.snd(hh))), B.fst(B.snd(B.snd(hh))))),
                            ),
                        ),
                        lambda hlt: B.app(
                            B.const(ut.d_wcnt_3readers_ge3), gates, s, w, B.zero(), a, b,
                            pair_f(
                                and_f(pr.nat_lt(B.zero(), a), and_f(pr.nat_lt(a, b), pr.nat_lt(b, s))),
                                and_f(fg.reads_w(B.app(gates, B.zero()), w), and_f(fg.reads_w(B.app(gates, a), w), fg.reads_w(B.app(gates, b), w))),
                                pair_f(pr.nat_lt(B.zero(), a), and_f(pr.nat_lt(a, b), pr.nat_lt(b, s)), B.fst(B.fst(B.fst(hh))), pair_f(pr.nat_lt(a, b), pr.nat_lt(b, s), B.app(B.const(ge.d_lt_b_sound), a, b, hlt), B.snd(B.fst(B.snd(B.fst(hh)))))),
                                B.snd(hh),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # ------------------------------------------------------------------
        # Branch 3a (`d_branch3a_sym`): `c0` reads `2+p` and `2+n`, `wcnt(2+p)=2, wcnt(2+n)=1`
        # -> `hm.d_u2_compose_split`: Left contradicts `Is2Mixed`, Right calls `d_del_ihs_go` (`ihs`)!
        # ------------------------------------------------------------------
        d_branch3a_contra = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("b", B.bool_t()), ("f", cc.boolfn_ty), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda n, s1, p, q, c0, b, f, x, y: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(hm.diff_on_2(p, q, F, b, T, b, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))),
                        B.arrow(
                            and_f(
                                and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), and_f(fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), n))))),
                                and_f(
                                    and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), n)), B.nat_lit(1))),
                                    and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)))), and_f(cc.computes(n, B.succ(s1), C, f), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0)))))),
                                ),
                            ),
                            B.empty(),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("b", B.bool_t()), ("f", cc.boolfn_ty), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda n, s1, p, q, c0, b, f, x, y: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hxy", and_f(hm.diff_on_2(p, q, F, b, T, b, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))),
                        lambda hxy: B.lam(
                            "hh",
                            and_f(and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), and_f(fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), n))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), n)), B.nat_lit(1))), and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)))), and_f(cc.computes(n, B.succ(s1), C, f), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0)))))))),
                            lambda hh: (
                                lambda wp, wn, hdiff, hfne, hc0_lt, hr0p, hrcp, hrcn, hwp2, hwn1, hout, hcomp, heq_c0: B.app(
                                    hfne,
                                    pr.trans(
                                        B.bool_t(), B.app(f, x), cc.eval_circuit(n, B.succ(s1), C, x), B.app(f, y),
                                        pr.sym(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x), B.app(f, x), B.app(hcomp, x)),
                                        pr.trans(
                                            B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x), cc.eval_circuit(n, B.succ(s1), C, y), B.app(f, y),
                                            B.app(
                                                B.const(self.d_eval_agree_exc2), n, B.succ(s1), wp, wn, B.fst(C), x, y,
                                                B.app(
                                                    B.const(self.d_eval_init_agree_exc2), p, q, wp, wn, x, y,
                                                    pair_f(
                                                        B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, p)), B.arrow(not_f(B.idf(B.nat(), k, q)), B.idf(B.bool_t(), B.app(x, k), B.app(y, k))))),
                                                        and_f(or_f(B.idf(B.nat(), wp, wp), or_f(B.idf(B.nat(), wp, wn), B.idf(B.bool_t(), B.app(x, p), B.app(y, p)))), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wn), B.idf(B.bool_t(), B.app(x, q), B.app(y, q))))),
                                                        B.snd(B.snd(hdiff)),
                                                        pair_f(
                                                            or_f(B.idf(B.nat(), wp, wp), or_f(B.idf(B.nat(), wp, wn), B.idf(B.bool_t(), B.app(x, p), B.app(y, p)))),
                                                            or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wn), B.idf(B.bool_t(), B.app(x, q), B.app(y, q)))),
                                                            inl_f(B.idf(B.nat(), wp, wp), or_f(B.idf(B.nat(), wp, wn), B.idf(B.bool_t(), B.app(x, p), B.app(y, p))), B.refl_f(B.nat(), wp)),
                                                            inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wn), B.idf(B.bool_t(), B.app(x, q), B.app(y, q))), inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), q), wn), B.idf(B.bool_t(), B.app(x, q), B.app(y, q)), pr.trans(B.bool_t(), B.app(x, q), b, B.app(y, q), B.snd(B.fst(hdiff)), pr.sym(B.bool_t(), B.app(y, q), b, B.snd(B.fst(B.snd(hdiff))))))),
                                                        ),
                                                    ),
                                                ),
                                                B.lam(
                                                    "g", B.nat(),
                                                    lambda g: B.lam(
                                                        "hg", and_f(pr.nat_lt(g, B.succ(s1)), or_f(fg.reads_w(B.app(B.fst(C), g), wp), fg.reads_w(B.app(B.fst(C), g), wn))),
                                                        lambda hg: (
                                                            lambda r_ty: pr.or_elim(
                                                                B.idf(B.nat(), g, B.zero()), not_f(B.idf(B.nat(), g, B.zero())), r_ty,
                                                                B.lam("hg0", B.idf(B.nat(), g, B.zero()), lambda hg0: inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wn), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))))), inl_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wn), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g)))), pr.trans(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), pr.add(B.nat_lit(2), pr.add(n, B.zero())), wn, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), pr.add(n, u))), g, B.zero(), hg0), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)))))),
                                                                B.lam(
                                                                    "hgne0", not_f(B.idf(B.nat(), g, B.zero())),
                                                                    lambda hgne0: pr.or_elim(
                                                                        B.idf(B.nat(), g, c0), not_f(B.idf(B.nat(), g, c0)), r_ty,
                                                                        B.lam("hgc0", B.idf(B.nat(), g, c0), lambda hgc0: inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wn), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))))), inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wn), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(u), pr.add(B.nat_lit(2), pr.add(n, u))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(u), pr.add(B.nat_lit(2), pr.add(n, u))))), c0, g, pr.sym(B.nat(), g, c0, hgc0), heq_c0)))),
                                                                        B.lam(
                                                                            "hgnec0", not_f(B.idf(B.nat(), g, c0)),
                                                                            lambda hgnec0: exfalso_f(
                                                                                r_ty,
                                                                                pr.or_elim(
                                                                                    fg.reads_w(B.app(B.fst(C), g), wp), fg.reads_w(B.app(B.fst(C), g), wn), B.empty(),
                                                                                    # 3 distinct readers `{0, c0, g}` of `wp` -> `3 <= 2` absurd!
                                                                                    B.lam("hrp", fg.reads_w(B.app(B.fst(C), g), wp), lambda hrp: B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(2), B.nat_lit(1), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(3), u)), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2), hwp2, B.app(B.const(self.d_wcnt_3readers_0ab), B.fst(C), B.succ(s1), wp, c0, g, pair_f(and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), not_f(B.idf(B.nat(), c0, g)))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(B.app(B.fst(C), c0), wp), fg.reads_w(B.app(B.fst(C), g), wp))), pair_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), not_f(B.idf(B.nat(), c0, g))), hc0_lt, pair_f(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), not_f(B.idf(B.nat(), c0, g)), pair_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1)), B.app(B.const(self.d_lt_of_le_ne), B.zero(), g, B.pair(pr.nat_le(B.zero(), g), g, B.refl_f(B.nat(), g)), B.lam("h", B.idf(B.nat(), B.zero(), g), lambda h: B.app(hgne0, pr.sym(B.nat(), B.zero(), g, h)))), B.fst(hg)), B.lam("h", B.idf(B.nat(), c0, g), lambda h: B.app(hgnec0, pr.sym(B.nat(), c0, g, h))))), pair_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(B.app(B.fst(C), c0), wp), fg.reads_w(B.app(B.fst(C), g), wp)), hr0p, pair_f(fg.reads_w(B.app(B.fst(C), c0), wp), fg.reads_w(B.app(B.fst(C), g), wp), hrcp, hrp))))))))),
                                                                                    # 2 distinct readers `{c0, g}` of `wn` -> `2 <= 1` absurd!
                                                                                    B.lam("hrn", fg.reads_w(B.app(B.fst(C), g), wn), lambda hrn: B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), B.zero(), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1), hwn1, B.app(B.const(ut.d_wcnt_ne2_ge2), B.fst(C), B.succ(s1), wn, c0, g, pair_f(and_f(pr.nat_lt(c0, B.succ(s1)), and_f(pr.nat_lt(g, B.succ(s1)), not_f(B.idf(B.nat(), c0, g)))), and_f(fg.reads_w(B.app(B.fst(C), c0), wn), fg.reads_w(B.app(B.fst(C), g), wn)), pair_f(pr.nat_lt(c0, B.succ(s1)), and_f(pr.nat_lt(g, B.succ(s1)), not_f(B.idf(B.nat(), c0, g))), B.snd(hc0_lt), pair_f(pr.nat_lt(g, B.succ(s1)), not_f(B.idf(B.nat(), c0, g)), B.fst(hg), B.lam("h", B.idf(B.nat(), c0, g), lambda h: B.app(hgnec0, pr.sym(B.nat(), c0, g, h))))), pair_f(fg.reads_w(B.app(B.fst(C), c0), wn), fg.reads_w(B.app(B.fst(C), g), wn), hrcn, hrn))))))),
                                                                                    B.snd(hg),
                                                                                ),
                                                                            ),
                                                                        ),
                                                                        B.app(B.const(pr.nat_eq_dec_d), g, c0),
                                                                    ),
                                                                ),
                                                                B.app(B.const(pr.nat_eq_dec_d), g, B.zero()),
                                                            )
                                                        )(or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wn), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))))))),
                                                    ),
                                                ),
                                                B.fst(B.snd(C)), hout,
                                            ),
                                            B.app(hcomp, y),
                                        ),
                                    ),
                                )
                            )(pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), n), B.fst(hxy), B.snd(hxy), B.fst(B.fst(hh)), B.fst(B.snd(B.fst(hh))), B.fst(B.snd(B.snd(B.fst(hh)))), B.snd(B.snd(B.snd(B.fst(hh)))), B.fst(B.fst(B.snd(hh))), B.snd(B.fst(B.snd(hh))), B.fst(B.snd(B.snd(hh))), B.fst(B.snd(B.snd(B.snd(hh)))), B.snd(B.snd(B.snd(B.snd(hh))))),
                        ),
                    ),
                ),
            ),
        )
        # Worker for `d_branch3a_sym` parameterized by `ord_b` (`F` = `(2+p, 2+n)`, `T` = `(2+n, 2+p)`)!
        b3a_ord_hh = lambda d, n, s1, p, q, c0, op0_eff, ord_b, f, C: and_f(
            and_f(
                and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))),
                and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(B.app(B.const(cc.basis_u2_d), op0_eff), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, B.fst(B.app(B.fst(C), c0)), ord_b, B.app(x, p), B.app(x, q)))))),
            ),
            and_f(
                and_f(
                    and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), and_f(fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), n)))),
                    and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), n)), B.nat_lit(1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n))))),
                ),
                and_f(hm.is_h2mixed(d, n, f), and_f(hm.is_2mixed(n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f)))),
            ),
        )
        d_branch3a_ord = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("op0_eff", cc.op_b2_ty), ("ord_b", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, p, q, c0, op0_eff, ord_b, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        self.p_u2_at_s(d, n, A17, D, s1),
                        B.arrow(b3a_ord_hh(d, n, s1, p, q, c0, op0_eff, ord_b, f, C), pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("op0_eff", cc.op_b2_ty), ("ord_b", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, p, q, c0, op0_eff, ord_b, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", self.p_u2_at_s(d, n, A17, D, s1),
                        lambda ihs: B.lam(
                            "hh", b3a_ord_hh(d, n, s1, p, q, c0, op0_eff, ord_b, f, C),
                            lambda hh: (
                                lambda op1, hc0_lt, hu2_op0, hev_c0, hreads, hcnts, hout, hfc, goal_ty: pr.or_elim(
                                    B.sigma("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, F, b), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, T, b))),
                                    B.sigma("rn", B.bool_t(), lambda rn: B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, a, b), bool_xor(rn, a)))),
                                    goal_ty,
                                    # Left: collapses at `b` -> `d_branch3a_contra`!
                                    B.lam(
                                        "hl", B.sigma("b", B.bool_t(), lambda b: B.idf(B.bool_t(), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, F, b), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, T, b))),
                                        lambda hl: (
                                            lambda b, hcoll: (
                                                lambda pxy: (
                                                    lambda x, y, hdiff, hfne: exfalso_f(
                                                        goal_ty,
                                                        B.app(
                                                            B.const(d_branch3a_contra), n, s1, p, q, c0, b, f, x, y, C, B.snd(B.snd(pxy)),
                                                            pair_f(
                                                                and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), and_f(fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), n))))),
                                                                and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), n)), B.nat_lit(1))), and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)))), and_f(cc.computes(n, B.succ(s1), C, f), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))))))),
                                                                pair_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), and_f(fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), n)))), hc0_lt, hreads),
                                                                pair_f(
                                                                    and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), n)), B.nat_lit(1))),
                                                                    and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)))), and_f(cc.computes(n, B.succ(s1), C, f), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0)))))),
                                                                    hcnts,
                                                                    pair_f(
                                                                        and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)))),
                                                                        and_f(cc.computes(n, B.succ(s1), C, f), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))))),
                                                                        hout,
                                                                        pair_f(
                                                                            cc.computes(n, B.succ(s1), C, f),
                                                                            B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0)))),
                                                                            B.snd(B.snd(B.snd(hfc))),
                                                                            pr.trans(
                                                                                B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))),
                                                                                B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, F, b),
                                                                                B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))),
                                                                                pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, B.app(x, p), B.app(x, q)), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, F, b), B.app(hev_c0, x), pr.trans(B.bool_t(), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, B.app(x, p), B.app(x, q)), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, F, B.app(x, q)), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, F, b), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, a, B.app(x, q))), B.app(x, p), F, B.fst(B.fst(hdiff))), pr.cong(B.bool_t(), B.bool_t(), B.lam("bv", B.bool_t(), lambda bv: B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, F, bv)), B.app(x, q), b, B.snd(B.fst(hdiff))))),
                                                                                pr.trans(B.bool_t(), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, F, b), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, T, b), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), hcoll, pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, T, b), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, B.app(y, p), B.app(y, q)), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, T, b), B.app(hev_c0, y), pr.trans(B.bool_t(), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, B.app(y, p), B.app(y, q)), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, T, B.app(y, q)), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, T, b), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, a, B.app(y, q))), B.app(y, p), T, B.fst(B.fst(B.snd(hdiff)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("bv", B.bool_t(), lambda bv: B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, T, bv)), B.app(y, q), b, B.snd(B.fst(B.snd(hdiff)))))))),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    )
                                                )(B.fst(pxy), B.fst(B.snd(pxy)), B.fst(B.snd(B.snd(pxy))), B.snd(B.snd(B.snd(pxy))))
                                            )(B.app(B.fst(B.snd(hfc)), p, q, B.fst(B.fst(hh)), F, b, T, b, B.lam("h", and_f(B.idf(B.bool_t(), F, T), B.idf(B.bool_t(), b, b)), lambda h: pr.false_ne_true(B.fst(h)))))
                                        )(B.fst(hl), B.snd(hl)),
                                    ),
                                    # Right: `c0` computes `rn ^ x_p` -> delete `c0` with `rw_w = 2+p`, `rn` via `d_del_ihs_go`!
                                    B.lam(
                                        "hr", B.sigma("rn", B.bool_t(), lambda rn: B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, a, b), bool_xor(rn, a)))),
                                        lambda hr: (
                                            lambda rn, heq_rn: B.app(
                                                B.const(self.d_del_ihs_go), d, n, A17, D, s1, c0, pr.add(B.nat_lit(2), p), rn, f, C, ihs,
                                                pair_f(pr.nat_le(c0, s1), pr.nat_lt(pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(pr.nat_le_pred_both_d), c0, s1, B.snd(hc0_lt)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(p), pr.add(n, c0), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_trans_d), B.succ(p), n, pr.add(n, c0), B.fst(B.fst(B.fst(hh))), B.pair(pr.nat_le(n, pr.add(n, c0)), c0, B.refl_f(B.nat(), pr.add(n, c0)))))),
                                                pair_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f)), B.fst(hfc), B.snd(B.snd(hfc))),
                                                B.lam(
                                                    "x", cc.assign_ty,
                                                    lambda x: pr.trans(
                                                        B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))),
                                                        bool_xor(rn, B.app(x, p)),
                                                        B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0), pr.add(B.nat_lit(2), p), rn),
                                                        pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, op1, ord_b, B.app(x, p), B.app(x, q)), bool_xor(rn, B.app(x, p)), B.app(hev_c0, x), B.app(heq_rn, B.app(x, p), B.app(x, q))),
                                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_xor(rn, u)), B.app(x, p), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, pr.add(B.nat_lit(2), p)), pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, pr.add(B.nat_lit(2), p)), B.app(x, p), B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), x)), B.zero(), c0, pr.add(B.nat_lit(2), p), B.pair(pr.nat_le(B.zero(), c0), c0, B.refl_f(B.nat(), c0)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), u))), n, pr.add(n, B.zero()), pr.sym(B.nat(), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(p), n, pr.nat_le_const(2, 2), B.fst(B.fst(B.fst(hh)))))))),
                                                    ),
                                                ),
                                            )
                                        )(B.fst(hr), B.snd(hr)),
                                    ),
                                    B.app(B.const(hm.d_u2_compose_split), op0_eff, op1, ord_b, pair_f(B.app(B.const(cc.basis_u2_d), op0_eff), B.app(B.const(cc.basis_u2_d), op1), hu2_op0, B.app(B.fst(B.snd(B.snd(hfc))), c0, B.snd(hc0_lt)))),
                                )
                            )(B.fst(B.app(B.fst(C), c0)), B.fst(B.snd(B.fst(hh))), B.fst(B.snd(B.snd(B.fst(hh)))), B.snd(B.snd(B.snd(B.fst(hh)))), B.fst(B.fst(B.snd(hh))), B.fst(B.snd(B.fst(B.snd(hh)))), B.snd(B.snd(B.fst(B.snd(hh)))), B.snd(B.snd(hh)), pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))),
                        ),
                    ),
                ),
            ),
        )
        # Public `d_branch3a_sym`: splits `c0`'s two inputs `(2+p, 2+n)` vs `(2+n, 2+p)` and calls `d_branch3a_ord`!
        b3a_hh_ty = lambda d, n, s1, p, q, c0, op0_eff, f, C: and_f(
            and_f(
                and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))),
                and_f(
                    and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))),
                    and_f(
                        and_f(B.app(B.const(cc.basis_u2_d), op0_eff), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q))))),
                        or_f(
                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), pr.add(B.nat_lit(2), n))),
                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), pr.add(B.nat_lit(2), n)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), pr.add(B.nat_lit(2), p))),
                        ),
                    ),
                ),
            ),
            and_f(
                and_f(
                    fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)),
                    and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), n)), B.nat_lit(1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n))))),
                ),
                and_f(hm.is_h2mixed(d, n, f), and_f(hm.is_2mixed(n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f)))),
            ),
        )
        self.d_branch3a_sym = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("op0_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, p, q, c0, op0_eff, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        self.p_u2_at_s(d, n, A17, D, s1),
                        B.arrow(b3a_hh_ty(d, n, s1, p, q, c0, op0_eff, f, C), pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("A17", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("op0_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda d, n, A17, D, s1, p, q, c0, op0_eff, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "ihs", self.p_u2_at_s(d, n, A17, D, s1),
                        lambda ihs: B.lam(
                            "hh", b3a_hh_ty(d, n, s1, p, q, c0, op0_eff, f, C),
                            lambda hh: (
                                lambda wp, wn, gc, hc0_lt, hop0, hior, hrest, hfc, goal_ty: (
                                    lambda rest2_ty, fc_ty, ev_wp, ev_wn: pr.or_elim(
                                        and_f(B.idf(B.nat(), B.fst(B.snd(gc)), wp), B.idf(B.nat(), B.snd(B.snd(gc)), wn)),
                                        and_f(B.idf(B.nat(), B.fst(B.snd(gc)), wn), B.idf(B.nat(), B.snd(B.snd(gc)), wp)),
                                        goal_ty,
                                        B.lam(
                                            "hl", and_f(B.idf(B.nat(), B.fst(B.snd(gc)), wp), B.idf(B.nat(), B.snd(B.snd(gc)), wn)),
                                            lambda hl: B.app(
                                                B.const(d_branch3a_ord), d, n, A17, D, s1, p, q, c0, op0_eff, F, f, C, ihs,
                                                pair_f(
                                                    and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(B.app(B.const(cc.basis_u2_d), op0_eff), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, B.fst(gc), F, B.app(x, p), B.app(x, q))))))),
                                                    and_f(and_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(gc, wp), fg.reads_w(gc, wn))), rest2_ty), fc_ty),
                                                    pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(B.app(B.const(cc.basis_u2_d), op0_eff), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, B.fst(gc), F, B.app(x, p), B.app(x, q)))))), B.fst(B.fst(hh)), pair_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(B.app(B.const(cc.basis_u2_d), op0_eff), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, B.fst(gc), F, B.app(x, p), B.app(x, q))))), hc0_lt, pair_f(B.app(B.const(cc.basis_u2_d), op0_eff), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, B.fst(gc), F, B.app(x, p), B.app(x, q)))), B.fst(hop0), B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(cc.eval_b2), B.fst(gc), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.fst(B.snd(gc))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc)))), B.app(B.const(cc.eval_b2), B.fst(gc), B.app(x, p), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q))), B.app(B.const(self.d_eval_table_at), n, B.fst(C), x, c0), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gc), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.fst(B.snd(gc))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc)))), B.app(B.const(cc.eval_b2), B.fst(gc), B.app(x, p), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc)))), B.app(B.const(cc.eval_b2), B.fst(gc), B.app(x, p), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q))), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gc), a, B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc))))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.fst(B.snd(gc))), B.app(x, p), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.fst(B.snd(gc))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, wp), B.app(x, p), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, u)), B.fst(B.snd(gc)), wp, B.fst(hl)), ev_wp(x))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gc), B.app(x, p), b)), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc))), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q)), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, wn), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, u)), B.snd(B.snd(gc)), wn, B.snd(hl)), ev_wn(x))))))))),
                                                    pair_f(and_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(gc, wp), fg.reads_w(gc, wn))), rest2_ty), fc_ty, pair_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(gc, wp), fg.reads_w(gc, wn))), rest2_ty, pair_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(gc, wp), fg.reads_w(gc, wn)), B.fst(hrest), pair_f(fg.reads_w(gc, wp), fg.reads_w(gc, wn), inl_f(B.idf(B.nat(), B.fst(B.snd(gc)), wp), B.idf(B.nat(), B.snd(B.snd(gc)), wp), B.fst(hl)), inr_f(B.idf(B.nat(), B.fst(B.snd(gc)), wn), B.idf(B.nat(), B.snd(B.snd(gc)), wn), B.snd(hl)))), B.snd(hrest)), hfc),
                                                ),
                                            ),
                                        ),
                                        B.lam(
                                            "hr", and_f(B.idf(B.nat(), B.fst(B.snd(gc)), wn), B.idf(B.nat(), B.snd(B.snd(gc)), wp)),
                                            lambda hr: B.app(
                                                B.const(d_branch3a_ord), d, n, A17, D, s1, p, q, c0, op0_eff, T, f, C, ihs,
                                                pair_f(
                                                    and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(B.app(B.const(cc.basis_u2_d), op0_eff), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, B.fst(gc), T, B.app(x, p), B.app(x, q))))))),
                                                    and_f(and_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(gc, wp), fg.reads_w(gc, wn))), rest2_ty), fc_ty),
                                                    pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(B.app(B.const(cc.basis_u2_d), op0_eff), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, B.fst(gc), T, B.app(x, p), B.app(x, q)))))), B.fst(B.fst(hh)), pair_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(B.app(B.const(cc.basis_u2_d), op0_eff), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, B.fst(gc), T, B.app(x, p), B.app(x, q))))), hc0_lt, pair_f(B.app(B.const(cc.basis_u2_d), op0_eff), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(hm.d_comp_u2), op0_eff, B.fst(gc), T, B.app(x, p), B.app(x, q)))), B.fst(hop0), B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(c0), pr.add(B.nat_lit(2), pr.add(n, c0))), B.app(B.const(cc.eval_b2), B.fst(gc), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.fst(B.snd(gc))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc)))), B.app(B.const(cc.eval_b2), B.fst(gc), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q)), B.app(x, p)), B.app(B.const(self.d_eval_table_at), n, B.fst(C), x, c0), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gc), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.fst(B.snd(gc))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc)))), B.app(B.const(cc.eval_b2), B.fst(gc), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q)), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc)))), B.app(B.const(cc.eval_b2), B.fst(gc), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q)), B.app(x, p)), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gc), a, B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc))))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.fst(B.snd(gc))), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q)), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.fst(B.snd(gc))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, wn), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, u)), B.fst(B.snd(gc)), wn, B.fst(hr)), ev_wn(x))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gc), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q)), b)), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc))), B.app(x, p), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, B.snd(B.snd(gc))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, wp), B.app(x, p), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, u)), B.snd(B.snd(gc)), wp, B.snd(hr)), ev_wp(x))))))))),
                                                    pair_f(and_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(gc, wp), fg.reads_w(gc, wn))), rest2_ty), fc_ty, pair_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(gc, wp), fg.reads_w(gc, wn))), rest2_ty, pair_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(gc, wp), fg.reads_w(gc, wn)), B.fst(hrest), pair_f(fg.reads_w(gc, wp), fg.reads_w(gc, wn), inr_f(B.idf(B.nat(), B.fst(B.snd(gc)), wp), B.idf(B.nat(), B.snd(B.snd(gc)), wp), B.snd(hr)), inl_f(B.idf(B.nat(), B.fst(B.snd(gc)), wn), B.idf(B.nat(), B.snd(B.snd(gc)), wn), B.fst(hr)))), B.snd(hrest)), hfc),
                                                ),
                                            ),
                                        ),
                                        hior,
                                    )
                                )(
                                    and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn)))),
                                    and_f(hm.is_h2mixed(d, n, f), and_f(hm.is_2mixed(n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f)))),
                                    lambda x: B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), x)), B.zero(), c0, wp, B.pair(pr.nat_le(B.zero(), c0), c0, B.refl_f(B.nat(), c0)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(wp, pr.add(B.nat_lit(2), u))), n, pr.add(n, B.zero()), pr.sym(B.nat(), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(p), n, pr.nat_le_const(2, 2), B.fst(B.fst(B.fst(hh)))))),
                                    lambda x: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), op0_eff, B.app(x, p), B.app(x, q)), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, wn), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, c0, pr.add(B.nat_lit(2), u))), n, pr.add(n, B.zero()), pr.sym(B.nat(), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n))), B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), x)), B.nat_lit(1), c0, pr.add(B.nat_lit(2), pr.add(n, B.zero())), B.fst(hc0_lt), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), pr.add(n, B.zero())), u)), B.succ(pr.add(B.nat_lit(2), pr.add(n, B.zero()))), pr.add(B.nat_lit(2), pr.add(n, B.nat_lit(1))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n, B.nat_lit(1))), B.succ(pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(ut.d_add_succ_r_2), n, B.zero())), B.app(B.const(pr.nat_le_refl_d), B.succ(pr.add(B.nat_lit(2), pr.add(n, B.zero()))))))), B.app(B.snd(hop0), x)),
                                )
                            )(pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), n), B.app(B.fst(C), c0), B.fst(B.snd(B.fst(hh))), B.fst(B.snd(B.snd(B.fst(hh)))), B.snd(B.snd(B.snd(B.fst(hh)))), B.fst(B.snd(hh)), B.snd(B.snd(hh)), pr.nat_le(A17, pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(n, B.succ(s1), B.fst(C))), D))),
                        ),
                    ),
                ),
            ),
        )

        # ------------------------------------------------------------------
        # Branch 3b (`d_branch3b`): `k1 == k2` (`g0` and `k1` both read `{2+p, 2+q}`, `wcnt(2+p)=wcnt(2+q)=2`)
        # -> `hm.d_u2_pair_collides` + `d_eval_agree_exc2` -> `Empty`!
        # ------------------------------------------------------------------
        d_branch3b_gate_step = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda n, s1, p, q, k1, x, y: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(
                            and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q))), and_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), q))))),
                            and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1)))))),
                        ),
                        B.pi(
                            "g", B.nat(),
                            lambda g: B.arrow(
                                and_f(pr.nat_lt(g, B.succ(s1)), or_f(fg.reads_w(B.app(B.fst(C), g), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), g), pr.add(B.nat_lit(2), q)))),
                                or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), pr.add(B.nat_lit(2), p)), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), pr.add(B.nat_lit(2), q)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g)))))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda n, s1, p, q, k1, x, y: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh",
                        and_f(and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q))), and_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), q))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))))))),
                        lambda hh: B.lam(
                            "g", B.nat(),
                            lambda g: B.lam(
                                "hg", and_f(pr.nat_lt(g, B.succ(s1)), or_f(fg.reads_w(B.app(B.fst(C), g), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), g), pr.add(B.nat_lit(2), q)))),
                                lambda hg: (
                                    lambda wp, wq, r_ty: pr.or_elim(
                                        B.idf(B.nat(), g, B.zero()), not_f(B.idf(B.nat(), g, B.zero())), r_ty,
                                        B.lam("hg0", B.idf(B.nat(), g, B.zero()), lambda hg0: inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wq), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))))), inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wq), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(u), pr.add(B.nat_lit(2), pr.add(n, u))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(u), pr.add(B.nat_lit(2), pr.add(n, u))))), B.zero(), g, pr.sym(B.nat(), g, B.zero(), hg0), B.fst(B.snd(B.snd(hh))))))),
                                        B.lam(
                                            "hgne0", not_f(B.idf(B.nat(), g, B.zero())),
                                            lambda hgne0: pr.or_elim(
                                                B.idf(B.nat(), g, k1), not_f(B.idf(B.nat(), g, k1)), r_ty,
                                                B.lam("hgk", B.idf(B.nat(), g, k1), lambda hgk: inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wp), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wq), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))))), inr_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), wq), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(u), pr.add(B.nat_lit(2), pr.add(n, u))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(u), pr.add(B.nat_lit(2), pr.add(n, u))))), k1, g, pr.sym(B.nat(), g, k1, hgk), B.snd(B.snd(B.snd(hh))))))),
                                                B.lam(
                                                    "hgnek", not_f(B.idf(B.nat(), g, k1)),
                                                    lambda hgnek: exfalso_f(
                                                        r_ty,
                                                        pr.or_elim(
                                                            fg.reads_w(B.app(B.fst(C), g), wp), fg.reads_w(B.app(B.fst(C), g), wq), B.empty(),
                                                            B.lam("hrp", fg.reads_w(B.app(B.fst(C), g), wp), lambda hrp: B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(2), B.nat_lit(1), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(3), u)), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2), B.fst(B.fst(B.snd(hh))), B.app(B.const(self.d_wcnt_3readers_0ab), B.fst(C), B.succ(s1), wp, k1, g, pair_f(and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), not_f(B.idf(B.nat(), k1, g)))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(B.app(B.fst(C), k1), wp), fg.reads_w(B.app(B.fst(C), g), wp))), pair_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), not_f(B.idf(B.nat(), k1, g))), B.fst(B.fst(hh)), pair_f(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), not_f(B.idf(B.nat(), k1, g)), pair_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1)), B.app(B.const(self.d_lt_of_le_ne), B.zero(), g, B.pair(pr.nat_le(B.zero(), g), g, B.refl_f(B.nat(), g)), B.lam("h", B.idf(B.nat(), B.zero(), g), lambda h: B.app(hgne0, pr.sym(B.nat(), B.zero(), g, h)))), B.fst(hg)), B.lam("h", B.idf(B.nat(), k1, g), lambda h: B.app(hgnek, pr.sym(B.nat(), k1, g, h))))), pair_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), and_f(fg.reads_w(B.app(B.fst(C), k1), wp), fg.reads_w(B.app(B.fst(C), g), wp)), B.fst(B.fst(B.snd(B.fst(hh)))), pair_f(fg.reads_w(B.app(B.fst(C), k1), wp), fg.reads_w(B.app(B.fst(C), g), wp), B.fst(B.snd(B.snd(B.fst(hh)))), hrp))))))))),
                                                            B.lam("hrq", fg.reads_w(B.app(B.fst(C), g), wq), lambda hrq: B.app(B.const(pr.nat_not_succ_le_zero_d), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(2), B.nat_lit(1), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(3), u)), fg.wcnt(B.fst(C), B.succ(s1), wq), B.nat_lit(2), B.snd(B.fst(B.snd(hh))), B.app(B.const(self.d_wcnt_3readers_0ab), B.fst(C), B.succ(s1), wq, k1, g, pair_f(and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), not_f(B.idf(B.nat(), k1, g)))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), wq), and_f(fg.reads_w(B.app(B.fst(C), k1), wq), fg.reads_w(B.app(B.fst(C), g), wq))), pair_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), not_f(B.idf(B.nat(), k1, g))), B.fst(B.fst(hh)), pair_f(and_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1))), not_f(B.idf(B.nat(), k1, g)), pair_f(pr.nat_le(B.nat_lit(1), g), pr.nat_lt(g, B.succ(s1)), B.app(B.const(self.d_lt_of_le_ne), B.zero(), g, B.pair(pr.nat_le(B.zero(), g), g, B.refl_f(B.nat(), g)), B.lam("h", B.idf(B.nat(), B.zero(), g), lambda h: B.app(hgne0, pr.sym(B.nat(), B.zero(), g, h)))), B.fst(hg)), B.lam("h", B.idf(B.nat(), k1, g), lambda h: B.app(hgnek, pr.sym(B.nat(), k1, g, h))))), pair_f(fg.reads_w(B.app(B.fst(C), B.zero()), wq), and_f(fg.reads_w(B.app(B.fst(C), k1), wq), fg.reads_w(B.app(B.fst(C), g), wq)), B.snd(B.fst(B.snd(B.fst(hh)))), pair_f(fg.reads_w(B.app(B.fst(C), k1), wq), fg.reads_w(B.app(B.fst(C), g), wq), B.snd(B.snd(B.snd(B.fst(hh)))), hrq))))))))),
                                                            B.snd(hg),
                                                        ),
                                                    ),
                                                ),
                                                B.app(B.const(pr.nat_eq_dec_d), g, k1),
                                            ),
                                        ),
                                        B.app(B.const(pr.nat_eq_dec_d), g, B.zero()),
                                    )
                                )(pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), q), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), pr.add(B.nat_lit(2), p)), or_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n, g)), pr.add(B.nat_lit(2), q)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(g), pr.add(B.nat_lit(2), pr.add(n, g))))))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_branch3b_contra = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t()), ("f", cc.boolfn_ty), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda n, s1, p, q, k1, a1, b1, a2, b2, f, x, y: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(hm.diff_on_2(p, q, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))),
                        B.arrow(
                            and_f(
                                and_f(
                                    and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))),
                                    and_f(
                                        and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q))),
                                        and_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), q))),
                                    ),
                                ),
                                and_f(
                                    and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))),
                                    and_f(
                                        and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q)))),
                                        and_f(
                                            cc.computes(n, B.succ(s1), C, f),
                                            and_f(
                                                B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))),
                                                B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1)))),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            B.empty(),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t()), ("f", cc.boolfn_ty), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda n, s1, p, q, k1, a1, b1, a2, b2, f, x, y: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hxy", and_f(hm.diff_on_2(p, q, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))),
                        lambda hxy: B.lam(
                            "hh",
                            and_f(and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q))), and_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), q))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q)))), and_f(cc.computes(n, B.succ(s1), C, f), and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))))))))),
                            lambda hh: (
                                lambda wp, wq, hdiff, hfne, hout, hcomp: B.app(
                                    hfne,
                                    pr.trans(
                                        B.bool_t(), B.app(f, x), cc.eval_circuit(n, B.succ(s1), C, x), B.app(f, y),
                                        pr.sym(B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x), B.app(f, x), B.app(hcomp, x)),
                                        pr.trans(
                                            B.bool_t(), cc.eval_circuit(n, B.succ(s1), C, x), cc.eval_circuit(n, B.succ(s1), C, y), B.app(f, y),
                                            B.app(
                                                B.const(self.d_eval_agree_exc2), n, B.succ(s1), wp, wq, B.fst(C), x, y,
                                                B.app(
                                                    B.const(self.d_eval_init_agree_exc2), p, q, wp, wq, x, y,
                                                    pair_f(
                                                        B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, p)), B.arrow(not_f(B.idf(B.nat(), k, q)), B.idf(B.bool_t(), B.app(x, k), B.app(y, k))))),
                                                        and_f(or_f(B.idf(B.nat(), wp, wp), or_f(B.idf(B.nat(), wp, wq), B.idf(B.bool_t(), B.app(x, p), B.app(y, p)))), or_f(B.idf(B.nat(), wq, wp), or_f(B.idf(B.nat(), wq, wq), B.idf(B.bool_t(), B.app(x, q), B.app(y, q))))),
                                                        B.snd(B.snd(hdiff)),
                                                        pair_f(
                                                            or_f(B.idf(B.nat(), wp, wp), or_f(B.idf(B.nat(), wp, wq), B.idf(B.bool_t(), B.app(x, p), B.app(y, p)))),
                                                            or_f(B.idf(B.nat(), wq, wp), or_f(B.idf(B.nat(), wq, wq), B.idf(B.bool_t(), B.app(x, q), B.app(y, q)))),
                                                            inl_f(B.idf(B.nat(), wp, wp), or_f(B.idf(B.nat(), wp, wq), B.idf(B.bool_t(), B.app(x, p), B.app(y, p))), B.refl_f(B.nat(), wp)),
                                                            inr_f(B.idf(B.nat(), wq, wp), or_f(B.idf(B.nat(), wq, wq), B.idf(B.bool_t(), B.app(x, q), B.app(y, q))), inl_f(B.idf(B.nat(), wq, wq), B.idf(B.bool_t(), B.app(x, q), B.app(y, q)), B.refl_f(B.nat(), wq))),
                                                        ),
                                                    ),
                                                ),
                                                B.app(
                                                    B.const(d_branch3b_gate_step), n, s1, p, q, k1, x, y, C,
                                                    pair_f(
                                                        and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), wp), fg.reads_w(B.app(B.fst(C), B.zero()), wq)), and_f(fg.reads_w(B.app(B.fst(C), k1), wp), fg.reads_w(B.app(B.fst(C), k1), wq)))),
                                                        and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wq), B.nat_lit(2))), and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1)))))),
                                                        B.fst(hh),
                                                        pair_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wq), B.nat_lit(2))), and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))))), B.fst(B.snd(hh)), B.snd(B.snd(B.snd(B.snd(hh))))),
                                                    ),
                                                ),
                                                B.fst(B.snd(C)), hout,
                                            ),
                                            B.app(hcomp, y),
                                        ),
                                    ),
                                )
                            )(pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), q), B.fst(hxy), B.snd(hxy), B.fst(B.snd(B.snd(hh))), B.fst(B.snd(B.snd(B.snd(hh))))),
                        ),
                    ),
                ),
            ),
        )
        d_b3b_go_hh_ty = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.arrow(cc.circuit_ty(n, B.succ(s1)), B.sort_f(0)),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: and_f(
                        and_f(
                            and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))),
                            and_f(
                                and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))),
                                and_f(
                                    and_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.zero()))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), B.app(x, p), B.app(x, q))))),
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), op1_eff, B.app(x, p), B.app(x, q)))),
                                ),
                            ),
                        ),
                        and_f(
                            and_f(
                                and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q))),
                                and_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), q))),
                            ),
                            and_f(
                                and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))),
                                and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q)))), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        b3b_go_hh_ty = lambda n, s1, p, q, k1, op1_eff, f, C: B.app(B.const(d_b3b_go_hh_ty), n, s1, p, q, k1, op1_eff, f, C)
        d_branch3b_lift_eq = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("gs", rw.gates_ty), ("p", B.nat()), ("q", B.nat()), ("gi", B.nat()), ("opi", cc.op_b2_ty), ("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t()), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda n, gs, p, q, gi, opi, a1, b1, a2, b2, x, y: B.arrow(
                    B.pi("z", cc.assign_ty, lambda z: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gs, z, B.succ(gi), pr.add(B.nat_lit(2), pr.add(n, gi))), B.app(B.const(cc.eval_b2), opi, B.app(z, p), B.app(z, q)))),
                    B.arrow(
                        B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), opi, a1, b1), B.app(B.const(cc.eval_b2), opi, a2, b2)),
                        B.arrow(
                            hm.diff_on_2(p, q, a1, b1, a2, b2, x, y),
                            B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gs, x, B.succ(gi), pr.add(B.nat_lit(2), pr.add(n, gi))), B.app(B.const(cc.eval_table_d), n, gs, y, B.succ(gi), pr.add(B.nat_lit(2), pr.add(n, gi)))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("gs", rw.gates_ty), ("p", B.nat()), ("q", B.nat()), ("gi", B.nat()), ("opi", cc.op_b2_ty), ("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t()), ("x", cc.assign_ty), ("y", cc.assign_ty)],
                lambda n, gs, p, q, gi, opi, a1, b1, a2, b2, x, y: B.lam(
                    "hevi", B.pi("z", cc.assign_ty, lambda z: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gs, z, B.succ(gi), pr.add(B.nat_lit(2), pr.add(n, gi))), B.app(B.const(cc.eval_b2), opi, B.app(z, p), B.app(z, q)))),
                    lambda hevi: B.lam(
                        "hei", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), opi, a1, b1), B.app(B.const(cc.eval_b2), opi, a2, b2)),
                        lambda hei: B.lam(
                            "hdiff", hm.diff_on_2(p, q, a1, b1, a2, b2, x, y),
                            lambda hdiff: pr.trans(
                                B.bool_t(), B.app(B.const(cc.eval_table_d), n, gs, x, B.succ(gi), pr.add(B.nat_lit(2), pr.add(n, gi))),
                                B.app(B.const(cc.eval_b2), opi, a1, b1),
                                B.app(B.const(cc.eval_table_d), n, gs, y, B.succ(gi), pr.add(B.nat_lit(2), pr.add(n, gi))),
                                pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gs, x, B.succ(gi), pr.add(B.nat_lit(2), pr.add(n, gi))), B.app(B.const(cc.eval_b2), opi, B.app(x, p), B.app(x, q)), B.app(B.const(cc.eval_b2), opi, a1, b1), B.app(hevi, x), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), opi, B.app(x, p), B.app(x, q)), B.app(B.const(cc.eval_b2), opi, a1, B.app(x, q)), B.app(B.const(cc.eval_b2), opi, a1, b1), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), opi, a, B.app(x, q))), B.app(x, p), a1, B.fst(B.fst(hdiff))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), opi, a1, b)), B.app(x, q), b1, B.snd(B.fst(hdiff))))),
                                pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), opi, a1, b1), B.app(B.const(cc.eval_b2), opi, a2, b2), B.app(B.const(cc.eval_table_d), n, gs, y, B.succ(gi), pr.add(B.nat_lit(2), pr.add(n, gi))), hei, pr.sym(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gs, y, B.succ(gi), pr.add(B.nat_lit(2), pr.add(n, gi))), B.app(B.const(cc.eval_b2), opi, a2, b2), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gs, y, B.succ(gi), pr.add(B.nat_lit(2), pr.add(n, gi))), B.app(B.const(cc.eval_b2), opi, B.app(y, p), B.app(y, q)), B.app(B.const(cc.eval_b2), opi, a2, b2), B.app(hevi, y), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), opi, B.app(y, p), B.app(y, q)), B.app(B.const(cc.eval_b2), opi, a2, B.app(y, q)), B.app(B.const(cc.eval_b2), opi, a2, b2), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), opi, a, B.app(y, q))), B.app(y, p), a2, B.fst(B.fst(B.snd(hdiff)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), opi, a2, b)), B.app(y, q), b2, B.snd(B.fst(B.snd(hdiff)))))))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_branch3b_go_xy = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        b3b_go_hh_ty(n, s1, p, q, k1, op1_eff, f, C),
                        B.pis(
                            [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                            lambda a1, b1, a2, b2: B.arrow(
                                B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a1, b1), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a2, b2)),
                                B.arrow(
                                    B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1_eff, a1, b1), B.app(B.const(cc.eval_b2), op1_eff, a2, b2)),
                                    B.pis(
                                        [("x", cc.assign_ty), ("y", cc.assign_ty)],
                                        lambda x, y: B.arrow(
                                            and_f(hm.diff_on_2(p, q, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))),
                                            B.empty(),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh", b3b_go_hh_ty(n, s1, p, q, k1, op1_eff, f, C),
                        lambda hh: B.lams(
                            [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                            lambda a1, b1, a2, b2: B.lam(
                                "he0", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a1, b1), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a2, b2)),
                                lambda he0: B.lam(
                                    "he1", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1_eff, a1, b1), B.app(B.const(cc.eval_b2), op1_eff, a2, b2)),
                                    lambda he1: B.lams(
                                        [("x", cc.assign_ty), ("y", cc.assign_ty)],
                                        lambda x, y: B.lam(
                                            "hxy", and_f(hm.diff_on_2(p, q, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))),
                                            lambda hxy: (
                                                lambda op0, hk1_lt, hev0, hevk, hreads, hcnts, hout, hcomp: B.app(
                                                    B.const(d_branch3b_contra), n, s1, p, q, k1, a1, b1, a2, b2, f, x, y, C, hxy,
                                                    pair_f(
                                                        and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q))), and_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), q))))),
                                                        and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q)))), and_f(cc.computes(n, B.succ(s1), C, f), and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1)))))))),
                                                        pair_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q))), and_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), q)))), hk1_lt, hreads),
                                                        pair_f(
                                                            and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))),
                                                            and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q)))), and_f(cc.computes(n, B.succ(s1), C, f), and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))))))),
                                                            hcnts,
                                                            pair_f(
                                                                and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q)))),
                                                                and_f(cc.computes(n, B.succ(s1), C, f), and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1)))))),
                                                                hout,
                                                                pair_f(
                                                                    cc.computes(n, B.succ(s1), C, f),
                                                                    and_f(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))))),
                                                                    hcomp,
                                                                    pair_f(
                                                                        B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero())))),
                                                                        B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_table_d), n, B.fst(C), y, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1)))),
                                                                        B.app(B.const(d_branch3b_lift_eq), n, B.fst(C), p, q, B.zero(), op0, a1, b1, a2, b2, x, y, hev0, he0, B.fst(hxy)),
                                                                        B.app(B.const(d_branch3b_lift_eq), n, B.fst(C), p, q, k1, op1_eff, a1, b1, a2, b2, x, y, hevk, he1, B.fst(hxy)),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                )
                                            )(B.fst(B.app(B.fst(C), B.zero())), B.fst(B.snd(B.fst(hh))), B.snd(B.fst(B.snd(B.snd(B.fst(hh))))), B.snd(B.snd(B.snd(B.fst(hh)))), B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh))), B.fst(B.snd(B.snd(B.snd(hh)))), B.snd(B.snd(B.snd(B.snd(B.snd(hh)))))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_branch3b_go_pxy = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        b3b_go_hh_ty(n, s1, p, q, k1, op1_eff, f, C),
                        B.pis(
                            [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                            lambda a1, b1, a2, b2: B.arrow(
                                B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a1, b1), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a2, b2)),
                                B.arrow(
                                    B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1_eff, a1, b1), B.app(B.const(cc.eval_b2), op1_eff, a2, b2)),
                                    B.arrow(
                                        B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(p, q, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))))),
                                        B.empty(),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh", b3b_go_hh_ty(n, s1, p, q, k1, op1_eff, f, C),
                        lambda hh: B.lams(
                            [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                            lambda a1, b1, a2, b2: B.lam(
                                "he0", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a1, b1), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a2, b2)),
                                lambda he0: B.lam(
                                    "he1", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1_eff, a1, b1), B.app(B.const(cc.eval_b2), op1_eff, a2, b2)),
                                    lambda he1: B.lam(
                                        "pxy", B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(p, q, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))))),
                                        lambda pxy: B.app(B.const(d_branch3b_go_xy), n, s1, p, q, k1, op1_eff, f, C, hh, a1, b1, a2, b2, he0, he1, B.fst(pxy), B.fst(B.snd(pxy)), B.snd(B.snd(pxy))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_branch3b_go_coll = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        b3b_go_hh_ty(n, s1, p, q, k1, op1_eff, f, C),
                        B.pis(
                            [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                            lambda a1, b1, a2, b2: B.arrow(
                                not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                                B.arrow(
                                    B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a1, b1), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a2, b2)),
                                    B.arrow(
                                        B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1_eff, a1, b1), B.app(B.const(cc.eval_b2), op1_eff, a2, b2)),
                                        B.empty(),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh", b3b_go_hh_ty(n, s1, p, q, k1, op1_eff, f, C),
                        lambda hh: B.lams(
                            [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                            lambda a1, b1, a2, b2: B.lam(
                                "hne", not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                                lambda hne: B.lam(
                                    "he0", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a1, b1), B.app(B.const(cc.eval_b2), B.fst(B.app(B.fst(C), B.zero())), a2, b2)),
                                    lambda he0: B.lam(
                                        "he1", B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), op1_eff, a1, b1), B.app(B.const(cc.eval_b2), op1_eff, a2, b2)),
                                        lambda he1: B.app(
                                            B.const(d_branch3b_go_pxy), n, s1, p, q, k1, op1_eff, f, C, hh, a1, b1, a2, b2, he0, he1,
                                            B.app(B.fst(B.snd(B.snd(B.snd(B.snd(hh))))), p, q, B.fst(B.fst(hh)), a1, b1, a2, b2, hne),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_branch3b_go_pcoll = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        b3b_go_hh_ty(n, s1, p, q, k1, op1_eff, f, C),
                        B.arrow(hm.u2_pair_coll_ty(B.fst(B.app(B.fst(C), B.zero())), op1_eff), B.empty()),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh", b3b_go_hh_ty(n, s1, p, q, k1, op1_eff, f, C),
                        lambda hh: B.lam(
                            "pcoll", hm.u2_pair_coll_ty(B.fst(B.app(B.fst(C), B.zero())), op1_eff),
                            lambda pcoll: B.app(
                                B.const(d_branch3b_go_coll), n, s1, p, q, k1, op1_eff, f, C, hh,
                                B.fst(pcoll), B.fst(B.snd(pcoll)), B.fst(B.snd(B.snd(pcoll))), B.fst(B.snd(B.snd(B.snd(pcoll)))),
                                B.fst(B.snd(B.snd(B.snd(B.snd(pcoll))))),
                                B.fst(B.snd(B.snd(B.snd(B.snd(B.snd(pcoll)))))),
                                B.snd(B.snd(B.snd(B.snd(B.snd(B.snd(pcoll)))))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_branch3b_go = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(b3b_go_hh_ty(n, s1, p, q, k1, op1_eff, f, C), B.empty()),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("op1_eff", cc.op_b2_ty), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, op1_eff, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh", b3b_go_hh_ty(n, s1, p, q, k1, op1_eff, f, C),
                        lambda hh: B.app(
                            B.const(d_branch3b_go_pcoll), n, s1, p, q, k1, op1_eff, f, C, hh,
                            B.app(B.const(hm.d_u2_pair_collides), B.fst(B.app(B.fst(C), B.zero())), op1_eff, B.fst(B.fst(B.snd(B.snd(B.fst(hh)))))),
                        ),
                    ),
                ),
            ),
        )
        self.d_branch3b = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, f: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(
                            and_f(
                                and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))),
                                and_f(
                                    and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))),
                                    and_f(
                                        and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), and_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.zero()))))),
                                        or_f(
                                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), pr.add(B.nat_lit(2), q))),
                                            and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), pr.add(B.nat_lit(2), p))),
                                        ),
                                    ),
                                ),
                            ),
                            and_f(
                                and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))),
                                and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q)))), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))),
                            ),
                        ),
                        B.empty(),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("k1", B.nat()), ("f", cc.boolfn_ty)],
                lambda n, s1, p, q, k1, f: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh",
                        and_f(and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), and_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.zero()))))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), pr.add(B.nat_lit(2), p))))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q)))), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))))),
                        lambda hh: (
                            lambda wp, wq, g0, gk, hpq, hk1_lt, hg0, hior: (
                                lambda snd_hh_ty, ev_var, hr0, hev0: pr.or_elim(
                                    and_f(B.idf(B.nat(), B.fst(B.snd(gk)), wp), B.idf(B.nat(), B.snd(B.snd(gk)), wq)),
                                    and_f(B.idf(B.nat(), B.fst(B.snd(gk)), wq), B.idf(B.nat(), B.snd(B.snd(gk)), wp)),
                                    B.empty(),
                                    B.lam(
                                        "hl", and_f(B.idf(B.nat(), B.fst(B.snd(gk)), wp), B.idf(B.nat(), B.snd(B.snd(gk)), wq)),
                                        lambda hl: B.app(
                                            B.const(d_branch3b_go), n, s1, p, q, k1, B.fst(gk), f, C,
                                            pair_f(
                                                and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(hm.u2_nondeg_ty(B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, p), B.app(x, q))))))),
                                                and_f(and_f(and_f(fg.reads_w(g0, wp), fg.reads_w(g0, wq)), and_f(fg.reads_w(gk, wp), fg.reads_w(gk, wq))), snd_hh_ty),
                                                pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(hm.u2_nondeg_ty(B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, p), B.app(x, q)))))), hpq, pair_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(hm.u2_nondeg_ty(B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, p), B.app(x, q))))), hk1_lt, pair_f(and_f(hm.u2_nondeg_ty(B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, p), B.app(x, q)))), pair_f(hm.u2_nondeg_ty(B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q)))), B.snd(B.snd(hg0)), hev0), B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.fst(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk)))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, p), B.app(x, q)), B.app(B.const(self.d_eval_table_at), n, B.fst(C), x, k1), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.fst(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk)))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, p), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk)))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, p), B.app(x, q)), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gk), a, B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk))))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.fst(B.snd(gk))), B.app(x, p), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.fst(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, wp), B.app(x, p), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, u)), B.fst(B.snd(gk)), wp, B.fst(hl)), ev_var(x, p, B.fst(hpq)))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, p), b)), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk))), B.app(x, q), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, wq), B.app(x, q), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, u)), B.snd(B.snd(gk)), wq, B.snd(hl)), ev_var(x, q, B.fst(B.snd(hpq))))))))))),
                                                pair_f(and_f(and_f(fg.reads_w(g0, wp), fg.reads_w(g0, wq)), and_f(fg.reads_w(gk, wp), fg.reads_w(gk, wq))), snd_hh_ty, pair_f(and_f(fg.reads_w(g0, wp), fg.reads_w(g0, wq)), and_f(fg.reads_w(gk, wp), fg.reads_w(gk, wq)), hr0, pair_f(fg.reads_w(gk, wp), fg.reads_w(gk, wq), inl_f(B.idf(B.nat(), B.fst(B.snd(gk)), wp), B.idf(B.nat(), B.snd(B.snd(gk)), wp), B.fst(hl)), inr_f(B.idf(B.nat(), B.fst(B.snd(gk)), wq), B.idf(B.nat(), B.snd(B.snd(gk)), wq), B.snd(hl)))), B.snd(hh)),
                                            ),
                                        ),
                                    ),
                                    B.lam(
                                        "hr", and_f(B.idf(B.nat(), B.fst(B.snd(gk)), wq), B.idf(B.nat(), B.snd(B.snd(gk)), wp)),
                                        lambda hr: B.app(
                                            B.const(d_branch3b_go), n, s1, p, q, k1, self.swap_op(B.fst(gk)), f, C,
                                            pair_f(
                                                and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(hm.u2_nondeg_ty(B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), self.swap_op(B.fst(gk)), B.app(x, p), B.app(x, q))))))),
                                                and_f(and_f(and_f(fg.reads_w(g0, wp), fg.reads_w(g0, wq)), and_f(fg.reads_w(gk, wp), fg.reads_w(gk, wq))), snd_hh_ty),
                                                pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(hm.u2_nondeg_ty(B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), self.swap_op(B.fst(gk)), B.app(x, p), B.app(x, q)))))), hpq, pair_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(hm.u2_nondeg_ty(B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), self.swap_op(B.fst(gk)), B.app(x, p), B.app(x, q))))), hk1_lt, pair_f(and_f(hm.u2_nondeg_ty(B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), self.swap_op(B.fst(gk)), B.app(x, p), B.app(x, q)))), pair_f(hm.u2_nondeg_ty(B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q)))), B.snd(B.snd(hg0)), hev0), B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, q), B.app(x, p)), B.app(B.const(cc.eval_b2), self.swap_op(B.fst(gk)), B.app(x, p), B.app(x, q)), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(k1), pr.add(B.nat_lit(2), pr.add(n, k1))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.fst(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk)))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, q), B.app(x, p)), B.app(B.const(self.d_eval_table_at), n, B.fst(C), x, k1), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.fst(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk)))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, q), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk)))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, q), B.app(x, p)), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gk), a, B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk))))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.fst(B.snd(gk))), B.app(x, q), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.fst(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, wq), B.app(x, q), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, u)), B.fst(B.snd(gk)), wq, B.fst(hr)), ev_var(x, q, B.fst(B.snd(hpq))))), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, q), b)), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk))), B.app(x, p), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, B.snd(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, wp), B.app(x, p), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, B.fst(C), x, k1, u)), B.snd(B.snd(gk)), wp, B.snd(hr)), ev_var(x, p, B.fst(hpq)))))), pr.sym(B.bool_t(), B.app(B.const(cc.eval_b2), self.swap_op(B.fst(gk)), B.app(x, p), B.app(x, q)), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(x, q), B.app(x, p)), B.app(B.const(self.d_swap_op_eval), B.fst(gk), B.app(x, p), B.app(x, q)))))))),
                                                pair_f(and_f(and_f(fg.reads_w(g0, wp), fg.reads_w(g0, wq)), and_f(fg.reads_w(gk, wp), fg.reads_w(gk, wq))), snd_hh_ty, pair_f(and_f(fg.reads_w(g0, wp), fg.reads_w(g0, wq)), and_f(fg.reads_w(gk, wp), fg.reads_w(gk, wq)), hr0, pair_f(fg.reads_w(gk, wp), fg.reads_w(gk, wq), inr_f(B.idf(B.nat(), B.fst(B.snd(gk)), wp), B.idf(B.nat(), B.snd(B.snd(gk)), wp), B.snd(hr)), inl_f(B.idf(B.nat(), B.fst(B.snd(gk)), wq), B.idf(B.nat(), B.snd(B.snd(gk)), wq), B.fst(hr)))), B.snd(hh)),
                                            ),
                                        ),
                                    ),
                                    hior,
                                )
                            )(
                                and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wq), B.nat_lit(2))), and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wq))), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)))),
                                lambda x, r, hr: B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, B.fst(C), x)), B.zero(), k1, pr.add(B.nat_lit(2), r), B.pair(pr.nat_le(B.zero(), k1), k1, B.refl_f(B.nat(), k1)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), u))), n, pr.add(n, B.zero()), pr.sym(B.nat(), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(r), n, pr.nat_le_const(2, 2), hr))),
                                pair_f(fg.reads_w(g0, wp), fg.reads_w(g0, wq), inl_f(B.idf(B.nat(), B.fst(B.snd(g0)), wp), B.idf(B.nat(), B.snd(B.snd(g0)), wp), B.fst(hg0)), inr_f(B.idf(B.nat(), B.fst(B.snd(g0)), wq), B.idf(B.nat(), B.snd(B.snd(g0)), wq), B.fst(B.snd(hg0)))),
                                B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n, B.zero()))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q)), B.app(B.const(self.d_eval_table_at), n, B.fst(C), x, B.zero()), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, u), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0))))), B.fst(B.snd(g0)), wp, B.fst(hg0)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(B.const(cc.eval_init_d), x, u))), B.snd(B.snd(g0)), wq, B.fst(B.snd(hg0)))))),
                            )
                        )(pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), q), B.app(B.fst(C), B.zero()), B.app(B.fst(C), k1), B.fst(B.fst(hh)), B.fst(B.snd(B.fst(hh))), B.fst(B.snd(B.snd(B.fst(hh)))), B.snd(B.snd(B.snd(B.fst(hh))))),
                    ),
                ),
            ),
        )

    def _init_branch_4(self) -> None:
        sb, pr, cc, ge, rw, hm, fg, ut, gt = (
            self.sb, self.pr, self.cc, self.ge, self.rw, self.hm, self.fg, self.ut, self.gt
        )
        F, T = B.false_v(), B.true_v()

        # ------------------------------------------------------------------
        # Branch 4 (`d_branch4_sym`): `2 <= wcnt(2+n+succ k1_1)`, `wcnt(2+n) = 1`, `k1 = succ k1_1` reads `2+p` (nondeg U2)
        # -> `sub x_p = bk` -> `del g0` (`d_with_del_ckt_full`, `F2 <= F1`) -> `del const k1_1` (`2 <= kpins`)
        # -> `d_drain_k_pins` (+8) -> `5 + 5 + 8 = 18 >= 17` (`d_drain2_del2_arith`)!
        # ------------------------------------------------------------------
        d_branch4_del2_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("k1_1", B.nat()), ("cw", B.nat()), ("out_neg", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, k1_1, cw, out_neg, f2: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(s2)),
                    lambda C2: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(
                                    and_f(pr.nat_le(k1_1, s2), pr.nat_lt(cw, B.nat_lit(2))),
                                    and_f(
                                        pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), pr.add(n1, k1_1)))),
                                        and_f(hm.is_h2mixed(d, n1, f2), and_f(cc.computes(n1, B.succ(s2), C2, f2), ut.all_live_from(B.zero(), n1, B.succ(s2), C2))),
                                    ),
                                ),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), cw, F))),
                                    B.pi(
                                        "C3", cc.circuit_ty(n1, s2),
                                        lambda C3: B.arrow(
                                            fg.del_wire_spec(n1, B.fst(C2), k1_1, cw, F, B.fst(C3)),
                                            B.arrow(
                                                B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), cw, F, B.fst(B.snd(C2))))),
                                                B.arrow(
                                                    cc.in_basis(n1, s2, B.const(cc.basis_u2_d), C3),
                                                    B.arrow(
                                                        B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), cw, F)), B.idf(B.bool_t(), cc.eval_circuit(n1, s2, C3, x), bool_xor(out_neg, cc.eval_circuit(n1, B.succ(s2), C2, x))))),
                                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(s2), B.fst(C2))), D)),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("k1_1", B.nat()), ("cw", B.nat()), ("out_neg", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, k1_1, cw, out_neg, f2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(s2)),
                    lambda C2: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh",
                                and_f(and_f(pr.nat_le(k1_1, s2), pr.nat_lt(cw, B.nat_lit(2))), and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), pr.add(n1, k1_1)))), and_f(hm.is_h2mixed(d, n1, f2), and_f(cc.computes(n1, B.succ(s2), C2, f2), ut.all_live_from(B.zero(), n1, B.succ(s2), C2))))),
                                lambda hh: B.lam(
                                    "heq_k", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), cw, F))),
                                    lambda heq_k: B.lam(
                                        "C3", cc.circuit_ty(n1, s2),
                                        lambda C3: B.lam(
                                            "dws", fg.del_wire_spec(n1, B.fst(C2), k1_1, cw, F, B.fst(C3)),
                                            lambda dws: B.lam(
                                                "how3", B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), cw, F, B.fst(B.snd(C2))))),
                                                lambda how3: B.lam(
                                                    "hu2_3", cc.in_basis(n1, s2, B.const(cc.basis_u2_d), C3),
                                                    lambda hu2_3: B.lam(
                                                        "hev3", B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), cw, F)), B.idf(B.bool_t(), cc.eval_circuit(n1, s2, C3, x), bool_xor(out_neg, cc.eval_circuit(n1, B.succ(s2), C2, x))))),
                                                        lambda hev3: (
                                                            lambda f3, hk_s2, hcw_lt, hcw_tw: B.app(
                                                                B.const(self.d_drain2_del2_arith), A, D, s2, ut.kpins_from(k1_1, s2, B.fst(C3)), fg.fge2(n1, B.succ(s2), B.fst(C2)), fg.fge2(n1, s2, B.fst(C3)),
                                                                pair_f(
                                                                    pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), ut.kpins_from(k1_1, s2, B.fst(C3)))), pr.add(pr.add(pr.mul(B.nat_lit(5), s2), fg.fge2(n1, s2, B.fst(C3))), D)),
                                                                    and_f(pr.nat_le(B.nat_lit(2), ut.kpins_from(k1_1, s2, B.fst(C3))), pr.nat_le(fg.fge2(n1, s2, B.fst(C3)), fg.fge2(n1, B.succ(s2), B.fst(C2)))),
                                                                    B.app(
                                                                        B.const(ut.d_drain_k_pins), d, n1, A, D, s2, hdn, ihn, k1_1, f3, C3,
                                                                        pair_f(
                                                                            hm.is_h2mixed(d, n1, f3),
                                                                            and_f(cc.in_basis(n1, s2, B.const(cc.basis_u2_d), C3), and_f(cc.computes(n1, s2, C3, f3), ut.all_live_from(k1_1, n1, s2, C3))),
                                                                            B.app(B.const(ut.d_h2mixed_xor), d, n1, out_neg, f2, B.fst(B.snd(B.snd(hh)))),
                                                                            pair_f(
                                                                                cc.in_basis(n1, s2, B.const(cc.basis_u2_d), C3),
                                                                                and_f(cc.computes(n1, s2, C3, f3), ut.all_live_from(k1_1, n1, s2, C3)),
                                                                                hu2_3,
                                                                                pair_f(
                                                                                    cc.computes(n1, s2, C3, f3), ut.all_live_from(k1_1, n1, s2, C3),
                                                                                    B.app(B.const(ut.d_comp_of_hev2), n1, s2, k1_1, cw, F, out_neg, f2, C2, C3, B.fst(B.snd(B.snd(B.snd(hh)))), heq_k, hev3),
                                                                                    B.app(B.const(ut.d_all_live_from_del_go), B.zero(), k1_1, n1, s2, k1_1, cw, F, C2, C3, pair_f(pr.nat_le(k1_1, s2), pr.nat_lt(cw, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), hk_s2, hcw_tw), pair_f(pr.nat_le(k1_1, k1_1), and_f(pr.nat_le(B.zero(), B.succ(k1_1)), ut.all_live_from(B.zero(), n1, B.succ(s2), C2)), B.app(B.const(pr.nat_le_refl_d), k1_1), pair_f(pr.nat_le(B.zero(), B.succ(k1_1)), ut.all_live_from(B.zero(), n1, B.succ(s2), C2), B.pair(pr.nat_le(B.zero(), B.succ(k1_1)), B.succ(k1_1), B.refl_f(B.nat(), B.succ(k1_1))), B.snd(B.snd(B.snd(B.snd(hh)))))), dws, how3),
                                                                                ),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                    pair_f(
                                                                        pr.nat_le(B.nat_lit(2), ut.kpins_from(k1_1, s2, B.fst(C3))),
                                                                        pr.nat_le(fg.fge2(n1, s2, B.fst(C3)), fg.fge2(n1, B.succ(s2), B.fst(C2))),
                                                                        B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), fg.wcnt(B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), ut.kpins_from(k1_1, s2, B.fst(C3)), B.fst(B.snd(hh)), B.app(B.const(self.d_kpins_del_const_self), n1, s2, B.fst(C2), B.fst(C3), k1_1, cw, F, pair_f(and_f(pr.nat_le(k1_1, s2), pr.nat_lt(cw, B.nat_lit(2))), and_f(B.app(B.const(cc.acyclic_d), n1, B.succ(s2), B.fst(C2)), fg.del_wire_spec(n1, B.fst(C2), k1_1, cw, F, B.fst(C3))), B.fst(hh), pair_f(B.app(B.const(cc.acyclic_d), n1, B.succ(s2), B.fst(C2)), fg.del_wire_spec(n1, B.fst(C2), k1_1, cw, F, B.fst(C3)), B.fst(B.snd(B.snd(C2))), dws)))),
                                                                        B.app(B.const(fg.d_fge2_del_const), n1, s2, B.fst(C2), B.fst(C3), k1_1, cw, F, pair_f(pr.nat_le(k1_1, s2), and_f(pr.nat_lt(cw, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C2), k1_1, cw, F, B.fst(C3))), hk_s2, pair_f(pr.nat_lt(cw, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C2), k1_1, cw, F, B.fst(C3)), hcw_lt, dws))),
                                                                    ),
                                                                ),
                                                            )
                                                        )(ut.xor_fn(out_neg, f2), B.fst(B.fst(hh)), B.snd(B.fst(hh)), B.app(B.const(pr.nat_le_trans_d), B.succ(cw), B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), B.snd(B.fst(hh)), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.add(n1, k1_1), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)))))),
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
        d_branch4_del1_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("k1_1", B.nat()), ("rw0", B.nat()), ("rn0", B.bool_t()), ("cw", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, k1_1, rw0, rn0, cw, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(s2))),
                    lambda C1: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(
                                    and_f(and_f(pr.nat_le(k1_1, s2), pr.nat_lt(cw, B.nat_lit(2))), and_f(pr.nat_lt(rw0, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), or_f(pr.nat_lt(rw0, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), rw0)))),
                                    and_f(
                                        and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))))),
                                        and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1))),
                                    ),
                                ),
                                B.arrow(
                                    and_f(
                                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), rw0, rn0))),
                                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), cw, F))),
                                    ),
                                    B.pi(
                                        "C2", cc.circuit_ty(n1, B.succ(s2)),
                                        lambda C2: B.arrow(
                                            fg.del_wire_spec(n1, B.fst(C1), B.zero(), rw0, rn0, B.fst(C2)),
                                            B.arrow(
                                                B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, B.fst(B.snd(C1))))),
                                                B.arrow(
                                                    cc.in_basis(n1, B.succ(s2), B.const(cc.basis_u2_d), C2),
                                                    B.arrow(
                                                        self.hev_all_ty(n1, B.succ(s2), B.zero(), rw0, rn0, C1, B.fst(C2)),
                                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))), D)),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("k1_1", B.nat()), ("rw0", B.nat()), ("rn0", B.bool_t()), ("cw", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, k1_1, rw0, rn0, cw, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(s2))),
                    lambda C1: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh",
                                and_f(and_f(and_f(pr.nat_le(k1_1, s2), pr.nat_lt(cw, B.nat_lit(2))), and_f(pr.nat_lt(rw0, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), or_f(pr.nat_lt(rw0, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), rw0)))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))))), and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1))))),
                                lambda hh: B.lam(
                                    "heqs",
                                    and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), rw0, rn0))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), cw, F)))),
                                    lambda heqs: B.lam(
                                        "C2", cc.circuit_ty(n1, B.succ(s2)),
                                        lambda C2: B.lam(
                                            "dws", fg.del_wire_spec(n1, B.fst(C1), B.zero(), rw0, rn0, B.fst(C2)),
                                            lambda dws: B.lam(
                                                "how2", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, B.fst(B.snd(C1))))),
                                                lambda how2: B.lam(
                                                    "hu2_2", cc.in_basis(n1, B.succ(s2), B.const(cc.basis_u2_d), C2),
                                                    lambda hu2_2: B.lam(
                                                        "hev_all", self.hev_all_ty(n1, B.succ(s2), B.zero(), rw0, rn0, C1, B.fst(C2)),
                                                        lambda hev_all: (
                                                            lambda tw0, out_neg1, f2, hk_s2, hcw_lt, hF2_le, hwcnt2_ge2, heq_k2: B.app(
                                                                B.const(pr.nat_le_trans_d),
                                                                pr.add(A, B.nat_lit(17)),
                                                                pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(s2), B.fst(C2))), D),
                                                                pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))), D),
                                                                B.app(
                                                                    B.const(ut.d_with_del_ckt), n1, s2, k1_1, cw, F, C2,
                                                                    pair_f(pr.nat_le(k1_1, s2), pr.nat_lt(cw, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), hk_s2, B.app(B.const(pr.nat_le_trans_d), B.succ(cw), B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), hcw_lt, B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.add(n1, k1_1), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)))))),
                                                                    hu2_2,
                                                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(s2), B.fst(C2))), D)),
                                                                    B.app(
                                                                        B.const(d_branch4_del2_body), d, n1, A, D, s2, k1_1, cw, B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), cw, F, B.fst(B.snd(C2)))), f2, C2, hdn, ihn,
                                                                        pair_f(
                                                                            and_f(pr.nat_le(k1_1, s2), pr.nat_lt(cw, B.nat_lit(2))),
                                                                            and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), pr.add(n1, k1_1)))), and_f(hm.is_h2mixed(d, n1, f2), and_f(cc.computes(n1, B.succ(s2), C2, f2), ut.all_live_from(B.zero(), n1, B.succ(s2), C2)))),
                                                                            B.fst(B.fst(hh)),
                                                                            pair_f(
                                                                                pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), pr.add(n1, k1_1)))),
                                                                                and_f(hm.is_h2mixed(d, n1, f2), and_f(cc.computes(n1, B.succ(s2), C2, f2), ut.all_live_from(B.zero(), n1, B.succ(s2), C2))),
                                                                                hwcnt2_ge2,
                                                                                pair_f(
                                                                                    hm.is_h2mixed(d, n1, f2),
                                                                                    and_f(cc.computes(n1, B.succ(s2), C2, f2), ut.all_live_from(B.zero(), n1, B.succ(s2), C2)),
                                                                                    B.app(B.const(ut.d_h2mixed_xor), d, n1, out_neg1, f1, B.fst(B.snd(B.snd(hh)))),
                                                                                    pair_f(
                                                                                        cc.computes(n1, B.succ(s2), C2, f2), ut.all_live_from(B.zero(), n1, B.succ(s2), C2),
                                                                                        B.app(B.const(self.d_comp_of_hev_all), n1, B.succ(s2), B.zero(), rw0, rn0, f1, C1, C2, how2, B.fst(B.snd(B.snd(B.snd(hh)))), B.fst(heqs), hev_all),
                                                                                        B.app(B.const(ut.d_all_live_from_del_go), B.zero(), B.zero(), n1, B.succ(s2), B.zero(), rw0, rn0, C1, C2, pair_f(pr.nat_le(B.zero(), B.succ(s2)), pr.nat_lt(rw0, tw0), B.pair(pr.nat_le(B.zero(), B.succ(s2)), B.succ(s2), B.refl_f(B.nat(), B.succ(s2))), B.fst(B.snd(B.fst(hh)))), pair_f(pr.nat_le(B.zero(), B.zero()), and_f(pr.nat_le(B.zero(), B.nat_lit(1)), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1)), pr.nat_le_const(0, 0), pair_f(pr.nat_le(B.zero(), B.nat_lit(1)), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1), pr.nat_le_const(0, 1), B.snd(B.snd(B.snd(B.snd(hh)))))), dws, how2),
                                                                                    ),
                                                                                ),
                                                                            ),
                                                                        ),
                                                                        heq_k2,
                                                                    ),
                                                                ),
                                                                B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(s2), B.fst(C2))), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))), D, D, B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(s2), B.fst(C2)), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1)), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), B.succ(B.succ(s2)))), hF2_le), B.app(B.const(pr.nat_le_refl_d), D)),
                                                            )
                                                        )(
                                                            pr.add(B.nat_lit(2), pr.add(n1, B.zero())),
                                                            B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, B.fst(B.snd(C1)))),
                                                            ut.xor_fn(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, B.fst(B.snd(C1)))), f1),
                                                            B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))),
                                                            # `F2 <= F1`: split `rw0 < 2` vs `reads_w(C1[0], rw0)` (using `wcnt(tw0) = 1 <= 1`)!
                                                            pr.or_elim(
                                                                pr.nat_lt(rw0, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), rw0),
                                                                pr.nat_le(fg.fge2(n1, B.succ(s2), B.fst(C2)), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))),
                                                                B.lam("hlt2", pr.nat_lt(rw0, B.nat_lit(2)), lambda hlt2: B.app(B.const(fg.d_fge2_del_const), n1, B.succ(s2), B.fst(C1), B.fst(C2), B.zero(), rw0, rn0, pair_f(pr.nat_le(B.zero(), B.succ(s2)), and_f(pr.nat_lt(rw0, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), rw0, rn0, B.fst(C2))), B.pair(pr.nat_le(B.zero(), B.succ(s2)), B.succ(s2), B.refl_f(B.nat(), B.succ(s2))), pair_f(pr.nat_lt(rw0, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), rw0, rn0, B.fst(C2)), hlt2, dws)))),
                                                                B.lam("hr0", fg.reads_w(B.app(B.fst(C1), B.zero()), rw0), lambda hr0: B.app(B.const(fg.d_fge2_del_fo1), n1, B.succ(s2), B.fst(C1), B.fst(C2), B.zero(), rw0, rn0, pair_f(and_f(pr.nat_le(B.zero(), B.succ(s2)), pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.nat_lit(1))), and_f(or_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.zero()), fg.reads_w(B.app(B.fst(C1), B.zero()), rw0)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), rw0, rn0, B.fst(C2))), pair_f(pr.nat_le(B.zero(), B.succ(s2)), pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.nat_lit(1)), B.pair(pr.nat_le(B.zero(), B.succ(s2)), B.succ(s2), B.refl_f(B.nat(), B.succ(s2))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.nat_lit(1))), B.nat_lit(1), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), pr.sym(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.nat_lit(1), B.fst(B.fst(B.snd(hh)))), pr.nat_le_const(1, 1))), pair_f(or_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.zero()), fg.reads_w(B.app(B.fst(C1), B.zero()), rw0)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), rw0, rn0, B.fst(C2)), inr_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.zero()), fg.reads_w(B.app(B.fst(C1), B.zero()), rw0), hr0), dws)))),
                                                                B.snd(B.snd(B.fst(hh))),
                                                            ),
                                                            # `2 <= wcnt(C2, succ s2, 2+n1+k1_1)` via `ut.d_wcnt_del_ge_eq`!
                                                            pr.transport(
                                                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)),
                                                                fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))),
                                                                fg.wcnt(B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), pr.add(n1, k1_1))),
                                                                pr.sym(B.nat(), fg.wcnt(B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), pr.trans(B.nat(), fg.wcnt(B.fst(C2), B.succ(s2), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1_1)))), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(ut.d_wcnt_del_ge_eq), n1, B.succ(s2), B.fst(C1), B.fst(C2), B.zero(), rw0, rn0, pr.add(B.nat_lit(2), pr.add(n1, k1_1)), pair_f(and_f(B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(s2)), B.fst(C1)), B.app(B.const(cc.acyclic_d), n1, B.succ(s2), B.fst(C2))), and_f(pr.nat_le(B.zero(), B.succ(s2)), and_f(pr.nat_le(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), and_f(pr.nat_lt(rw0, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), fg.del_wire_spec(n1, B.fst(C1), B.zero(), rw0, rn0, B.fst(C2))))), pair_f(B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(s2)), B.fst(C1)), B.app(B.const(cc.acyclic_d), n1, B.succ(s2), B.fst(C2)), B.fst(B.snd(B.snd(C1))), B.fst(B.snd(B.snd(C2)))), pair_f(pr.nat_le(B.zero(), B.succ(s2)), and_f(pr.nat_le(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), and_f(pr.nat_lt(rw0, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), fg.del_wire_spec(n1, B.fst(C1), B.zero(), rw0, rn0, B.fst(C2)))), B.pair(pr.nat_le(B.zero(), B.succ(s2)), B.succ(s2), B.refl_f(B.nat(), B.succ(s2))), pair_f(pr.nat_le(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), and_f(pr.nat_lt(rw0, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), fg.del_wire_spec(n1, B.fst(C1), B.zero(), rw0, rn0, B.fst(C2))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n1, B.zero()), pr.add(n1, k1_1), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n1, n1, B.zero(), k1_1, B.app(B.const(pr.nat_le_refl_d), n1), B.pair(pr.nat_le(B.zero(), k1_1), k1_1, B.refl_f(B.nat(), k1_1)))), pair_f(pr.nat_lt(rw0, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), fg.del_wire_spec(n1, B.fst(C1), B.zero(), rw0, rn0, B.fst(C2)), B.fst(B.snd(B.fst(hh))), dws))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), u)), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(ut.d_add_succ_r_2), n1, k1_1))))),
                                B.snd(B.fst(B.snd(hh))),
                            ),
                            # `heq_k2`: transfer `heq_k1` across `del g0` via `self.d_transfer_gate_eq`!
                            (
                                lambda hrm_cw, hrm_k1: B.lam(
                                    "x", cc.assign_ty,
                                    lambda x: pr.trans(
                                        B.bool_t(),
                                        B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))),
                                        B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, cw)), bool_xor(F, B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, cw)))),
                                        B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), cw, F),
                                        B.app(
                                            B.const(self.d_transfer_gate_eq), n1, B.succ(s2), B.zero(), rw0, rn0, B.succ(k1_1), k1_1, cw, F, C1, B.fst(C2),
                                            pair_f(
                                                and_f(pr.nat_lt(B.succ(k1_1), B.succ(B.succ(s2))), pr.nat_lt(k1_1, B.succ(s2))),
                                                and_f(pr.nat_lt(cw, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, cw)), pr.add(B.nat_lit(2), pr.add(n1, k1_1)))),
                                                pair_f(pr.nat_lt(B.succ(k1_1), B.succ(B.succ(s2))), pr.nat_lt(k1_1, B.succ(s2)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), k1_1, s2, pr.nat_le_const(2, 2), B.fst(B.fst(B.fst(hh)))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k1_1, s2, pr.nat_le_const(1, 1), B.fst(B.fst(B.fst(hh))))),
                                                pair_f(pr.nat_lt(cw, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, cw)), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(pr.nat_le_trans_d), B.succ(cw), B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), B.snd(B.fst(B.fst(hh))), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), pr.add(n1, B.succ(k1_1)), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, pr.add(B.nat_lit(2), pr.add(n1, k1_1)))), cw, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, cw)), pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, cw)), cw, pr.cong(B.prod(B.nat(), B.bool_t()), B.nat(), B.lam("p", B.prod(B.nat(), B.bool_t()), lambda p: B.fst(p)), B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, cw), pair_f(B.nat(), B.bool_t(), cw, F), hrm_cw)), B.app(B.const(pr.nat_le_trans_d), B.succ(cw), B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), B.snd(B.fst(B.fst(hh))), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.add(n1, k1_1), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, k1_1))))))),
                                            ),
                                            hrm_k1, hev_all, heqs, x,
                                        ),
                                        pr.cong(B.prod(B.nat(), B.bool_t()), B.bool_t(), B.lam("p", B.prod(B.nat(), B.bool_t()), lambda p: B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), B.fst(p), B.snd(p))), B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, cw), pair_f(B.nat(), B.bool_t(), cw, F), hrm_cw),
                                    ),
                                )
                            )(
                                B.app(B.const(self.d_remap_pair_lt), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, cw, B.app(B.const(pr.nat_le_trans_d), B.succ(cw), B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.snd(B.fst(B.fst(hh))), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), pr.add(n1, B.zero()), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))))),
                                pr.trans(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1_1)))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), F), pr.cong(B.nat(), B.prod(B.nat(), B.bool_t()), B.lam("u", B.nat(), lambda u: B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, u)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(ut.d_add_succ_r_2), n1, k1_1)), B.app(B.const(self.d_remap_pair_succ_ge), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), rw0, rn0, pr.add(B.nat_lit(2), pr.add(n1, k1_1)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n1, B.zero()), pr.add(n1, k1_1), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n1, n1, B.zero(), k1_1, B.app(B.const(pr.nat_le_refl_d), n1), B.pair(pr.nat_le(B.zero(), k1_1), k1_1, B.refl_f(B.nat(), k1_1)))))),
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
        d_b4_hh_ty = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("k1_1", B.nat()), ("bk", B.bool_t()), ("ck", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, p, k1_1, bk, ck, f: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))), B.sort_f(0)),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("k1_1", B.nat()), ("bk", B.bool_t()), ("ck", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, s2, p, k1_1, bk, ck, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: and_f(
                        and_f(
                            and_f(pr.nat_lt(p, B.succ(n1)), pr.nat_le(k1_1, s2)),
                            and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bk), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), ck)))),
                        ),
                        and_f(
                            and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))))),
                            and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(B.succ(s2)), C)))),
                        ),
                    ),
                ),
            ),
        )
        b4_hh_ty = lambda d, n1, s2, p, k1_1, bk, ck, f, C: B.app(B.const(d_b4_hh_ty), d, n1, s2, p, k1_1, bk, ck, f, C)
        # Tiny helper: `g` reads `2+p` -> `d_sub_gates g p bk 0` has `u < 2 \/ v < 2 \/ u == v`!
        self.d_sub_gate_deg_of_reads = sb.add_import_def(
            B.pis(
                [("g", cc.gate_ty), ("p", B.nat()), ("bk", B.bool_t())],
                lambda g, p, bk: B.arrow(
                    fg.reads_w(g, pr.add(B.nat_lit(2), p)),
                    (
                        lambda u1, v1: or_f(pr.nat_lt(u1, B.nat_lit(2)), or_f(pr.nat_lt(v1, B.nat_lit(2)), B.idf(B.nat(), u1, v1)))
                    )(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bk), F, B.fst(B.snd(g)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bk), F, B.snd(B.snd(g))))),
                ),
            ),
            B.lams(
                [("g", cc.gate_ty), ("p", B.nat()), ("bk", B.bool_t())],
                lambda g, p, bk: B.lam(
                    "hr", fg.reads_w(g, pr.add(B.nat_lit(2), p)),
                    lambda hr: (
                        lambda wp, cw, u1, v1, hcw_lt: pr.or_elim(
                            B.idf(B.nat(), B.fst(B.snd(g)), wp), B.idf(B.nat(), B.snd(B.snd(g)), wp),
                            or_f(pr.nat_lt(u1, B.nat_lit(2)), or_f(pr.nat_lt(v1, B.nat_lit(2)), B.idf(B.nat(), u1, v1))),
                            B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g)), wp), lambda hu: inl_f(pr.nat_lt(u1, B.nat_lit(2)), or_f(pr.nat_lt(v1, B.nat_lit(2)), B.idf(B.nat(), u1, v1)), pr.transport(B.nat(), B.lam("w", B.nat(), lambda w: pr.nat_lt(w, B.nat_lit(2))), cw, u1, pr.sym(B.nat(), u1, cw, pr.trans(B.nat(), u1, B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wp)), cw, pr.cong(B.nat(), B.nat(), B.lam("w", B.nat(), lambda w: B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, w))), B.fst(B.snd(g)), wp, hu), B.app(B.const(ut.d_remap_fst_eq), wp, cw, F))), hcw_lt))),
                            B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g)), wp), lambda hv: inr_f(pr.nat_lt(u1, B.nat_lit(2)), or_f(pr.nat_lt(v1, B.nat_lit(2)), B.idf(B.nat(), u1, v1)), inl_f(pr.nat_lt(v1, B.nat_lit(2)), B.idf(B.nat(), u1, v1), pr.transport(B.nat(), B.lam("w", B.nat(), lambda w: pr.nat_lt(w, B.nat_lit(2))), cw, v1, pr.sym(B.nat(), v1, cw, pr.trans(B.nat(), v1, B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, wp)), cw, pr.cong(B.nat(), B.nat(), B.lam("w", B.nat(), lambda w: B.fst(B.app(B.const(rw.d_remap_w), wp, cw, F, w))), B.snd(B.snd(g)), wp, hv), B.app(B.const(ut.d_remap_fst_eq), wp, cw, F))), hcw_lt)))),
                            hr,
                        )
                    )(pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bk), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bk), F, B.fst(B.snd(g)))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bk), F, B.snd(B.snd(g)))), B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(bool_if(B.nat(), B.zero(), B.nat_lit(1), bv), B.nat_lit(2))), pr.nat_le_const(1, 2), pr.nat_le_const(2, 2), bk)),
                ),
            ),
        )
        d_branch4_sub_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("k1_1", B.nat()), ("bk", B.bool_t()), ("ck", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, p, k1_1, bk, ck, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                b4_hh_ty(d, n1, s2, p, k1_1, bk, ck, f, C),
                                B.pi(
                                    "C1", cc.circuit_ty(n1, B.succ(B.succ(s2))),
                                    lambda C1: B.arrow(
                                        and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk)), and_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bk), F, B.fst(B.snd(C))))), cc.in_basis(n1, B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C1))),
                                        B.pis(
                                            [("rw0", B.nat()), ("rn0", B.bool_t())],
                                            lambda rw0, rn0: B.arrow(
                                                pr.nat_lt(rw0, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))),
                                                B.arrow(
                                                    or_f(pr.nat_lt(rw0, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), rw0)),
                                                    B.arrow(
                                                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), rw0, rn0))),
                                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), D)),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("k1_1", B.nat()), ("bk", B.bool_t()), ("ck", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, p, k1_1, bk, ck, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", b4_hh_ty(d, n1, s2, p, k1_1, bk, ck, f, C),
                                lambda hh: B.lam(
                                    "C1", cc.circuit_ty(n1, B.succ(B.succ(s2))),
                                    lambda C1: B.lam(
                                        "hc1", and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk)), and_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bk), F, B.fst(B.snd(C))))), cc.in_basis(n1, B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C1))),
                                        lambda hc1: B.lams(
                                            [("rw0", B.nat()), ("rn0", B.bool_t())],
                                            lambda rw0, rn0: B.lam(
                                                "hrw0_lt", pr.nat_lt(rw0, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))),
                                                lambda hrw0_lt: B.lam(
                                                    "hrw0_in", or_f(pr.nat_lt(rw0, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), rw0)),
                                                    lambda hrw0_in: B.lam(
                                                        "heq0", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), rw0, rn0))),
                                                        lambda heq0: (
                                                            lambda g10, tw0, cw, f1, hp, hk_s2, hc, hfst, how1, hu2_1, hF1_le: B.app(
                                                                B.const(pr.nat_le_trans_d),
                                                                pr.add(A, B.nat_lit(17)),
                                                                pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))), D),
                                                                pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), D),
                                                                B.app(
                                                                    B.const(self.d_with_del_ckt_full), n1, B.succ(s2), B.zero(), rw0, rn0, C1,
                                                                    pair_f(pr.nat_le(B.zero(), B.succ(s2)), pr.nat_lt(rw0, tw0), B.pair(pr.nat_le(B.zero(), B.succ(s2)), B.succ(s2), B.refl_f(B.nat(), B.succ(s2))), hrw0_lt),
                                                                    hu2_1,
                                                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))), D)),
                                                                    B.app(
                                                                        B.const(d_branch4_del1_body), d, n1, A, D, s2, k1_1, rw0, rn0, cw, f1, C1, hdn, ihn,
                                                                        pair_f(
                                                                            and_f(and_f(pr.nat_le(k1_1, s2), pr.nat_lt(cw, B.nat_lit(2))), and_f(pr.nat_lt(rw0, tw0), or_f(pr.nat_lt(rw0, B.nat_lit(2)), fg.reads_w(g10, rw0)))),
                                                                            and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))))), and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1)))),
                                                                            pair_f(and_f(pr.nat_le(k1_1, s2), pr.nat_lt(cw, B.nat_lit(2))), and_f(pr.nat_lt(rw0, tw0), or_f(pr.nat_lt(rw0, B.nat_lit(2)), fg.reads_w(g10, rw0))), pair_f(pr.nat_le(k1_1, s2), pr.nat_lt(cw, B.nat_lit(2)), hk_s2, B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(bool_if(B.nat(), B.zero(), B.nat_lit(1), bv), B.nat_lit(2))), pr.nat_le_const(1, 2), pr.nat_le_const(2, 2), ck)), pair_f(pr.nat_lt(rw0, tw0), or_f(pr.nat_lt(rw0, B.nat_lit(2)), fg.reads_w(g10, rw0)), hrw0_lt, hrw0_in)),
                                                                            pair_f(
                                                                                and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))))),
                                                                                and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1))),
                                                                                pair_f(
                                                                                    B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), B.nat_lit(1)),
                                                                                    pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))),
                                                                                    pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1), pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk), B.succ(B.succ(s2)), tw0), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: fg.wcnt(gs, B.succ(B.succ(s2)), tw0)), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk), hfst), B.app(B.const(fg.d_wcnt_sub_ge), B.fst(C), B.succ(B.succ(s2)), p, bk, pr.add(n1, B.zero()), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(p, u)), n1, pr.add(n1, B.zero()), pr.sym(B.nat(), pr.add(n1, B.zero()), n1, B.app(B.const(rw.d_add_zero_r), n1)), B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp)))), B.fst(B.fst(B.snd(hh)))),
                                                                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), pr.sym(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: fg.wcnt(gs, B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk), hfst), B.app(B.const(fg.d_wcnt_sub_ge), B.fst(C), B.succ(B.succ(s2)), p, bk, pr.add(n1, B.succ(k1_1)), B.app(B.const(pr.nat_le_trans_d), p, n1, pr.add(n1, B.succ(k1_1)), B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp), B.pair(pr.nat_le(n1, pr.add(n1, B.succ(k1_1))), B.succ(k1_1), B.refl_f(B.nat(), pr.add(n1, B.succ(k1_1)))))))), B.snd(B.fst(B.snd(hh)))),
                                                                                ),
                                                                                pair_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1)), B.app(B.snd(B.fst(hc)), p, hp, bk), pair_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1), B.app(B.const(self.d_sub_computes), n1, B.succ(B.succ(s2)), p, bk, f, C, C1, hp, hfst, how1, B.fst(B.snd(B.snd(hc)))), B.app(B.const(ut.d_all_live_from_sub_eq), n1, B.succ(B.succ(s2)), p, bk, C, C1, hp, hfst, how1, B.snd(B.snd(B.snd(hc)))))),
                                                                            ),
                                                                        ),
                                                                        pair_f(
                                                                            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), tw0), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), rw0, rn0))),
                                                                            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), cw, F))),
                                                                            heq0,
                                                                            B.app(B.const(self.d_sub_eval_gate_const), n1, B.succ(B.succ(s2)), B.succ(k1_1), p, bk, ck, C, B.fst(C1), pair_f(and_f(pr.nat_lt(p, B.succ(n1)), pr.nat_lt(B.succ(k1_1), B.succ(B.succ(s2)))), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk)), pair_f(pr.nat_lt(p, B.succ(n1)), pr.nat_lt(B.succ(k1_1), B.succ(B.succ(s2))), hp, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), k1_1, s2, pr.nat_le_const(2, 2), hk_s2)), hfst), B.lam("x", cc.assign_ty, lambda x: B.app(B.snd(B.snd(B.fst(hh))), B.app(B.const(rw.d_insert_bit), x, p, bk), B.app(B.const(self.d_insert_bit_eq), x, p, bk)))),
                                                                        ),
                                                                    ),
                                                                ),
                                                                B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), D, D, B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1)), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C)), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), B.succ(B.succ(s2)))), hF1_le), B.app(B.const(pr.nat_le_refl_d), D)),
                                                            )
                                                        )(
                                                            B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), bool_if(B.nat(), B.zero(), B.nat_lit(1), ck), hm.restrict_fn(f, p, bk), B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))), B.snd(B.snd(hh)), B.fst(hc1), B.fst(B.snd(hc1)), B.snd(B.snd(hc1)),
                                                            pr.transport(rw.gates_ty, B.lam("gs", rw.gates_ty, lambda gs: pr.nat_le(fg.fge2(n1, B.succ(B.succ(s2)), gs), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C)))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk), B.fst(C1), pr.sym(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk), B.fst(hc1)), B.pair(pr.nat_le(fg.fge2(n1, B.succ(B.succ(s2)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk)), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), p))), B.app(B.const(fg.d_fge2_sub_eq), n1, B.succ(B.succ(s2)), B.fst(C), p, bk, B.fst(B.fst(B.fst(hh)))))),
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
        d_branch4_sub_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("k1_1", B.nat()), ("bk", B.bool_t()), ("ck", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, p, k1_1, bk, ck, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                b4_hh_ty(d, n1, s2, p, k1_1, bk, ck, f, C),
                                B.pi(
                                    "C1", cc.circuit_ty(n1, B.succ(B.succ(s2))),
                                    lambda C1: B.arrow(
                                        B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk)),
                                        B.arrow(
                                            B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bk), F, B.fst(B.snd(C))))),
                                            B.arrow(
                                                cc.in_basis(n1, B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C1),
                                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), D)),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("k1_1", B.nat()), ("bk", B.bool_t()), ("ck", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, p, k1_1, bk, ck, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", b4_hh_ty(d, n1, s2, p, k1_1, bk, ck, f, C),
                                lambda hh: B.lam(
                                    "C1", cc.circuit_ty(n1, B.succ(B.succ(s2))),
                                    lambda C1: B.lam(
                                        "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk)),
                                        lambda hfst: B.lam(
                                            "how1", B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bk), F, B.fst(B.snd(C))))),
                                            lambda how1: B.lam(
                                                "hu2_1", cc.in_basis(n1, B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C1),
                                                lambda hu2_1: (
                                                    lambda g10, tw0: B.app(
                                                        B.const(d_branch4_sub_go), d, n1, A, D, s2, p, k1_1, bk, ck, f, C, hdn, ihn, hh, C1,
                                                        pair_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk)), and_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bk), F, B.fst(B.snd(C))))), cc.in_basis(n1, B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C1)), hfst, pair_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bk), F, B.fst(B.snd(C))))), cc.in_basis(n1, B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C1), how1, hu2_1)),
                                                        B.fst(B.app(B.const(gt.d_deg_pair), g10)),
                                                        B.snd(B.app(B.const(gt.d_deg_pair), g10)),
                                                        B.app(B.const(ut.d_deg_pair_lt_lim), g10, tw0, pair_f(pr.nat_le(B.nat_lit(2), tw0), and_f(pr.nat_lt(B.fst(B.snd(g10)), tw0), pr.nat_lt(B.snd(B.snd(g10)), tw0)), B.pair(pr.nat_le(B.nat_lit(2), tw0), pr.add(n1, B.zero()), B.refl_f(B.nat(), tw0)), B.app(B.fst(B.snd(B.snd(C1))), B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(B.succ(s2))), B.succ(s2), B.refl_f(B.nat(), B.succ(B.succ(s2))))))),
                                                        B.app(B.const(ut.d_deg_pair_in_01uv), g10),
                                                        B.app(B.const(ut.d_deg_eval_at_k), n1, B.succ(s2), B.zero(), C1, pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: or_f(pr.nat_lt(B.fst(B.snd(g)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g)), B.snd(B.snd(g)))))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk, B.zero()), g10, pr.sym(cc.gate_ty, g10, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk, B.zero()), pr.cong(rw.gates_ty, cc.gate_ty, B.lam("gs", rw.gates_ty, lambda gs: B.app(gs, B.zero())), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bk), hfst)), B.app(B.const(self.d_sub_gate_deg_of_reads), B.app(B.fst(C), B.zero()), p, bk, B.fst(B.snd(B.fst(hh)))))),
                                                    )
                                                )(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))),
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
        self.d_branch4_sym = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("k1_1", B.nat()), ("bk", B.bool_t()), ("ck", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, p, k1_1, bk, ck, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                b4_hh_ty(d, n1, s2, p, k1_1, bk, ck, f, C),
                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("p", B.nat()), ("k1_1", B.nat()), ("bk", B.bool_t()), ("ck", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, p, k1_1, bk, ck, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", b4_hh_ty(d, n1, s2, p, k1_1, bk, ck, f, C),
                                lambda hh: B.app(
                                    B.const(ut.d_with_sub_ckt), n1, B.succ(B.succ(s2)), p, bk, C, B.fst(B.fst(B.fst(hh))), B.fst(B.snd(B.snd(B.snd(hh)))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), D)),
                                    B.app(B.const(d_branch4_sub_body), d, n1, A, D, s2, p, k1_1, bk, ck, f, C, hdn, ihn, hh),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
