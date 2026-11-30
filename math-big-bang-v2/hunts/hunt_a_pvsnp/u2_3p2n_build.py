"""Live RX 7900 XTX Frontier Hunt A -- Stage 5, Stage 6, Anti-Vacuity, and Slab Builder
for the 100% CLOSED Zero-Axiom All-n U2 Gate-Elimination Lower Bound (`3.20n`):

    forall d n s f C, 2 <= d -> IsH2Mixed d n f -> InBasis U2 C -> Computes n s C f
        -> 16*n <= 5*s + 17*d    (slope 16/5 = 3.20 = 3276 q10 > Wave 1 3072 q10)

Pure integer Python (ZERO floats anywhere). Emits and opposite-CCX certifies:
  - `E:\\math-big-bang-v2\\hunts\\hunt_a\\hunt_a_u2_3p2n.slab`
  - `E:\\math-big-bang-v2\\hunts\\hunt_a\\hunt_a_u2_3p2n.json`
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Tuple

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from units import builder_v3 as B
from units.builder_v3 import Expr, ImportHandle
from units.complexity.circuit_mod_a import (
    BASIS_U2,
    CircuitCore,
    CompPrelude,
    and_f,
    bool_if,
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
from hunts.hunt_a_pvsnp.u2_3p2n import Fge2Core, H2MixedCore, TARGET_FN_H2MIXED_F4, U2ElimTools
from hunts.hunt_a_pvsnp.u2_3p2n_slab import U2Elim3p2n


HUNT_A_OUT_DIR = Path(r"E:\math-big-bang-v2\hunts\hunt_a")


class U2Elim3p2nFinal:
    """Stage 5 (`d_branch5aii`, `d_branch5_del3`) and Stage 6 (`d_active_dispatch`,
    `d_s_step_u2`, `d_u2_inv_17n`, `d_u2_3p2n_lb`) completing the closed all-`n` `U2 >= 3.20n` proof."""

    def __init__(self, e3: U2Elim3p2n) -> None:
        self.e3 = e3
        self.ut = e3.ut
        self.fg = e3.fg
        self.hm = e3.hm
        self.gt = e3.gt
        self.sb = e3.sb
        self.pr = e3.pr
        self.cc = e3.cc
        self.ge = e3.ge
        self.rw = e3.rw

        self._init_branch_5()
        self._init_main_theorem()

    def _init_branch_5(self) -> None:
        sb, pr, cc, ge, rw, hm, fg, ut, gt, e3 = (
            self.sb, self.pr, self.cc, self.ge, self.rw, self.hm, self.fg, self.ut, self.gt, self.e3
        )
        F, T = B.false_v(), B.true_v()

        # ------------------------------------------------------------------
        # Shared Stage-5 Micro-Helpers (flat, pure-BVAR, tiny arena budget!)
        # ------------------------------------------------------------------
        # (1) `d_remap_ne_ge`: `tw <= w /\ w != rw_w /\ out != succ w -> fst(remap(tw, rw_w, rn, out)) != w`
        self.d_remap_ne_ge = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("out", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, out, w: B.arrow(
                    and_f(pr.nat_le(tw, w), and_f(not_f(B.idf(B.nat(), w, rw_w)), not_f(B.idf(B.nat(), out, B.succ(w))))),
                    not_f(B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, out)), w)),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_w", B.nat()), ("rn", B.bool_t()), ("out", B.nat()), ("w", B.nat())],
                lambda tw, rw_w, rn, out, w: B.lam(
                    "hh", and_f(pr.nat_le(tw, w), and_f(not_f(B.idf(B.nat(), w, rw_w)), not_f(B.idf(B.nat(), out, B.succ(w))))),
                    lambda hh: B.lam(
                        "heq", B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, out)), w),
                        lambda heq: B.app(
                            B.snd(B.snd(hh)),
                            B.app(
                                B.const(fg.d_remap_eq_inv_ge), tw, rw_w, rn, out, w,
                                pair_f(
                                    pr.nat_le(tw, w),
                                    and_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, out)), w)),
                                    B.fst(hh),
                                    pair_f(not_f(B.idf(B.nat(), w, rw_w)), B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_w, rn, out)), w), B.fst(B.snd(hh)), heq),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # (1b) `d_lt2_remap_lt2`: `w < 2 /\ 2 <= tw -> fst(remap(tw, rw_k, rn_k, w)) < 2`
        d_lt2_remap_lt2 = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_k", B.nat()), ("rn_k", B.bool_t()), ("w", B.nat())],
                lambda tw, rw_k, rn_k, w: B.arrow(
                    and_f(pr.nat_lt(w, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tw)),
                    pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), B.nat_lit(2)),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_k", B.nat()), ("rn_k", B.bool_t()), ("w", B.nat())],
                lambda tw, rw_k, rn_k, w: B.lam(
                    "hh", and_f(pr.nat_lt(w, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tw)),
                    lambda hh: pr.transport(
                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))),
                        w, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)),
                        pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), w, B.app(B.const(ut.d_lt2_remap_pres), tw, rw_k, rn_k, w, pair_f(pr.nat_le(B.nat_lit(2), tw), pr.nat_lt(w, B.nat_lit(2)), B.snd(hh), B.fst(hh)))),
                        B.fst(hh),
                    ),
                ),
            ),
        )

        # (2) `d_wires_at_lt2_or_reads`: preserves `w < 2 \/ reads_w(g, w)` across `del_wires_at(tw, rw_k, rn_k, g1, g2)` when `2 <= tw`!
        self.d_wires_at_lt2_or_reads = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_k", B.nat()), ("rn_k", B.bool_t()), ("g1", cc.gate_ty), ("g2", cc.gate_ty), ("w", B.nat())],
                lambda tw, rw_k, rn_k, g1, g2, w: B.arrow(
                    and_f(pr.nat_le(B.nat_lit(2), tw), and_f(fg.del_wires_at(tw, rw_k, rn_k, g1, g2), or_f(pr.nat_lt(w, B.nat_lit(2)), fg.reads_w(g1, w)))),
                    or_f(pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), B.nat_lit(2)), fg.reads_w(g2, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)))),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_k", B.nat()), ("rn_k", B.bool_t()), ("g1", cc.gate_ty), ("g2", cc.gate_ty), ("w", B.nat())],
                lambda tw, rw_k, rn_k, g1, g2, w: B.lam(
                    "hh", and_f(pr.nat_le(B.nat_lit(2), tw), and_f(fg.del_wires_at(tw, rw_k, rn_k, g1, g2), or_f(pr.nat_lt(w, B.nat_lit(2)), fg.reads_w(g1, w)))),
                    lambda hh: (
                        lambda w2, res_ty: pr.or_elim(
                            pr.nat_lt(w, B.nat_lit(2)), fg.reads_w(g1, w), res_ty,
                            B.lam("hlt", pr.nat_lt(w, B.nat_lit(2)), lambda hlt: inl_f(pr.nat_lt(w2, B.nat_lit(2)), fg.reads_w(g2, w2), B.app(B.const(d_lt2_remap_lt2), tw, rw_k, rn_k, w, pair_f(pr.nat_lt(w, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tw), hlt, B.fst(hh))))),
                            B.lam(
                                "hr", fg.reads_w(g1, w),
                                lambda hr: inr_f(
                                    pr.nat_lt(w2, B.nat_lit(2)), fg.reads_w(g2, w2),
                                    pr.or_elim(
                                        B.idf(B.nat(), B.fst(B.snd(g1)), w), B.idf(B.nat(), B.snd(B.snd(g1)), w), fg.reads_w(g2, w2),
                                        B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g1)), w), lambda hu: inl_f(B.idf(B.nat(), B.fst(B.snd(g2)), w2), B.idf(B.nat(), B.snd(B.snd(g2)), w2), pr.trans(B.nat(), B.fst(B.snd(g2)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, B.fst(B.snd(g1)))), w2, B.fst(B.fst(B.snd(hh))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, u))), B.fst(B.snd(g1)), w, hu)))),
                                        B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g1)), w), lambda hv: inr_f(B.idf(B.nat(), B.fst(B.snd(g2)), w2), B.idf(B.nat(), B.snd(B.snd(g2)), w2), pr.trans(B.nat(), B.snd(B.snd(g2)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, B.snd(B.snd(g1)))), w2, B.snd(B.fst(B.snd(hh))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, u))), B.snd(B.snd(g1)), w, hv)))),
                                        hr,
                                    ),
                                ),
                            ),
                            B.snd(B.snd(hh)),
                        )
                    )(B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), or_f(pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), B.nat_lit(2)), fg.reads_w(g2, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w))))),
                ),
            ),
        )

        # (3) `d_remap_lt_succ`: `tw <= lim /\ rw_k < tw /\ w < succ lim -> fst(remap(tw, rw_k, rn_k, w)) < lim`!
        self.d_remap_lt_succ = sb.add_import_def(
            B.pis(
                [("tw", B.nat()), ("rw_k", B.nat()), ("rn_k", B.bool_t()), ("lim", B.nat()), ("w", B.nat())],
                lambda tw, rw_k, rn_k, lim, w: B.arrow(
                    and_f(pr.nat_le(tw, lim), and_f(pr.nat_lt(rw_k, tw), pr.nat_lt(w, B.succ(lim)))),
                    pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), lim),
                ),
            ),
            B.lams(
                [("tw", B.nat()), ("rw_k", B.nat()), ("rn_k", B.bool_t()), ("lim", B.nat()), ("w", B.nat())],
                lambda tw, rw_k, rn_k, lim, w: B.lam(
                    "hh", and_f(pr.nat_le(tw, lim), and_f(pr.nat_lt(rw_k, tw), pr.nat_lt(w, B.succ(lim)))),
                    lambda hh: pr.bool_cases_eq(
                        ge.lt_b(w, tw), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), lim),
                        lambda hlf: pr.bool_cases_eq(
                            pr.eq_b(w, tw), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), lim),
                            # `w > tw`: `w = succ (pred w)`, `tw <= pred w`, `fst = pred w < lim`!
                            lambda hef: (
                                lambda hgt, hw_eq: pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, lim)),
                                    pr.pred(w), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)),
                                    pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), pr.pred(w), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, B.succ(pr.pred(w)))), pr.pred(w), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, u))), w, B.succ(pr.pred(w)), pr.sym(B.nat(), B.succ(pr.pred(w)), w, hw_eq)), B.app(B.const(fg.d_remap_fst_succ_ge), tw, rw_k, rn_k, pr.pred(w), B.snd(hgt)))),
                                    B.app(B.const(pr.nat_le_pred_both_d), B.succ(pr.pred(w)), lim, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(lim))), w, B.succ(pr.pred(w)), pr.sym(B.nat(), B.succ(pr.pred(w)), w, hw_eq), B.snd(B.snd(hh)))),
                                )
                            )(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, w, B.app(B.const(ge.d_lt_b_false_le), w, tw, hlf), hef), B.app(B.const(rw.d_succ_pred_of_pos), w, B.fst(B.app(B.const(rw.d_gt_imp_pos_and_le_pred), tw, w, B.app(B.const(ge.d_lt_b_false_le), w, tw, hlf), hef)))),
                            # `w == tw`: `fst = rw_k < tw <= lim`!
                            lambda het: pr.transport(
                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, lim)),
                                rw_k, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)),
                                pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), rw_k, pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, tw)), rw_k, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, u))), w, tw, B.app(B.const(pr.nat_eq_b_sound_d), w, tw, het)), B.app(B.const(ut.d_remap_fst_eq), tw, rw_k, rn_k))),
                                B.app(B.const(pr.nat_le_trans_d), B.succ(rw_k), tw, lim, B.fst(B.snd(hh)), B.fst(hh)),
                            ),
                        ),
                        # `w < tw`: `fst = w < tw <= lim`!
                        lambda hlt: pr.transport(
                            B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, lim)),
                            w, B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)),
                            pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw, rw_k, rn_k, w)), w, B.app(B.const(fg.d_remap_fst_lt), tw, rw_k, rn_k, w, B.app(B.const(ge.d_lt_b_sound), w, tw, hlt))),
                            B.app(B.const(pr.nat_le_trans_d), B.succ(w), tw, lim, B.app(B.const(ge.d_lt_b_sound), w, tw, hlt), B.fst(hh)),
                        ),
                    ),
                ),
            ),
        )

        # ------------------------------------------------------------------
        # Branch 5a-ii (`self.d_branch5aii`):
        # `sub x_r = br` (`F1 <= F`) -> `del const c0` (`F2 <= F1`, `2 <= kpins(succ c0_1)`, `wcnt(2+n1+0) = 0`)
        # -> `del dead g0` (`F3 <= F2`, `2 <= kpins(c0_1)`) -> `d_drain_k_pins` (+8) -> `5+5+8 = 18 >= 17`!
        # ------------------------------------------------------------------
        d_b5aii_del2_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("c0_1", B.nat()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, c0_1, f2: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(s2)),
                    lambda C2: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(
                                    pr.nat_le(B.nat_lit(2), ut.kpins_from(B.succ(c0_1), B.succ(s2), B.fst(C2))),
                                    and_f(hm.is_h2mixed(d, n1, f2), and_f(cc.computes(n1, B.succ(s2), C2, f2), ut.all_live_from(B.succ(c0_1), n1, B.succ(s2), C2))),
                                ),
                                B.pi(
                                    "C3", cc.circuit_ty(n1, s2),
                                    lambda C3: B.arrow(
                                        fg.del_wire_spec(n1, B.fst(C2), B.zero(), B.zero(), F, B.fst(C3)),
                                        B.arrow(
                                            B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.zero(), F, B.fst(B.snd(C2))))),
                                            B.arrow(
                                                cc.in_basis(n1, s2, B.const(cc.basis_u2_d), C3),
                                                B.arrow(
                                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(n1, s2, C3, x), cc.eval_circuit(n1, B.succ(s2), C2, x))),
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
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("c0_1", B.nat()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, c0_1, f2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(s2)),
                    lambda C2: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", and_f(pr.nat_le(B.nat_lit(2), ut.kpins_from(B.succ(c0_1), B.succ(s2), B.fst(C2))), and_f(hm.is_h2mixed(d, n1, f2), and_f(cc.computes(n1, B.succ(s2), C2, f2), ut.all_live_from(B.succ(c0_1), n1, B.succ(s2), C2)))),
                                lambda hh: B.lam(
                                    "C3", cc.circuit_ty(n1, s2),
                                    lambda C3: B.lam(
                                        "dws", fg.del_wire_spec(n1, B.fst(C2), B.zero(), B.zero(), F, B.fst(C3)),
                                        lambda dws: B.lam(
                                            "how3", B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.zero(), F, B.fst(B.snd(C2))))),
                                            lambda how3: B.lam(
                                                "hu2_3", cc.in_basis(n1, s2, B.const(cc.basis_u2_d), C3),
                                                lambda hu2_3: B.lam(
                                                    "hev3", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), cc.eval_circuit(n1, s2, C3, x), cc.eval_circuit(n1, B.succ(s2), C2, x))),
                                                    lambda hev3: B.app(
                                                        B.const(e3.d_drain2_del2_arith), A, D, s2, ut.kpins_from(c0_1, s2, B.fst(C3)), fg.fge2(n1, B.succ(s2), B.fst(C2)), fg.fge2(n1, s2, B.fst(C3)),
                                                        pair_f(
                                                            pr.nat_le(pr.add(A, pr.mul(B.nat_lit(4), ut.kpins_from(c0_1, s2, B.fst(C3)))), pr.add(pr.add(pr.mul(B.nat_lit(5), s2), fg.fge2(n1, s2, B.fst(C3))), D)),
                                                            and_f(pr.nat_le(B.nat_lit(2), ut.kpins_from(c0_1, s2, B.fst(C3))), pr.nat_le(fg.fge2(n1, s2, B.fst(C3)), fg.fge2(n1, B.succ(s2), B.fst(C2)))),
                                                            B.app(
                                                                B.const(ut.d_drain_k_pins), d, n1, A, D, s2, hdn, ihn, c0_1, f2, C3,
                                                                pair_f(
                                                                    hm.is_h2mixed(d, n1, f2),
                                                                    and_f(cc.in_basis(n1, s2, B.const(cc.basis_u2_d), C3), and_f(cc.computes(n1, s2, C3, f2), ut.all_live_from(c0_1, n1, s2, C3))),
                                                                    B.fst(B.snd(hh)),
                                                                    pair_f(
                                                                        cc.in_basis(n1, s2, B.const(cc.basis_u2_d), C3),
                                                                        and_f(cc.computes(n1, s2, C3, f2), ut.all_live_from(c0_1, n1, s2, C3)),
                                                                        hu2_3,
                                                                        pair_f(
                                                                            cc.computes(n1, s2, C3, f2),
                                                                            ut.all_live_from(c0_1, n1, s2, C3),
                                                                            B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(n1, s2, C3, x), cc.eval_circuit(n1, B.succ(s2), C2, x), B.app(f2, x), B.app(hev3, x), B.app(B.fst(B.snd(B.snd(hh))), x))),
                                                                            B.app(B.const(ut.d_all_live_from_del_go), B.succ(c0_1), c0_1, n1, s2, B.zero(), B.zero(), F, C2, C3, pair_f(pr.nat_le(B.zero(), s2), pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.pair(pr.nat_le(B.zero(), s2), s2, B.refl_f(B.nat(), s2)), B.pair(pr.nat_lt(B.zero(), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.succ(pr.add(n1, B.zero())), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))))), pair_f(pr.nat_le(B.zero(), c0_1), and_f(pr.nat_le(B.succ(c0_1), B.succ(c0_1)), ut.all_live_from(B.succ(c0_1), n1, B.succ(s2), C2)), B.pair(pr.nat_le(B.zero(), c0_1), c0_1, B.refl_f(B.nat(), c0_1)), pair_f(pr.nat_le(B.succ(c0_1), B.succ(c0_1)), ut.all_live_from(B.succ(c0_1), n1, B.succ(s2), C2), B.app(B.const(pr.nat_le_refl_d), B.succ(c0_1)), B.snd(B.snd(B.snd(hh))))), dws, how3),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                            pair_f(
                                                                pr.nat_le(B.nat_lit(2), ut.kpins_from(c0_1, s2, B.fst(C3))),
                                                                pr.nat_le(fg.fge2(n1, s2, B.fst(C3)), fg.fge2(n1, B.succ(s2), B.fst(C2))),
                                                                B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), ut.kpins_from(B.succ(c0_1), B.succ(s2), B.fst(C2)), ut.kpins_from(c0_1, s2, B.fst(C3)), B.fst(hh), B.app(B.const(e3.d_kpins_del_shift_le), n1, c0_1, s2, B.fst(C2), B.fst(C3), B.zero(), B.zero(), F, pair_f(pr.nat_le(B.zero(), c0_1), fg.del_wire_spec(n1, B.fst(C2), B.zero(), B.zero(), F, B.fst(C3)), B.pair(pr.nat_le(B.zero(), c0_1), c0_1, B.refl_f(B.nat(), c0_1)), dws))),
                                                                B.app(B.const(fg.d_fge2_del_const), n1, s2, B.fst(C2), B.fst(C3), B.zero(), B.zero(), F, pair_f(pr.nat_le(B.zero(), s2), and_f(pr.nat_lt(B.zero(), B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C2), B.zero(), B.zero(), F, B.fst(C3))), B.pair(pr.nat_le(B.zero(), s2), s2, B.refl_f(B.nat(), s2)), pair_f(pr.nat_lt(B.zero(), B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C2), B.zero(), B.zero(), F, B.fst(C3)), pr.nat_le_const(1, 2), dws))),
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
        d_b5aii_del1_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("c0_1", B.nat()), ("cw", B.nat()), ("out_neg", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, c0_1, cw, out_neg, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(s2))),
                    lambda C1: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(
                                    and_f(pr.nat_le(c0_1, s2), pr.nat_lt(cw, B.nat_lit(2))),
                                    and_f(
                                        and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.nat_lit(1)), fg.reads_w(B.app(B.fst(C1), B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))),
                                        and_f(and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1))))), not_f(B.idf(B.nat(), B.fst(B.snd(C1)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))))), and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1)))),
                                    ),
                                ),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(c0_1)), cw, F))),
                                    B.pi(
                                        "C2", cc.circuit_ty(n1, B.succ(s2)),
                                        lambda C2: B.arrow(
                                            fg.del_wire_spec(n1, B.fst(C1), B.succ(c0_1), cw, F, B.fst(C2)),
                                            B.arrow(
                                                B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1))), cw, F, B.fst(B.snd(C1))))),
                                                B.arrow(
                                                    cc.in_basis(n1, B.succ(s2), B.const(cc.basis_u2_d), C2),
                                                    B.arrow(
                                                        B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(c0_1)), cw, F)), B.idf(B.bool_t(), cc.eval_circuit(n1, B.succ(s2), C2, x), bool_xor(out_neg, cc.eval_circuit(n1, B.succ(B.succ(s2)), C1, x))))),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("c0_1", B.nat()), ("cw", B.nat()), ("out_neg", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, c0_1, cw, out_neg, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(s2))),
                    lambda C1: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", and_f(and_f(pr.nat_le(c0_1, s2), pr.nat_lt(cw, B.nat_lit(2))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.nat_lit(1)), fg.reads_w(B.app(B.fst(C1), B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))), and_f(and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1))))), not_f(B.idf(B.nat(), B.fst(B.snd(C1)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))))), and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1)))))),
                                lambda hh: B.lam(
                                    "heq_c0", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(c0_1)), cw, F))),
                                    lambda heq_c0: B.lam(
                                        "C2", cc.circuit_ty(n1, B.succ(s2)),
                                        lambda C2: B.lam(
                                            "dws", fg.del_wire_spec(n1, B.fst(C1), B.succ(c0_1), cw, F, B.fst(C2)),
                                            lambda dws: B.lam(
                                                "how2", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1))), cw, F, B.fst(B.snd(C1))))),
                                                lambda how2: B.lam(
                                                    "hu2_2", cc.in_basis(n1, B.succ(s2), B.const(cc.basis_u2_d), C2),
                                                    lambda hu2_2: B.lam(
                                                        "hev2", B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(c0_1)), cw, F)), B.idf(B.bool_t(), cc.eval_circuit(n1, B.succ(s2), C2, x), bool_xor(out_neg, cc.eval_circuit(n1, B.succ(B.succ(s2)), C1, x))))),
                                                        lambda hev2: (
                                                            lambda tw0, twc, f2, hsc0_le, hcw_lt, htw0_lt_twc, htw0_ne_cw: (
                                                                lambda hwcnt2_zero, how2_ne_tw0, hF2_le: B.app(
                                                                    B.const(pr.nat_le_trans_d),
                                                                    pr.add(A, B.nat_lit(17)),
                                                                    pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(s2), B.fst(C2))), D),
                                                                    pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))), D),
                                                                    B.app(
                                                                        B.const(ut.d_with_del_dead_ckt), n1, s2, B.zero(), C2,
                                                                        B.pair(pr.nat_le(B.zero(), s2), s2, B.refl_f(B.nat(), s2)),
                                                                        pair_f(
                                                                            B.pi("j", B.nat(), lambda j: B.arrow(and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(s2))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C2), j))), tw0)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C2), j))), tw0))))),
                                                                            not_f(B.idf(B.nat(), B.fst(B.snd(C2)), tw0)),
                                                                            B.lam("j", B.nat(), lambda j: B.lam("hj", and_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(s2))), lambda hj: B.app(B.const(ut.d_wcnt_zero_no_reader), B.fst(C2), B.succ(s2), tw0, hwcnt2_zero, j, B.snd(hj)))),
                                                                            how2_ne_tw0,
                                                                        ),
                                                                        hu2_2,
                                                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(s2), B.fst(C2))), D)),
                                                                        B.app(
                                                                            B.const(d_b5aii_del2_body), d, n1, A, D, s2, c0_1, f2, C2, hdn, ihn,
                                                                            pair_f(
                                                                                pr.nat_le(B.nat_lit(2), ut.kpins_from(B.succ(c0_1), B.succ(s2), B.fst(C2))),
                                                                                and_f(hm.is_h2mixed(d, n1, f2), and_f(cc.computes(n1, B.succ(s2), C2, f2), ut.all_live_from(B.succ(c0_1), n1, B.succ(s2), C2))),
                                                                                B.app(
                                                                                    B.const(pr.nat_le_trans_d), B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), twc), ut.kpins_from(B.succ(c0_1), B.succ(s2), B.fst(C2)),
                                                                                    B.fst(B.fst(B.snd(B.snd(hh)))),
                                                                                    B.app(B.const(e3.d_kpins_del_const_self), n1, B.succ(s2), B.fst(C1), B.fst(C2), B.succ(c0_1), cw, F, pair_f(and_f(pr.nat_le(B.succ(c0_1), B.succ(s2)), pr.nat_lt(cw, B.nat_lit(2))), and_f(B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(s2)), B.fst(C1)), fg.del_wire_spec(n1, B.fst(C1), B.succ(c0_1), cw, F, B.fst(C2))), pair_f(pr.nat_le(B.succ(c0_1), B.succ(s2)), pr.nat_lt(cw, B.nat_lit(2)), hsc0_le, hcw_lt), pair_f(B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(s2)), B.fst(C1)), fg.del_wire_spec(n1, B.fst(C1), B.succ(c0_1), cw, F, B.fst(C2)), B.fst(B.snd(B.snd(C1))), dws))),
                                                                                ),
                                                                                pair_f(
                                                                                    hm.is_h2mixed(d, n1, f2),
                                                                                    and_f(cc.computes(n1, B.succ(s2), C2, f2), ut.all_live_from(B.succ(c0_1), n1, B.succ(s2), C2)),
                                                                                    B.app(B.const(ut.d_h2mixed_xor), d, n1, out_neg, f1, B.fst(B.snd(B.snd(B.snd(hh))))),
                                                                                    pair_f(
                                                                                        cc.computes(n1, B.succ(s2), C2, f2),
                                                                                        ut.all_live_from(B.succ(c0_1), n1, B.succ(s2), C2),
                                                                                        B.app(B.const(ut.d_comp_of_hev2), n1, B.succ(s2), B.succ(c0_1), cw, F, out_neg, f1, C1, C2, B.fst(B.snd(B.snd(B.snd(B.snd(hh))))), heq_c0, hev2),
                                                                                        B.app(B.const(ut.d_all_live_from_del_go), B.zero(), B.succ(c0_1), n1, B.succ(s2), B.succ(c0_1), cw, F, C1, C2, pair_f(pr.nat_le(B.succ(c0_1), B.succ(s2)), pr.nat_lt(cw, twc), hsc0_le, B.app(B.const(pr.nat_le_trans_d), B.succ(cw), B.nat_lit(2), twc, hcw_lt, B.pair(pr.nat_le(B.nat_lit(2), twc), pr.add(n1, B.succ(c0_1)), B.refl_f(B.nat(), twc)))), pair_f(pr.nat_le(B.succ(c0_1), B.succ(c0_1)), and_f(pr.nat_le(B.zero(), B.succ(B.succ(c0_1))), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1)), B.app(B.const(pr.nat_le_refl_d), B.succ(c0_1)), pair_f(pr.nat_le(B.zero(), B.succ(B.succ(c0_1))), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1), B.pair(pr.nat_le(B.zero(), B.succ(B.succ(c0_1))), B.succ(B.succ(c0_1)), B.refl_f(B.nat(), B.succ(B.succ(c0_1)))), B.snd(B.snd(B.snd(B.snd(B.snd(hh))))))), dws, how2),
                                                                                    ),
                                                                                ),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                    B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(s2), B.fst(C2))), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))), D, D, B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(s2), B.fst(C2)), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1)), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), B.succ(B.succ(s2)))), hF2_le), B.app(B.const(pr.nat_le_refl_d), D)),
                                                                )
                                                            )(
                                                                # `wcnt(C2, succ s2, tw0) = 0`: `wcnt2 + 1 = wcnt1 = 1` -> `succ wcnt2 = 1` -> `wcnt2 = 0`!
                                                                B.app(
                                                                    B.const(pr.nat_succ_inj), fg.wcnt(B.fst(C2), B.succ(s2), tw0), B.zero(),
                                                                    pr.trans(
                                                                        B.nat(), B.succ(fg.wcnt(B.fst(C2), B.succ(s2), tw0)), pr.add(fg.wcnt(B.fst(C2), B.succ(s2), tw0), B.nat_lit(1)), B.nat_lit(1),
                                                                        pr.sym(B.nat(), pr.add(fg.wcnt(B.fst(C2), B.succ(s2), tw0), B.nat_lit(1)), B.succ(fg.wcnt(B.fst(C2), B.succ(s2), tw0)), pr.trans(B.nat(), pr.add(fg.wcnt(B.fst(C2), B.succ(s2), tw0), B.nat_lit(1)), B.succ(pr.add(fg.wcnt(B.fst(C2), B.succ(s2), tw0), B.zero())), B.succ(fg.wcnt(B.fst(C2), B.succ(s2), tw0)), B.app(B.const(rw.d_add_succ_r), fg.wcnt(B.fst(C2), B.succ(s2), tw0), B.zero()), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.add(fg.wcnt(B.fst(C2), B.succ(s2), tw0), B.zero()), fg.wcnt(B.fst(C2), B.succ(s2), tw0), B.app(B.const(rw.d_add_zero_r), fg.wcnt(B.fst(C2), B.succ(s2), tw0))))),
                                                                        pr.trans(
                                                                            B.nat(), pr.add(fg.wcnt(B.fst(C2), B.succ(s2), tw0), B.nat_lit(1)), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), B.nat_lit(1),
                                                                            pr.trans(B.nat(), pr.add(fg.wcnt(B.fst(C2), B.succ(s2), tw0), B.nat_lit(1)), pr.add(fg.wcnt(B.fst(C2), B.succ(s2), tw0), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(B.fst(C1), B.succ(c0_1)), tw0))), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(fg.wcnt(B.fst(C2), B.succ(s2), tw0), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), T, fg.reads_b(B.app(B.fst(C1), B.succ(c0_1)), tw0), pr.sym(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.succ(c0_1)), tw0), T, B.app(B.const(fg.d_reads_b_true), B.app(B.fst(C1), B.succ(c0_1)), tw0, B.snd(B.fst(B.snd(hh)))))), B.app(B.const(fg.d_wcnt_del_ne_eq), n1, B.succ(s2), B.fst(C1), B.fst(C2), B.succ(c0_1), cw, F, tw0, pair_f(pr.nat_le(B.succ(c0_1), B.succ(s2)), and_f(pr.nat_lt(tw0, twc), and_f(not_f(B.idf(B.nat(), tw0, cw)), fg.del_wire_spec(n1, B.fst(C1), B.succ(c0_1), cw, F, B.fst(C2)))), hsc0_le, pair_f(pr.nat_lt(tw0, twc), and_f(not_f(B.idf(B.nat(), tw0, cw)), fg.del_wire_spec(n1, B.fst(C1), B.succ(c0_1), cw, F, B.fst(C2))), htw0_lt_twc, pair_f(not_f(B.idf(B.nat(), tw0, cw)), fg.del_wire_spec(n1, B.fst(C1), B.succ(c0_1), cw, F, B.fst(C2)), htw0_ne_cw, dws))))),
                                                                            B.fst(B.fst(B.snd(hh))),
                                                                        ),
                                                                    ),
                                                                ),
                                                                # `out_w(C2) != tw0` via `e3.d_remap_ne_lt`!
                                                                B.lam(
                                                                    "heq", B.idf(B.nat(), B.fst(B.snd(C2)), tw0),
                                                                    lambda heq: B.app(
                                                                        B.const(e3.d_remap_ne_lt), twc, cw, F, B.fst(B.snd(C1)), tw0,
                                                                        pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(C1)), tw0)), and_f(pr.nat_lt(tw0, twc), and_f(pr.nat_lt(cw, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tw0))), B.snd(B.fst(B.snd(B.snd(hh)))), pair_f(pr.nat_lt(tw0, twc), and_f(pr.nat_lt(cw, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tw0)), htw0_lt_twc, pair_f(pr.nat_lt(cw, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tw0), hcw_lt, B.pair(pr.nat_le(B.nat_lit(2), tw0), pr.add(n1, B.zero()), B.refl_f(B.nat(), tw0))))),
                                                                        pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), twc, cw, F, B.fst(B.snd(C1)))), B.fst(B.snd(C2)), tw0, pr.sym(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), twc, cw, F, B.fst(B.snd(C1)))), how2), heq),
                                                                    ),
                                                                ),
                                                                B.app(B.const(fg.d_fge2_del_const), n1, B.succ(s2), B.fst(C1), B.fst(C2), B.succ(c0_1), cw, F, pair_f(pr.nat_le(B.succ(c0_1), B.succ(s2)), and_f(pr.nat_lt(cw, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C1), B.succ(c0_1), cw, F, B.fst(C2))), hsc0_le, pair_f(pr.nat_lt(cw, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C1), B.succ(c0_1), cw, F, B.fst(C2)), hcw_lt, dws))),
                                                            )
                                                        )(
                                                            pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1))), ut.xor_fn(out_neg, f1),
                                                            B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), c0_1, s2, pr.nat_le_const(1, 1), B.fst(B.fst(hh))),
                                                            B.snd(B.fst(hh)),
                                                            B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(pr.add(n1, B.zero())), pr.add(n1, B.succ(c0_1)), pr.nat_le_const(2, 2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(pr.add(n1, B.zero())), u)), B.succ(pr.add(n1, c0_1)), pr.add(n1, B.succ(c0_1)), pr.sym(B.nat(), pr.add(n1, B.succ(c0_1)), B.succ(pr.add(n1, c0_1)), B.app(B.const(rw.d_add_succ_r), n1, c0_1)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), pr.add(n1, B.zero()), pr.add(n1, c0_1), pr.nat_le_const(1, 1), B.app(B.const(pr.nat_le_mono_add_d), n1, n1, B.zero(), c0_1, B.app(B.const(pr.nat_le_refl_d), n1), B.pair(pr.nat_le(B.zero(), c0_1), c0_1, B.refl_f(B.nat(), c0_1)))))),
                                                            B.lam("heq", B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw), lambda heq: B.app(B.const(ge.d_lt_ne), cw, cw, B.app(B.const(pr.nat_le_trans_d), B.succ(cw), B.nat_lit(2), cw, B.snd(B.fst(hh)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw, heq, B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), pr.add(n1, B.zero()), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))))), B.refl_f(B.nat(), cw))),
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
        b5aii_hh_ty = lambda d, n1, s2, c0_1, r, br, cr, f, C: and_f(
            and_f(
                and_f(pr.nat_lt(r, B.succ(n1)), pr.nat_le(c0_1, s2)),
                B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), br), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.succ(B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), cr))),
            ),
            and_f(
                and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1)), fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))),
                and_f(
                    and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))),
                    and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(B.succ(s2)), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(B.succ(s2)), C)))),
                ),
            ),
        )
        d_b5aii_sub_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("c0_1", B.nat()), ("r", B.nat()), ("br", B.bool_t()), ("cr", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, c0_1, r, br, cr, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                b5aii_hh_ty(d, n1, s2, c0_1, r, br, cr, f, C),
                                B.pi(
                                    "C1", cc.circuit_ty(n1, B.succ(B.succ(s2))),
                                    lambda C1: B.arrow(
                                        B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), r, br)),
                                        B.arrow(
                                            B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), r), bool_if(B.nat(), B.zero(), B.nat_lit(1), br), F, B.fst(B.snd(C))))),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("c0_1", B.nat()), ("r", B.nat()), ("br", B.bool_t()), ("cr", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, c0_1, r, br, cr, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", b5aii_hh_ty(d, n1, s2, c0_1, r, br, cr, f, C),
                                lambda hh: B.lam(
                                    "C1", cc.circuit_ty(n1, B.succ(B.succ(s2))),
                                    lambda C1: B.lam(
                                        "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), r, br)),
                                        lambda hfst: B.lam(
                                            "how1", B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), r), bool_if(B.nat(), B.zero(), B.nat_lit(1), br), F, B.fst(B.snd(C))))),
                                            lambda how1: B.lam(
                                                "hu2_1", cc.in_basis(n1, B.succ(B.succ(s2)), B.const(cc.basis_u2_d), C1),
                                                lambda hu2_1: (
                                                    lambda tw0, twc, cw, f1, hr_lt, hc0_s2, hc, hcw_lt, hsc0_le, hr_le_n0, hF1_le: B.app(
                                                        B.const(pr.nat_le_trans_d),
                                                        pr.add(A, B.nat_lit(17)),
                                                        pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))), D),
                                                        pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), D),
                                                        B.app(
                                                            B.const(ut.d_with_del_ckt), n1, B.succ(s2), B.succ(c0_1), cw, F, C1,
                                                            pair_f(pr.nat_le(B.succ(c0_1), B.succ(s2)), pr.nat_lt(cw, twc), hsc0_le, B.app(B.const(pr.nat_le_trans_d), B.succ(cw), B.nat_lit(2), twc, hcw_lt, B.pair(pr.nat_le(B.nat_lit(2), twc), pr.add(n1, B.succ(c0_1)), B.refl_f(B.nat(), twc)))),
                                                            hu2_1,
                                                            pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))), D)),
                                                            B.app(
                                                                B.const(d_b5aii_del1_body), d, n1, A, D, s2, c0_1, cw, B.snd(B.app(B.const(rw.d_remap_w), twc, cw, F, B.fst(B.snd(C1)))), f1, C1, hdn, ihn,
                                                                pair_f(
                                                                    and_f(pr.nat_le(c0_1, s2), pr.nat_lt(cw, B.nat_lit(2))),
                                                                    and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), B.nat_lit(1)), fg.reads_w(B.app(B.fst(C1), B.succ(c0_1)), tw0)), and_f(and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), twc)), not_f(B.idf(B.nat(), B.fst(B.snd(C1)), tw0))), and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1))))),
                                                                    pair_f(pr.nat_le(c0_1, s2), pr.nat_lt(cw, B.nat_lit(2)), hc0_s2, hcw_lt),
                                                                    pair_f(
                                                                        and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), B.nat_lit(1)), fg.reads_w(B.app(B.fst(C1), B.succ(c0_1)), tw0)),
                                                                        and_f(and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), twc)), not_f(B.idf(B.nat(), B.fst(B.snd(C1)), tw0))), and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1)))),
                                                                        pair_f(
                                                                            B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), B.nat_lit(1)),
                                                                            fg.reads_w(B.app(B.fst(C1), B.succ(c0_1)), tw0),
                                                                            pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1), pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), tw0), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), r, br), B.succ(B.succ(s2)), tw0), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: fg.wcnt(gs, B.succ(B.succ(s2)), tw0)), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), r, br), hfst), B.app(B.const(fg.d_wcnt_sub_ge), B.fst(C), B.succ(B.succ(s2)), r, br, pr.add(n1, B.zero()), hr_le_n0)), B.fst(B.fst(B.snd(hh)))),
                                                                            B.app(B.const(fg.d_reads_b_sound), B.app(B.fst(C1), B.succ(c0_1)), tw0, pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.succ(c0_1)), tw0), fg.reads_b(B.app(B.fst(C), B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), T, pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.succ(c0_1)), tw0), fg.reads_b(B.app(B.const(rw.d_sub_gates), B.fst(C), r, br, B.succ(c0_1)), tw0), fg.reads_b(B.app(B.fst(C), B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), pr.cong(rw.gates_ty, B.bool_t(), B.lam("gs", rw.gates_ty, lambda gs: fg.reads_b(B.app(gs, B.succ(c0_1)), tw0)), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), r, br), hfst), B.app(B.const(fg.d_sub_reads_ge), B.fst(C), r, br, pr.add(n1, B.zero()), B.succ(c0_1), hr_le_n0)), B.app(B.const(fg.d_reads_b_true), B.app(B.fst(C), B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.snd(B.fst(B.snd(hh)))))),
                                                                        ),
                                                                        pair_f(
                                                                            and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), twc)), not_f(B.idf(B.nat(), B.fst(B.snd(C1)), tw0))),
                                                                            and_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1))),
                                                                            pair_f(
                                                                                pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), twc)),
                                                                                not_f(B.idf(B.nat(), B.fst(B.snd(C1)), tw0)),
                                                                                pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), twc), pr.sym(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), twc), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(s2)), twc), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), r, br), B.succ(B.succ(s2)), twc), fg.wcnt(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: fg.wcnt(gs, B.succ(B.succ(s2)), twc)), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), r, br), hfst), B.app(B.const(fg.d_wcnt_sub_ge), B.fst(C), B.succ(B.succ(s2)), r, br, pr.add(n1, B.succ(c0_1)), B.app(B.const(pr.nat_le_trans_d), r, n1, pr.add(n1, B.succ(c0_1)), B.app(B.const(pr.nat_le_pred_both_d), r, n1, hr_lt), B.pair(pr.nat_le(n1, pr.add(n1, B.succ(c0_1))), B.succ(c0_1), B.refl_f(B.nat(), pr.add(n1, B.succ(c0_1)))))))), B.fst(B.fst(B.snd(B.snd(hh))))),
                                                                                B.lam("heq", B.idf(B.nat(), B.fst(B.snd(C1)), tw0), lambda heq: B.app(B.const(self.d_remap_ne_ge), pr.add(B.nat_lit(2), r), bool_if(B.nat(), B.zero(), B.nat_lit(1), br), F, B.fst(B.snd(C)), tw0, pair_f(pr.nat_le(pr.add(B.nat_lit(2), r), tw0), and_f(not_f(B.idf(B.nat(), tw0, bool_if(B.nat(), B.zero(), B.nat_lit(1), br))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), B.succ(tw0)))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), r, pr.add(n1, B.zero()), pr.nat_le_const(2, 2), hr_le_n0), pair_f(not_f(B.idf(B.nat(), tw0, bool_if(B.nat(), B.zero(), B.nat_lit(1), br))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), B.succ(tw0))), B.app(B.const(fg.d_add2_ne_cw), pr.add(n1, B.zero()), br), B.snd(B.fst(B.snd(B.snd(hh)))))), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), r), bool_if(B.nat(), B.zero(), B.nat_lit(1), br), F, B.fst(B.snd(C)))), B.fst(B.snd(C1)), tw0, pr.sym(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), r), bool_if(B.nat(), B.zero(), B.nat_lit(1), br), F, B.fst(B.snd(C)))), how1), heq))),
                                                                            ),
                                                                            pair_f(hm.is_h2mixed(d, n1, f1), and_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1)), B.app(B.snd(B.fst(hc)), r, hr_lt, br), pair_f(cc.computes(n1, B.succ(B.succ(s2)), C1, f1), ut.all_live_from(B.zero(), n1, B.succ(B.succ(s2)), C1), B.app(B.const(e3.d_sub_computes), n1, B.succ(B.succ(s2)), r, br, f, C, C1, hr_lt, hfst, how1, B.fst(B.snd(B.snd(hc)))), B.app(B.const(ut.d_all_live_from_sub_eq), n1, B.succ(B.succ(s2)), r, br, C, C1, hr_lt, hfst, how1, B.snd(B.snd(B.snd(hc)))))),
                                                                        ),
                                                                    ),
                                                                ),
                                                                B.app(B.const(e3.d_sub_eval_gate_const), n1, B.succ(B.succ(s2)), B.succ(c0_1), r, br, cr, C, B.fst(C1), pair_f(and_f(pr.nat_lt(r, B.succ(n1)), pr.nat_lt(B.succ(c0_1), B.succ(B.succ(s2)))), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), r, br)), pair_f(pr.nat_lt(r, B.succ(n1)), pr.nat_lt(B.succ(c0_1), B.succ(B.succ(s2))), hr_lt, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), c0_1, s2, pr.nat_le_const(2, 2), hc0_s2)), hfst), B.lam("x", cc.assign_ty, lambda x: B.app(B.snd(B.fst(hh)), B.app(B.const(rw.d_insert_bit), x, r, br), B.app(B.const(e3.d_insert_bit_eq), x, r, br)))),
                                                            ),
                                                        ),
                                                        B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1))), pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), D, D, B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(n1, B.succ(B.succ(s2)), B.fst(C1)), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C)), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), B.succ(B.succ(s2)))), hF1_le), B.app(B.const(pr.nat_le_refl_d), D)),
                                                    )
                                                )(
                                                    pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1))), bool_if(B.nat(), B.zero(), B.nat_lit(1), cr), hm.restrict_fn(f, r, br),
                                                    B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))), B.snd(B.snd(B.snd(hh))),
                                                    B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(bool_if(B.nat(), B.zero(), B.nat_lit(1), bv), B.nat_lit(2))), pr.nat_le_const(1, 2), pr.nat_le_const(2, 2), cr),
                                                    B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), c0_1, s2, pr.nat_le_const(1, 1), B.snd(B.fst(B.fst(hh)))),
                                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(r, u)), n1, pr.add(n1, B.zero()), pr.sym(B.nat(), pr.add(n1, B.zero()), n1, B.app(B.const(rw.d_add_zero_r), n1)), B.app(B.const(pr.nat_le_pred_both_d), r, n1, B.fst(B.fst(B.fst(hh))))),
                                                    pr.transport(rw.gates_ty, B.lam("gs", rw.gates_ty, lambda gs: pr.nat_le(fg.fge2(n1, B.succ(B.succ(s2)), gs), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C)))), B.app(B.const(rw.d_sub_gates), B.fst(C), r, br), B.fst(C1), pr.sym(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), r, br), hfst), B.pair(pr.nat_le(fg.fge2(n1, B.succ(B.succ(s2)), B.app(B.const(rw.d_sub_gates), B.fst(C), r, br)), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(B.fst(C), B.succ(B.succ(s2)), pr.add(B.nat_lit(2), r))), B.app(B.const(fg.d_fge2_sub_eq), n1, B.succ(B.succ(s2)), B.fst(C), r, br, B.fst(B.fst(B.fst(hh)))))),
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
        self.d_branch5aii = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("c0_1", B.nat()), ("r", B.nat()), ("br", B.bool_t()), ("cr", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, c0_1, r, br, cr, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                b5aii_hh_ty(d, n1, s2, c0_1, r, br, cr, f, C),
                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s2", B.nat()), ("c0_1", B.nat()), ("r", B.nat()), ("br", B.bool_t()), ("cr", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s2, c0_1, r, br, cr, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(s2))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", b5aii_hh_ty(d, n1, s2, c0_1, r, br, cr, f, C),
                                lambda hh: B.app(
                                    B.const(ut.d_with_sub_ckt), n1, B.succ(B.succ(s2)), r, br, C, B.fst(B.fst(B.fst(hh))), B.fst(B.snd(B.snd(B.snd(B.snd(hh))))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(s2))), fg.fge2(B.succ(n1), B.succ(B.succ(s2)), B.fst(C))), D)),
                                    B.app(B.const(d_b5aii_sub_body), d, n1, A, D, s2, c0_1, r, br, cr, f, C, hdn, ihn, hh),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # ------------------------------------------------------------------
        # Unified Branches 5a-i, 5b-i, 5b-ii (`self.d_branch5_del3`):
        # `sub x_p = bi0` (`F1 + 1 = F`) -> `del const g0` (`F2 + 1 <= F1`)
        # -> `del c0_1` (`F3 <= F2`) -> `del k1'` (`F4 <= F3`) -> `ihn` -> `5+5+5+2 = 17`!
        # ------------------------------------------------------------------
        d_b5d3_del3_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("k1p", B.nat()), ("rw_k3", B.nat()), ("rn_k3", B.bool_t()), ("out_neg3", B.bool_t()), ("f3", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, k1p, rw_k3, rn_k3, out_neg3, f3: B.pi(
                    "C3", cc.circuit_ty(n1, B.succ(s3)),
                    lambda C3: B.arrow(
                        ut.p_u2_gen(d, n1, A, D),
                        B.arrow(
                            and_f(
                                and_f(pr.nat_le(k1p, s3), or_f(pr.nat_lt(rw_k3, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C3), k1p), rw_k3))),
                                and_f(pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1)), and_f(hm.is_h2mixed(d, n1, f3), cc.computes(n1, B.succ(s3), C3, f3))),
                            ),
                            B.arrow(
                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C3), x, B.succ(k1p), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C3), x, k1p), rw_k3, rn_k3))),
                                B.pi(
                                    "C4", cc.circuit_ty(n1, s3),
                                    lambda C4: B.arrow(
                                        fg.del_wire_spec(n1, B.fst(C3), k1p, rw_k3, rn_k3, B.fst(C4)),
                                        B.arrow(
                                            B.idf(B.nat(), B.fst(B.snd(C4)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, k1p)), rw_k3, rn_k3, B.fst(B.snd(C3))))),
                                            B.arrow(
                                                cc.in_basis(n1, s3, B.const(cc.basis_u2_d), C4),
                                                B.arrow(
                                                    B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C3), x, B.succ(k1p), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C3), x, k1p), rw_k3, rn_k3)), B.idf(B.bool_t(), cc.eval_circuit(n1, s3, C4, x), bool_xor(out_neg3, cc.eval_circuit(n1, B.succ(s3), C3, x))))),
                                                    pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3))), D)),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("k1p", B.nat()), ("rw_k3", B.nat()), ("rn_k3", B.bool_t()), ("out_neg3", B.bool_t()), ("f3", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, k1p, rw_k3, rn_k3, out_neg3, f3: B.lam(
                    "C3", cc.circuit_ty(n1, B.succ(s3)),
                    lambda C3: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "hh", and_f(and_f(pr.nat_le(k1p, s3), or_f(pr.nat_lt(rw_k3, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C3), k1p), rw_k3))), and_f(pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1)), and_f(hm.is_h2mixed(d, n1, f3), cc.computes(n1, B.succ(s3), C3, f3)))),
                            lambda hh: B.lam(
                                "heq_k3", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C3), x, B.succ(k1p), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C3), x, k1p), rw_k3, rn_k3))),
                                lambda heq_k3: B.lam(
                                    "C4", cc.circuit_ty(n1, s3),
                                    lambda C4: B.lam(
                                        "dws", fg.del_wire_spec(n1, B.fst(C3), k1p, rw_k3, rn_k3, B.fst(C4)),
                                        lambda dws: B.lam(
                                            "how4", B.idf(B.nat(), B.fst(B.snd(C4)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, k1p)), rw_k3, rn_k3, B.fst(B.snd(C3))))),
                                            lambda how4: B.lam(
                                                "hu2_4", cc.in_basis(n1, s3, B.const(cc.basis_u2_d), C4),
                                                lambda hu2_4: B.lam(
                                                    "hev4", B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C3), x, B.succ(k1p), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C3), x, k1p), rw_k3, rn_k3)), B.idf(B.bool_t(), cc.eval_circuit(n1, s3, C4, x), bool_xor(out_neg3, cc.eval_circuit(n1, B.succ(s3), C3, x))))),
                                                    lambda hev4: (
                                                        lambda f4, hF4_le: B.app(
                                                            B.const(pr.nat_le_trans_d),
                                                            A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, s3, B.fst(C4))), D), pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3))), D),
                                                            B.app(ihn, s3, f4, C4, B.app(B.const(ut.d_h2mixed_xor), d, n1, out_neg3, f3, B.fst(B.snd(B.snd(hh)))), hu2_4, B.app(B.const(ut.d_comp_of_hev2), n1, s3, k1p, rw_k3, rn_k3, out_neg3, f3, C3, C4, B.snd(B.snd(B.snd(hh))), heq_k3, hev4)),
                                                            B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, s3, B.fst(C4))), pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3))), D, D, B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), s3), pr.mul(B.nat_lit(5), s3), fg.fge2(n1, s3, B.fst(C4)), fg.fge2(n1, B.succ(s3), B.fst(C3)), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), s3)), hF4_le), B.app(B.const(pr.nat_le_refl_d), D)),
                                                        )
                                                    )(
                                                        ut.xor_fn(out_neg3, f3),
                                                        pr.or_elim(
                                                            pr.nat_lt(rw_k3, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C3), k1p), rw_k3),
                                                            pr.nat_le(fg.fge2(n1, s3, B.fst(C4)), fg.fge2(n1, B.succ(s3), B.fst(C3))),
                                                            B.lam("hlt", pr.nat_lt(rw_k3, B.nat_lit(2)), lambda hlt: B.app(B.const(fg.d_fge2_del_const), n1, s3, B.fst(C3), B.fst(C4), k1p, rw_k3, rn_k3, pair_f(pr.nat_le(k1p, s3), and_f(pr.nat_lt(rw_k3, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C3), k1p, rw_k3, rn_k3, B.fst(C4))), B.fst(B.fst(hh)), pair_f(pr.nat_lt(rw_k3, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C3), k1p, rw_k3, rn_k3, B.fst(C4)), hlt, dws)))),
                                                            B.lam("hr", fg.reads_w(B.app(B.fst(C3), k1p), rw_k3), lambda hr: B.app(B.const(fg.d_fge2_del_fo1), n1, s3, B.fst(C3), B.fst(C4), k1p, rw_k3, rn_k3, pair_f(and_f(pr.nat_le(k1p, s3), pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1))), and_f(or_f(B.idf(B.nat(), fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.zero()), fg.reads_w(B.app(B.fst(C3), k1p), rw_k3)), fg.del_wire_spec(n1, B.fst(C3), k1p, rw_k3, rn_k3, B.fst(C4))), pair_f(pr.nat_le(k1p, s3), pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1)), B.fst(B.fst(hh)), B.fst(B.snd(hh))), pair_f(or_f(B.idf(B.nat(), fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.zero()), fg.reads_w(B.app(B.fst(C3), k1p), rw_k3)), fg.del_wire_spec(n1, B.fst(C3), k1p, rw_k3, rn_k3, B.fst(C4)), inr_f(B.idf(B.nat(), fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.zero()), fg.reads_w(B.app(B.fst(C3), k1p), rw_k3), hr), dws)))),
                                                            B.snd(B.fst(hh)),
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
        # Shared post-`del c0_1` worker taking `k1p`, `rw_k3`, `rn_k3` as pure BVARs!
        d_b5d3_del2_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k1p", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("out_neg2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, k1p, rw_c2, rn_c2, rw_k2, rn_k2, out_neg2, f2: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.pi(
                        "C3", cc.circuit_ty(n1, B.succ(s3)),
                        lambda C3: B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(
                                    and_f(and_f(pr.nat_le(k1p, s3), pr.nat_lt(k1_1, B.succ(B.succ(s3)))), and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, rw_k2)), pr.add(B.nat_lit(2), pr.add(n1, k1p))))),
                                    and_f(
                                        and_f(B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n1, k1p)), F)), fg.del_wires_at(pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.app(B.fst(C2), k1_1), B.app(B.fst(C3), k1p))),
                                        and_f(
                                            and_f(or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)), pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1))),
                                            and_f(and_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2)))))), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2))),
                                        ),
                                    ),
                                ),
                                B.arrow(
                                    B.idf(B.bool_t(), out_neg2, B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))),
                                    B.arrow(
                                        e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)),
                                        B.arrow(
                                            and_f(
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))),
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2))),
                                            ),
                                            pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3))), D)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k1p", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("out_neg2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, k1p, rw_c2, rn_c2, rw_k2, rn_k2, out_neg2, f2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "C3", cc.circuit_ty(n1, B.succ(s3)),
                        lambda C3: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", and_f(and_f(and_f(pr.nat_le(k1p, s3), pr.nat_lt(k1_1, B.succ(B.succ(s3)))), and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, rw_k2)), pr.add(B.nat_lit(2), pr.add(n1, k1p))))), and_f(and_f(B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n1, k1p)), F)), fg.del_wires_at(pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.app(B.fst(C2), k1_1), B.app(B.fst(C3), k1p))), and_f(and_f(or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)), pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1))), and_f(and_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2)))))), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2)))))),
                                lambda hh: B.lam(
                                    "honeg", B.idf(B.bool_t(), out_neg2, B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))),
                                    lambda honeg: B.lam(
                                        "hev_all", e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)),
                                        lambda hev_all: B.lam(
                                            "heqs", and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))),
                                            lambda heqs: (
                                                lambda twc, rw_k3, rn_k3, f3, hk1p_s3, hrw3_lt, hcomp3_raw: B.app(
                                                    B.const(ut.d_with_del_ckt), n1, s3, k1p, rw_k3, rn_k3, C3,
                                                    pair_f(pr.nat_le(k1p, s3), pr.nat_lt(rw_k3, pr.add(B.nat_lit(2), pr.add(n1, k1p))), hk1p_s3, hrw3_lt),
                                                    B.fst(B.fst(B.snd(B.snd(B.snd(hh))))),
                                                    pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3))), D)),
                                                    B.app(
                                                        B.const(d_b5d3_del3_body), d, n1, A, D, s3, k1p, rw_k3, rn_k3,
                                                        B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, k1p)), rw_k3, rn_k3, B.fst(B.snd(C3)))),
                                                        f3, C3, ihn,
                                                        pair_f(
                                                            and_f(pr.nat_le(k1p, s3), or_f(pr.nat_lt(rw_k3, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C3), k1p), rw_k3))),
                                                            and_f(pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1)), and_f(hm.is_h2mixed(d, n1, f3), cc.computes(n1, B.succ(s3), C3, f3))),
                                                            pair_f(
                                                                pr.nat_le(k1p, s3), or_f(pr.nat_lt(rw_k3, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C3), k1p), rw_k3)),
                                                                hk1p_s3,
                                                                B.app(B.const(self.d_wires_at_lt2_or_reads), twc, rw_c2, rn_c2, B.app(B.fst(C2), k1_1), B.app(B.fst(C3), k1p), rw_k2, pair_f(pr.nat_le(B.nat_lit(2), twc), and_f(fg.del_wires_at(twc, rw_c2, rn_c2, B.app(B.fst(C2), k1_1), B.app(B.fst(C3), k1p)), or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2))), B.pair(pr.nat_le(B.nat_lit(2), twc), pr.add(n1, c0_1), B.refl_f(B.nat(), twc)), pair_f(fg.del_wires_at(twc, rw_c2, rn_c2, B.app(B.fst(C2), k1_1), B.app(B.fst(C3), k1p)), or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)), B.snd(B.fst(B.snd(hh))), B.fst(B.fst(B.snd(B.snd(hh))))))),
                                                            ),
                                                            pair_f(
                                                                pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1)),
                                                                and_f(hm.is_h2mixed(d, n1, f3), cc.computes(n1, B.succ(s3), C3, f3)),
                                                                B.snd(B.fst(B.snd(B.snd(hh)))),
                                                                pair_f(
                                                                    hm.is_h2mixed(d, n1, f3), cc.computes(n1, B.succ(s3), C3, f3),
                                                                    B.app(B.const(ut.d_h2mixed_xor), d, n1, out_neg2, f2, B.fst(B.snd(B.snd(B.snd(B.snd(hh)))))),
                                                                    B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(n1, B.succ(s3), C3, x), bool_xor(B.snd(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))), B.app(f2, x)), bool_xor(out_neg2, B.app(f2, x)), B.app(hcomp3_raw, x), pr.cong(B.bool_t(), B.bool_t(), B.lam("b", B.bool_t(), lambda b: bool_xor(b, B.app(f2, x))), B.snd(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))), out_neg2, pr.sym(B.bool_t(), out_neg2, B.snd(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))), honeg)))),
                                                                ),
                                                            ),
                                                        ),
                                                        B.lam(
                                                            "x", cc.assign_ty,
                                                            lambda x: B.app(
                                                                B.const(e3.d_transfer_gate_eq), n1, B.succ(s3), c0_1, rw_c2, rn_c2, k1_1, k1p, rw_k2, rn_k2, C2, B.fst(C3),
                                                                pair_f(
                                                                    and_f(pr.nat_lt(k1_1, B.succ(B.succ(s3))), pr.nat_lt(k1p, B.succ(s3))),
                                                                    and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.nat_lt(rw_k3, pr.add(B.nat_lit(2), pr.add(n1, k1p)))),
                                                                    pair_f(pr.nat_lt(k1_1, B.succ(B.succ(s3))), pr.nat_lt(k1p, B.succ(s3)), B.snd(B.fst(B.fst(hh))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k1p, s3, pr.nat_le_const(1, 1), hk1p_s3)),
                                                                    B.snd(B.fst(hh)),
                                                                ),
                                                                B.fst(B.fst(B.snd(hh))), hev_all, heqs, x,
                                                            ),
                                                        ),
                                                    ),
                                                )
                                            )(
                                                pr.add(B.nat_lit(2), pr.add(n1, c0_1)),
                                                B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, rw_k2)),
                                                bool_xor(rn_k2, B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, rw_k2))),
                                                ut.xor_fn(out_neg2, f2),
                                                B.fst(B.fst(B.fst(hh))), B.snd(B.snd(B.fst(hh))),
                                                B.app(B.const(e3.d_comp_of_hev_all), n1, B.succ(s3), c0_1, rw_c2, rn_c2, f2, C2, C3, B.snd(B.fst(B.snd(B.snd(B.snd(hh))))), B.snd(B.snd(B.snd(B.snd(B.snd(hh))))), B.fst(heqs), hev_all),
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
        # Shared helper: `2 <= w -> w = 2 + pred(pred w)` (reused in Stage 5b and Stage 6)
        self.d_ge2_to_add2 = sb.add_import_def(
            B.pi("w", B.nat(), lambda w: B.arrow(pr.nat_le(B.nat_lit(2), w), B.idf(B.nat(), w, pr.add(B.nat_lit(2), pr.pred(pr.pred(w)))))),
            B.lam(
                "w", B.nat(),
                lambda w: B.lam(
                    "h", pr.nat_le(B.nat_lit(2), w),
                    lambda h: (
                        lambda h1, heq1: (
                            lambda h1p, heq2: pr.trans(B.nat(), w, B.succ(pr.pred(w)), pr.add(B.nat_lit(2), pr.pred(pr.pred(w))), pr.sym(B.nat(), B.succ(pr.pred(w)), w, heq1), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), pr.pred(w), B.succ(pr.pred(pr.pred(w))), pr.sym(B.nat(), B.succ(pr.pred(pr.pred(w))), pr.pred(w), heq2)))
                        )(
                            B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), pr.pred(w), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), w, B.succ(pr.pred(w)), pr.sym(B.nat(), B.succ(pr.pred(w)), w, heq1), h)),
                            B.app(B.const(rw.d_succ_pred_of_pos), pr.pred(w), B.app(B.const(pr.nat_le_pred_both_d), B.nat_lit(1), pr.pred(w), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), w, B.succ(pr.pred(w)), pr.sym(B.nat(), B.succ(pr.pred(w)), w, heq1), h))),
                        )
                    )(
                        B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.nat_lit(2), w, pr.nat_le_const(1, 2), h),
                        B.app(B.const(rw.d_succ_pred_of_pos), w, B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.nat_lit(2), w, pr.nat_le_const(1, 2), h)),
                    ),
                ),
            ),
        )
        d_c0_fge2_case_ty = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("rw_c2", B.nat())],
                lambda n1, s3, c0_1, rw_c2: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(s3))), B.sort_f(0)),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("rw_c2", B.nat())],
                lambda n1, s3, c0_1, rw_c2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: or_f(
                        pr.nat_lt(rw_c2, B.nat_lit(2)),
                        and_f(
                            fg.reads_w(B.app(B.fst(C2), c0_1), rw_c2),
                            or_f(
                                pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)),
                                or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        c0_fge2_case_ty = lambda n1, s3, c0_1, rw_c2, C2: B.app(B.const(d_c0_fge2_case_ty), n1, s3, c0_1, rw_c2, C2)
        d_b5d3_del2_hh = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("rw_c2", B.nat()), ("rw_k2", B.nat()), ("f2", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(s3))), B.sort_f(0)),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("rw_c2", B.nat()), ("rw_k2", B.nat()), ("f2", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: and_f(
                        and_f(
                            and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), pr.nat_lt(rw_c2, pr.add(B.nat_lit(2), pr.add(n1, c0_1))))),
                            and_f(and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2))), and_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.nat_lit(1)), not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), rw_c2)))),
                        ),
                        and_f(c0_fge2_case_ty(n1, s3, c0_1, rw_c2, C2), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2))),
                    ),
                ),
            ),
        )
        b5d3_del2_hh = lambda d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2: B.app(B.const(d_b5d3_del2_hh), d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2)
        d_b5d3_del2_fge2 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t())],
                lambda n1, s3, c0_1, rw_c2, rn_c2: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.pi(
                        "C3", cc.circuit_ty(n1, B.succ(s3)),
                        lambda C3: B.arrow(
                            and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), c0_fge2_case_ty(n1, s3, c0_1, rw_c2, C2))),
                            pr.nat_le(fg.fge2(n1, B.succ(s3), B.fst(C3)), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t())],
                lambda n1, s3, c0_1, rw_c2, rn_c2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "C3", cc.circuit_ty(n1, B.succ(s3)),
                        lambda C3: B.lam(
                            "hh", and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), c0_fge2_case_ty(n1, s3, c0_1, rw_c2, C2))),
                            lambda hh: (
                                lambda hc0_le, dws, hcase: pr.or_elim(
                                    pr.nat_lt(rw_c2, B.nat_lit(2)),
                                    and_f(fg.reads_w(B.app(B.fst(C2), c0_1), rw_c2), or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T)))),
                                    pr.nat_le(fg.fge2(n1, B.succ(s3), B.fst(C3)), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2))),
                                    B.lam("hlt", pr.nat_lt(rw_c2, B.nat_lit(2)), lambda hlt: B.app(B.const(fg.d_fge2_del_const), n1, B.succ(s3), B.fst(C2), B.fst(C3), c0_1, rw_c2, rn_c2, pair_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3))), hc0_le, pair_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), hlt, dws)))),
                                    B.lam(
                                        "hrc", and_f(fg.reads_w(B.app(B.fst(C2), c0_1), rw_c2), or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T)))),
                                        lambda hrc: pr.or_elim(
                                            pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)),
                                            or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T)),
                                            pr.nat_le(fg.fge2(n1, B.succ(s3), B.fst(C3)), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2))),
                                            B.lam("hfo1", pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)), lambda hfo1: B.app(B.const(fg.d_fge2_del_fo1), n1, B.succ(s3), B.fst(C2), B.fst(C3), c0_1, rw_c2, rn_c2, pair_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1))), and_f(or_f(B.idf(B.nat(), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.zero()), fg.reads_w(B.app(B.fst(C2), c0_1), rw_c2)), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3))), pair_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)), hc0_le, hfo1), pair_f(or_f(B.idf(B.nat(), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.zero()), fg.reads_w(B.app(B.fst(C2), c0_1), rw_c2)), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), inr_f(B.idf(B.nat(), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.zero()), fg.reads_w(B.app(B.fst(C2), c0_1), rw_c2), B.fst(hrc)), dws)))),
                                            B.lam(
                                                "hrest", or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T)),
                                                lambda hrest: pr.or_elim(
                                                    pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2),
                                                    B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T),
                                                    pr.nat_le(fg.fge2(n1, B.succ(s3), B.fst(C3)), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2))),
                                                    B.lam("hgate", pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), lambda hgate: B.app(B.const(ut.d_fge2_del_not_in), n1, B.succ(s3), B.fst(C2), B.fst(C3), c0_1, rw_c2, rn_c2, pair_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3))), hc0_le, pair_f(pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), hgate, dws)))),
                                                    B.lam("hfo2", B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T), lambda hfo2: B.app(B.const(ut.d_fge2_del_already_fo2), n1, B.succ(s3), B.fst(C2), B.fst(C3), c0_1, rw_c2, rn_c2, pair_f(pr.nat_le(c0_1, B.succ(s3)), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3))), hc0_le, pair_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), hfo2, dws)))),
                                                    hrest,
                                                ),
                                            ),
                                            B.snd(hrc),
                                        ),
                                    ),
                                    hcase,
                                )
                            )(B.fst(hh), B.fst(B.snd(hh)), B.snd(B.snd(hh))),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del2_gt = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k1p", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, k1p, rw_c2, rn_c2, rw_k2, rn_k2, f2: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.pi(
                        "C3", cc.circuit_ty(n1, B.succ(s3)),
                        lambda C3: B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2), and_f(B.idf(B.nat(), B.succ(k1p), k1_1), pr.nat_le(c0_1, k1p))),
                                B.arrow(
                                    and_f(
                                        and_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), and_f(B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))), cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3))),
                                        and_f(
                                            e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)),
                                            and_f(
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))),
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2))),
                                            ),
                                        ),
                                    ),
                                    pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k1p", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, k1p, rw_c2, rn_c2, rw_k2, rn_k2, f2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "C3", cc.circuit_ty(n1, B.succ(s3)),
                        lambda C3: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "h1", and_f(b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2), and_f(B.idf(B.nat(), B.succ(k1p), k1_1), pr.nat_le(c0_1, k1p))),
                                lambda h1: B.lam(
                                    "h2", and_f(and_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), and_f(B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))), cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3))), and_f(e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))))),
                                    lambda h2: (
                                        lambda twc, hh, hk1_eq, hc0_le_kp, dws, how3, hu2_3, hev_all, heqs: (
                                            lambda hc0_le, hk1_le, hrwc_lt, hrwk_lt, hkp_s3, htwc_le_twkp, htwk_eq: B.app(
                                                B.const(d_b5d3_del2_go), d, n1, A, D, s3, c0_1, k1_1, k1p, rw_c2, rn_c2, rw_k2, rn_k2,
                                                B.snd(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))), f2, C2, C3, ihn,
                                                pair_f(
                                                    and_f(and_f(pr.nat_le(k1p, s3), pr.nat_lt(k1_1, B.succ(B.succ(s3)))), and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, rw_k2)), pr.add(B.nat_lit(2), pr.add(n1, k1p))))),
                                                    and_f(and_f(B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n1, k1p)), F)), fg.del_wires_at(twc, rw_c2, rn_c2, B.app(B.fst(C2), k1_1), B.app(B.fst(C3), k1p))), and_f(and_f(or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)), pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1))), and_f(and_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))))), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2))))),
                                                    pair_f(
                                                        and_f(pr.nat_le(k1p, s3), pr.nat_lt(k1_1, B.succ(B.succ(s3)))),
                                                        and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, rw_k2)), pr.add(B.nat_lit(2), pr.add(n1, k1p)))),
                                                        pair_f(pr.nat_le(k1p, s3), pr.nat_lt(k1_1, B.succ(B.succ(s3))), hkp_s3, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k1_1, B.succ(s3), pr.nat_le_const(1, 1), hk1_le)),
                                                        pair_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, rw_k2)), pr.add(B.nat_lit(2), pr.add(n1, k1p))), hrwk_lt, B.app(B.const(self.d_remap_lt_succ), twc, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1p)), rw_k2, pair_f(pr.nat_le(twc, pr.add(B.nat_lit(2), pr.add(n1, k1p))), and_f(pr.nat_lt(rw_c2, twc), pr.nat_lt(rw_k2, B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1p))))), htwc_le_twkp, pair_f(pr.nat_lt(rw_c2, twc), pr.nat_lt(rw_k2, B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1p)))), hrwc_lt, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(rw_k2, u)), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1p))), htwk_eq, hrwk_lt))))),
                                                    ),
                                                    pair_f(
                                                        and_f(B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n1, k1p)), F)), fg.del_wires_at(twc, rw_c2, rn_c2, B.app(B.fst(C2), k1_1), B.app(B.fst(C3), k1p))),
                                                        and_f(and_f(or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)), pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1))), and_f(and_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))))), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2)))),
                                                        pair_f(
                                                            B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n1, k1p)), F)),
                                                            fg.del_wires_at(twc, rw_c2, rn_c2, B.app(B.fst(C2), k1_1), B.app(B.fst(C3), k1p)),
                                                            pr.trans(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1p)))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n1, k1p)), F), pr.cong(B.nat(), B.prod(B.nat(), B.bool_t()), B.lam("u", B.nat(), lambda u: B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, u)), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1p))), htwk_eq), B.app(B.const(e3.d_remap_pair_succ_ge), twc, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1p)), htwc_le_twkp)),
                                                            pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.del_wires_at(twc, rw_c2, rn_c2, B.app(B.fst(C2), u), B.app(B.fst(C3), k1p))), B.succ(k1p), k1_1, hk1_eq, B.app(B.snd(dws), k1p, hc0_le_kp)),
                                                        ),
                                                        pair_f(
                                                            and_f(or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)), pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1))),
                                                            and_f(and_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))))), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2))),
                                                            pair_f(
                                                                or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)),
                                                                pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), B.nat_lit(1)),
                                                                B.snd(B.fst(B.snd(B.fst(hh)))),
                                                                pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.nat_lit(1))), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), pr.sym(B.nat(), fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.trans(B.nat(), fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1p))), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1p)))), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(ut.d_wcnt_del_ge_eq), n1, B.succ(s3), B.fst(C2), B.fst(C3), c0_1, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1p)), pair_f(and_f(B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(s3)), B.fst(C2)), B.app(B.const(cc.acyclic_d), n1, B.succ(s3), B.fst(C3))), and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(twc, pr.add(B.nat_lit(2), pr.add(n1, k1p))), and_f(pr.nat_lt(rw_c2, twc), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3))))), pair_f(B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(s3)), B.fst(C2)), B.app(B.const(cc.acyclic_d), n1, B.succ(s3), B.fst(C3)), B.fst(B.snd(B.snd(C2))), B.fst(B.snd(B.snd(C3)))), pair_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(twc, pr.add(B.nat_lit(2), pr.add(n1, k1p))), and_f(pr.nat_lt(rw_c2, twc), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)))), hc0_le, pair_f(pr.nat_le(twc, pr.add(B.nat_lit(2), pr.add(n1, k1p))), and_f(pr.nat_lt(rw_c2, twc), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3))), htwc_le_twkp, pair_f(pr.nat_lt(rw_c2, twc), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), hrwc_lt, dws))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), u)), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1p))), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1p))), htwk_eq)))), B.fst(B.snd(B.snd(B.fst(hh))))),
                                                            ),
                                                            pair_f(and_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))))), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2)), pair_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2))))), hu2_3, how3), B.snd(B.snd(hh))),
                                                        ),
                                                    ),
                                                ),
                                                B.refl_f(B.bool_t(), B.snd(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2))))),
                                                hev_all, heqs,
                                            )
                                        )(
                                            B.fst(B.fst(B.fst(B.fst(hh)))), B.snd(B.fst(B.fst(B.fst(hh)))), B.snd(B.snd(B.fst(B.fst(hh)))), B.fst(B.fst(B.snd(B.fst(hh)))),
                                            B.app(B.const(pr.nat_le_pred_both_d), k1p, s3, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.succ(s3))), k1_1, B.succ(k1p), pr.sym(B.nat(), B.succ(k1p), k1_1, hk1_eq), B.snd(B.fst(B.fst(B.fst(hh)))))),
                                            B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n1, c0_1), pr.add(n1, k1p), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n1, n1, c0_1, k1p, B.app(B.const(pr.nat_le_refl_d), n1), hc0_le_kp)),
                                            pr.trans(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1p))), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1p))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), pr.add(n1, u))), k1_1, B.succ(k1p), pr.sym(B.nat(), B.succ(k1p), k1_1, hk1_eq)), B.app(B.const(ut.d_add_succ_r_2), n1, k1p)),
                                        )
                                    )(
                                        pr.add(B.nat_lit(2), pr.add(n1, c0_1)),
                                        B.fst(h1), B.fst(B.snd(h1)), B.snd(B.snd(h1)),
                                        B.fst(B.fst(h2)), B.fst(B.snd(B.fst(h2))), B.snd(B.snd(B.fst(h2))), B.fst(B.snd(h2)), B.snd(B.snd(h2)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del2_gt_wrap = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.pi(
                        "C3", cc.circuit_ty(n1, B.succ(s3)),
                        lambda C3: B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2), and_f(pr.nat_le(B.nat_lit(1), k1_1), pr.nat_le(c0_1, pr.pred(k1_1)))),
                                B.arrow(
                                    and_f(
                                        and_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), and_f(B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))), cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3))),
                                        and_f(
                                            e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)),
                                            and_f(
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))),
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2))),
                                            ),
                                        ),
                                    ),
                                    pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "C3", cc.circuit_ty(n1, B.succ(s3)),
                        lambda C3: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "h1", and_f(b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2), and_f(pr.nat_le(B.nat_lit(1), k1_1), pr.nat_le(c0_1, pr.pred(k1_1)))),
                                lambda h1: B.lam(
                                    "h2", and_f(and_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), and_f(B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))), cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3))), and_f(e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))))),
                                    lambda h2: B.app(
                                        B.const(d_b5d3_del2_gt), d, n1, A, D, s3, c0_1, k1_1, pr.pred(k1_1), rw_c2, rn_c2, rw_k2, rn_k2, f2, C2, C3, ihn,
                                        pair_f(b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2), and_f(B.idf(B.nat(), B.succ(pr.pred(k1_1)), k1_1), pr.nat_le(c0_1, pr.pred(k1_1))), B.fst(h1), pair_f(B.idf(B.nat(), B.succ(pr.pred(k1_1)), k1_1), pr.nat_le(c0_1, pr.pred(k1_1)), B.app(B.const(rw.d_succ_pred_of_pos), k1_1, B.fst(B.snd(h1))), B.snd(B.snd(h1)))),
                                        h2,
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del2_lt = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.pi(
                        "C3", cc.circuit_ty(n1, B.succ(s3)),
                        lambda C3: B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2), pr.nat_lt(k1_1, c0_1)),
                                B.arrow(
                                    and_f(
                                        and_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), and_f(B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))), cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3))),
                                        and_f(
                                            e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)),
                                            and_f(
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))),
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2))),
                                            ),
                                        ),
                                    ),
                                    pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "C3", cc.circuit_ty(n1, B.succ(s3)),
                        lambda C3: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "h1", and_f(b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2), pr.nat_lt(k1_1, c0_1)),
                                lambda h1: B.lam(
                                    "h2", and_f(and_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), and_f(B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))), cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3))), and_f(e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))))),
                                    lambda h2: (
                                        lambda twc, hh, hk_lt_c, dws, how3, hu2_3, hev_all, heqs: (
                                            lambda hc0_le, hk1_le, hrwk_lt, htwk_lt_twc: B.app(
                                                B.const(d_b5d3_del2_go), d, n1, A, D, s3, c0_1, k1_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2,
                                                B.snd(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))), f2, C2, C3, ihn,
                                                pair_f(
                                                    and_f(and_f(pr.nat_le(k1_1, s3), pr.nat_lt(k1_1, B.succ(B.succ(s3)))), and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, rw_k2)), pr.add(B.nat_lit(2), pr.add(n1, k1_1))))),
                                                    and_f(and_f(B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), F)), fg.del_wires_at(twc, rw_c2, rn_c2, B.app(B.fst(C2), k1_1), B.app(B.fst(C3), k1_1))), and_f(and_f(or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)), pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.nat_lit(1))), and_f(and_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))))), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2))))),
                                                    pair_f(
                                                        and_f(pr.nat_le(k1_1, s3), pr.nat_lt(k1_1, B.succ(B.succ(s3)))),
                                                        and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, rw_k2)), pr.add(B.nat_lit(2), pr.add(n1, k1_1)))),
                                                        pair_f(pr.nat_le(k1_1, s3), pr.nat_lt(k1_1, B.succ(B.succ(s3))), B.app(B.const(pr.nat_le_pred_both_d), k1_1, s3, B.app(B.const(pr.nat_le_trans_d), B.succ(k1_1), c0_1, B.succ(s3), hk_lt_c, hc0_le)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k1_1, B.succ(s3), pr.nat_le_const(1, 1), hk1_le)),
                                                        pair_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, rw_k2)), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), hrwk_lt, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, pr.add(B.nat_lit(2), pr.add(n1, k1_1)))), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, rw_k2)), pr.sym(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, rw_k2)), rw_k2, B.app(B.const(fg.d_remap_fst_lt), twc, rw_c2, rn_c2, rw_k2, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_k2), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), twc, hrwk_lt, B.app(B.const(pr.nat_le_trans_d), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), B.succ(pr.add(B.nat_lit(2), pr.add(n1, k1_1))), twc, B.app(B.const(rw.d_le_succ_self), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), htwk_lt_twc)))), hrwk_lt)),
                                                    ),
                                                    pair_f(
                                                        and_f(B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), F)), fg.del_wires_at(twc, rw_c2, rn_c2, B.app(B.fst(C2), k1_1), B.app(B.fst(C3), k1_1))),
                                                        and_f(and_f(or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)), pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.nat_lit(1))), and_f(and_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))))), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2)))),
                                                        pair_f(
                                                            B.idf(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), pair_f(B.nat(), B.bool_t(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), F)),
                                                            fg.del_wires_at(twc, rw_c2, rn_c2, B.app(B.fst(C2), k1_1), B.app(B.fst(C3), k1_1)),
                                                            B.app(B.const(e3.d_remap_pair_lt), twc, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1_1)), htwk_lt_twc),
                                                            B.app(B.fst(dws), k1_1, hk_lt_c),
                                                        ),
                                                        pair_f(
                                                            and_f(or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)), pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.nat_lit(1))),
                                                            and_f(and_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))))), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2))),
                                                            pair_f(
                                                                or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)),
                                                                pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.nat_lit(1)),
                                                                B.snd(B.fst(B.snd(B.fst(hh)))),
                                                                B.app(
                                                                    B.const(pr.nat_le_trans_d), fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.nat_lit(1),
                                                                    B.pair(pr.nat_le(fg.wcnt(B.fst(C3), B.succ(s3), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, k1_1)))), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(B.fst(C2), c0_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1)))), B.app(B.const(fg.d_wcnt_del_ne_eq), n1, B.succ(s3), B.fst(C2), B.fst(C3), c0_1, rw_c2, rn_c2, pr.add(B.nat_lit(2), pr.add(n1, k1_1)), pair_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_lt(pr.add(B.nat_lit(2), pr.add(n1, k1_1)), twc), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), rw_c2)), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)))), hc0_le, pair_f(pr.nat_lt(pr.add(B.nat_lit(2), pr.add(n1, k1_1)), twc), and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), rw_c2)), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3))), htwk_lt_twc, pair_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), rw_c2)), fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), B.snd(B.snd(B.snd(B.fst(hh)))), dws))))),
                                                                    B.fst(B.snd(B.snd(B.fst(hh)))),
                                                                ),
                                                            ),
                                                            pair_f(and_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2)))))), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2)), pair_f(cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2))))), hu2_3, how3), B.snd(B.snd(hh))),
                                                        ),
                                                    ),
                                                ),
                                                B.refl_f(B.bool_t(), B.snd(B.app(B.const(rw.d_remap_w), twc, rw_c2, rn_c2, B.fst(B.snd(C2))))),
                                                hev_all, heqs,
                                            )
                                        )(
                                            B.fst(B.fst(B.fst(B.fst(hh)))), B.snd(B.fst(B.fst(B.fst(hh)))), B.fst(B.fst(B.snd(B.fst(hh)))),
                                            B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(pr.add(n1, k1_1)), pr.add(n1, c0_1), pr.nat_le_const(2, 2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(n1, c0_1))), pr.add(n1, B.succ(k1_1)), B.succ(pr.add(n1, k1_1)), B.app(B.const(rw.d_add_succ_r), n1, k1_1), B.app(B.const(pr.nat_le_mono_add_d), n1, n1, B.succ(k1_1), c0_1, B.app(B.const(pr.nat_le_refl_d), n1), hk_lt_c))),
                                        )
                                    )(
                                        pr.add(B.nat_lit(2), pr.add(n1, c0_1)),
                                        B.fst(h1), B.snd(h1),
                                        B.fst(B.fst(h2)), B.fst(B.snd(B.fst(h2))), B.snd(B.snd(B.fst(h2))), B.fst(B.snd(h2)), B.snd(B.snd(h2)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del2_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.arrow(
                        ut.p_u2_gen(d, n1, A, D),
                        B.arrow(
                            b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2),
                            B.arrow(
                                and_f(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))),
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2))),
                                ),
                                B.pi(
                                    "C3", cc.circuit_ty(n1, B.succ(s3)),
                                    lambda C3: B.arrow(
                                        fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)),
                                        B.arrow(
                                            B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))),
                                            B.arrow(
                                                cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3),
                                                B.arrow(
                                                    e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)),
                                                    pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2))), D)),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "hh", b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2),
                            lambda hh: B.lam(
                                "heqs", and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))),
                                lambda heqs: B.lam(
                                    "C3", cc.circuit_ty(n1, B.succ(s3)),
                                    lambda C3: B.lam(
                                        "dws", fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)),
                                        lambda dws: B.lam(
                                            "how3", B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))),
                                            lambda how3: B.lam(
                                                "hu2_3", cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3),
                                                lambda hu2_3: B.lam(
                                                    "hev_all", e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)),
                                                    lambda hev_all: (
                                                        lambda h2_pkg, hF3_le, goal_c3: B.app(
                                                            B.const(pr.nat_le_trans_d),
                                                            A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3))), D), pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2))), D),
                                                            pr.bool_cases_eq(
                                                                ge.lt_b(k1_1, c0_1), goal_c3,
                                                                lambda hlf: B.app(
                                                                    B.const(d_b5d3_del2_gt_wrap), d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2, C2, C3, ihn,
                                                                    pair_f(b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2), and_f(pr.nat_le(B.nat_lit(1), k1_1), pr.nat_le(c0_1, pr.pred(k1_1))), hh, B.app(B.const(rw.d_gt_imp_pos_and_le_pred), c0_1, k1_1, B.app(B.const(ge.d_lt_b_false_le), k1_1, c0_1, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), k1_1, c0_1, B.lam("heq", B.idf(B.nat(), k1_1, c0_1), lambda heq: B.app(B.fst(B.snd(B.fst(B.fst(hh)))), pr.sym(B.nat(), k1_1, c0_1, heq)))))),
                                                                    h2_pkg,
                                                                ),
                                                                lambda hlt: B.app(
                                                                    B.const(d_b5d3_del2_lt), d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2, C2, C3, ihn,
                                                                    pair_f(b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2), pr.nat_lt(k1_1, c0_1), hh, B.app(B.const(ge.d_lt_b_sound), k1_1, c0_1, hlt)),
                                                                    h2_pkg,
                                                                ),
                                                            ),
                                                            B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3))), pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2))), D, D, B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), s3), pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3)), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), s3)), hF3_le), B.app(B.const(pr.nat_le_refl_d), D)),
                                                        )
                                                    )(
                                                        pair_f(and_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), and_f(B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))), cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3))), and_f(e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2))))), pair_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), and_f(B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))), cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3)), dws, pair_f(B.idf(B.nat(), B.fst(B.snd(C3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), rw_c2, rn_c2, B.fst(B.snd(C2))))), cc.in_basis(n1, B.succ(s3), B.const(cc.basis_u2_d), C3), how3, hu2_3)), pair_f(e3.hev_all_ty(n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2, B.fst(C3)), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))), hev_all, heqs)),
                                                        B.app(B.const(d_b5d3_del2_fge2), n1, s3, c0_1, rw_c2, rn_c2, C2, C3, pair_f(pr.nat_le(c0_1, B.succ(s3)), and_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), c0_fge2_case_ty(n1, s3, c0_1, rw_c2, C2)), B.fst(B.fst(B.fst(B.fst(hh)))), pair_f(fg.del_wire_spec(n1, B.fst(C2), c0_1, rw_c2, rn_c2, B.fst(C3)), c0_fge2_case_ty(n1, s3, c0_1, rw_c2, C2), dws, B.fst(B.snd(hh))))),
                                                        pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(s3), B.fst(C3))), D)),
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
        # Isolated helper: `C2[c0_1]` has wires `(cw_c0, y2)` or `(y2, cw_c0)` (`cw_c0 < 2`) and `rw_c2 < 2 \/ reads_w(C2[c0_1], rw_c2)` -> `rw_c2 < 2 \/ rw_c2 = y2`!
        d_c2_rw_lt2_or_y2 = sb.add_import_def(
            B.pis(
                [("g2", cc.gate_ty), ("cw", B.nat()), ("y2", B.nat()), ("rw_c2", B.nat())],
                lambda g2, cw, y2, rw_c2: B.arrow(
                    and_f(
                        and_f(pr.nat_lt(cw, B.nat_lit(2)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw), B.idf(B.nat(), B.snd(B.snd(g2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw)))),
                        or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(g2, rw_c2)),
                    ),
                    or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2)),
                ),
            ),
            B.lams(
                [("g2", cc.gate_ty), ("cw", B.nat()), ("y2", B.nat()), ("rw_c2", B.nat())],
                lambda g2, cw, y2, rw_c2: B.lam(
                    "hh", and_f(and_f(pr.nat_lt(cw, B.nat_lit(2)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw), B.idf(B.nat(), B.snd(B.snd(g2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw)))), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(g2, rw_c2))),
                    lambda hh: (
                        lambda res_ty: pr.or_elim(
                            pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(g2, rw_c2), res_ty,
                            B.lam("hlt", pr.nat_lt(rw_c2, B.nat_lit(2)), lambda hlt: inl_f(pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2), hlt)),
                            B.lam(
                                "hr", fg.reads_w(g2, rw_c2),
                                lambda hr: pr.or_elim(
                                    and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw), B.idf(B.nat(), B.snd(B.snd(g2)), y2)),
                                    and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw)),
                                    res_ty,
                                    B.lam("hl", and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw), B.idf(B.nat(), B.snd(B.snd(g2)), y2)), lambda hl: pr.or_elim(B.idf(B.nat(), B.fst(B.snd(g2)), rw_c2), B.idf(B.nat(), B.snd(B.snd(g2)), rw_c2), res_ty, B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g2)), rw_c2), lambda hu: inl_f(pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), cw, rw_c2, pr.trans(B.nat(), cw, B.fst(B.snd(g2)), rw_c2, pr.sym(B.nat(), B.fst(B.snd(g2)), cw, B.fst(hl)), hu), B.fst(B.fst(hh))))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g2)), rw_c2), lambda hv: inr_f(pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2), pr.trans(B.nat(), rw_c2, B.snd(B.snd(g2)), y2, pr.sym(B.nat(), B.snd(B.snd(g2)), rw_c2, hv), B.snd(hl)))), hr)),
                                    B.lam("hrr", and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw)), lambda hrr: pr.or_elim(B.idf(B.nat(), B.fst(B.snd(g2)), rw_c2), B.idf(B.nat(), B.snd(B.snd(g2)), rw_c2), res_ty, B.lam("hu", B.idf(B.nat(), B.fst(B.snd(g2)), rw_c2), lambda hu: inr_f(pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2), pr.trans(B.nat(), rw_c2, B.fst(B.snd(g2)), y2, pr.sym(B.nat(), B.fst(B.snd(g2)), rw_c2, hu), B.fst(hrr)))), B.lam("hv", B.idf(B.nat(), B.snd(B.snd(g2)), rw_c2), lambda hv: inl_f(pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), cw, rw_c2, pr.trans(B.nat(), cw, B.snd(B.snd(g2)), rw_c2, pr.sym(B.nat(), B.snd(B.snd(g2)), cw, B.snd(hrr)), hv), B.fst(B.fst(hh))))), hr)),
                                    B.snd(B.fst(hh)),
                                ),
                            ),
                            B.snd(hh),
                        )
                    )(or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2))),
                ),
            ),
        )
        # Isolated worker `d_b5d3_del1_go` taking pure BVARs `rw_c2, rn_c2` -> calls `e3.d_with_del_ckt_full` + `d_b5d3_del2_body`!
        d_b5d3_del1_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.arrow(
                        ut.p_u2_gen(d, n1, A, D),
                        B.arrow(
                            and_f(cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2), b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2)),
                            B.arrow(
                                and_f(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))),
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2))),
                                ),
                                pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f2", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "hh", and_f(cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2), b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2)),
                            lambda hh: B.lam(
                                "heqs", and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))),
                                lambda heqs: B.app(
                                    B.const(e3.d_with_del_ckt_full), n1, B.succ(s3), c0_1, rw_c2, rn_c2, C2,
                                    pair_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_lt(rw_c2, pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.fst(B.fst(B.fst(B.fst(B.snd(hh))))), B.snd(B.snd(B.fst(B.fst(B.snd(hh)))))),
                                    B.fst(hh),
                                    pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2))), D)),
                                    B.app(B.const(d_b5d3_del2_body), d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2, C2, ihn, B.snd(hh), heqs),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Condition on `y1` in `C1`: either `y1 < 2`, `y1 = 2+n1+0`, `wcnt(C1, 2+n1+succ c0_1) <= 1`, `2+n1+1 <= y1`, or (`y1 < 2+n1 /\ reads_b(C1[0], y1)=F /\ has_fo2(C1, y1)=T`)!
        d_c1_y1_case_ty = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, y1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.sort_f(0)),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, y1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: or_f(
                        pr.nat_lt(y1, B.nat_lit(2)),
                        or_f(
                            B.idf(B.nat(), y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))),
                            or_f(
                                pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)),
                                or_f(
                                    pr.nat_le(B.succ(pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), y1),
                                    and_f(pr.nat_lt(y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        c1_y1_case_ty = lambda n1, s3, c0_1, y1, C1: B.app(B.const(d_c1_y1_case_ty), n1, s3, c0_1, y1, C1)
        d_b5d3_del1_hh = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.sort_f(0)),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: and_f(
                        and_f(
                            and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(pr.nat_lt(q1, n1), pr.nat_lt(cw0, B.nat_lit(2))))),
                            and_f(
                                and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))),
                                and_f(
                                    or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))))),
                                    and_f(not_f(B.idf(B.nat(), y1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))), c1_y1_case_ty(n1, s3, c0_1, y1, C1)),
                                ),
                            ),
                        ),
                        and_f(
                            and_f(and_f(pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.succ(k1_1)), rw_k1))), pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.nat_lit(1))),
                            and_f(hm.is_h2mixed(d, n1, f1), cc.computes(n1, B.succ(B.succ(B.succ(s3))), C1, f1)),
                        ),
                    ),
                ),
            ),
        )
        b5d3_del1_hh = lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1: B.app(B.const(d_b5d3_del1_hh), d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1)
        # Isolated subcases of `d_b5d3_y1_to_c2` so each stays well under budget!
        d_b5d3_y1_to_c2_fo1 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("cw0", B.nat())],
                lambda n1, s3, c0_1, cw0: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            and_f(and_f(pr.nat_lt(cw0, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2))), pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1))),
                            pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("cw0", B.nat())],
                lambda n1, s3, c0_1, cw0: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "hh", and_f(and_f(pr.nat_lt(cw0, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2))), pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1))),
                            lambda hh: (
                                lambda tw0, hcw0, dws, hfo1: pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.nat_lit(1))),
                                    fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))),
                                    fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))),
                                    pr.sym(B.nat(), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), pr.trans(B.nat(), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), B.succ(pr.add(B.nat_lit(2), pr.add(n1, c0_1)))), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.app(B.const(ut.d_wcnt_del_ge_eq), n1, B.succ(B.succ(s3)), B.fst(C1), B.fst(C2), B.zero(), cw0, F, pr.add(B.nat_lit(2), pr.add(n1, c0_1)), pair_f(and_f(B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(s3)), B.fst(C2))), and_f(pr.nat_le(B.zero(), B.succ(B.succ(s3))), and_f(pr.nat_le(tw0, pr.add(B.nat_lit(2), pr.add(n1, c0_1))), and_f(pr.nat_lt(cw0, tw0), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2))))), pair_f(B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(s3)), B.fst(C2)), B.fst(B.snd(B.snd(C1))), B.fst(B.snd(B.snd(C2)))), pair_f(pr.nat_le(B.zero(), B.succ(B.succ(s3))), and_f(pr.nat_le(tw0, pr.add(B.nat_lit(2), pr.add(n1, c0_1))), and_f(pr.nat_lt(cw0, tw0), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)))), B.pair(pr.nat_le(B.zero(), B.succ(B.succ(s3))), B.succ(B.succ(s3)), B.refl_f(B.nat(), B.succ(B.succ(s3)))), pair_f(pr.nat_le(tw0, pr.add(B.nat_lit(2), pr.add(n1, c0_1))), and_f(pr.nat_lt(cw0, tw0), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n1, B.zero()), pr.add(n1, c0_1), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n1, n1, B.zero(), c0_1, B.app(B.const(pr.nat_le_refl_d), n1), B.pair(pr.nat_le(B.zero(), c0_1), c0_1, B.refl_f(B.nat(), c0_1)))), pair_f(pr.nat_lt(cw0, tw0), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), B.app(B.const(pr.nat_le_trans_d), B.succ(cw0), B.nat_lit(2), tw0, hcw0, B.pair(pr.nat_le(B.nat_lit(2), tw0), pr.add(n1, B.zero()), B.refl_f(B.nat(), tw0))), dws))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), u)), B.succ(pr.add(B.nat_lit(2), pr.add(n1, c0_1))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1))), B.succ(pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(ut.d_add_succ_r_2), n1, c0_1))))),
                                    hfo1,
                                )
                            )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.fst(B.fst(hh)), B.snd(B.fst(hh)), B.snd(hh)),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_y1_to_c2_ge = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("cw0", B.nat()), ("y1", B.nat())],
                lambda n1, cw0, y1: B.arrow(
                    pr.nat_le(B.succ(pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), y1),
                    pr.nat_le(pr.add(B.nat_lit(2), n1), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, y1))),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("cw0", B.nat()), ("y1", B.nat())],
                lambda n1, cw0, y1: B.lam(
                    "hge1", pr.nat_le(B.succ(pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), y1),
                    lambda hge1: (
                        lambda tw0, y2: (
                            lambda hy1_eq: (
                                lambda htw_le_py: pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(B.nat_lit(2), n1), u)),
                                    pr.pred(y1), y2,
                                    pr.sym(B.nat(), y2, pr.pred(y1), pr.trans(B.nat(), y2, B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, B.succ(pr.pred(y1)))), pr.pred(y1), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, u))), y1, B.succ(pr.pred(y1)), pr.sym(B.nat(), B.succ(pr.pred(y1)), y1, hy1_eq)), B.app(B.const(fg.d_remap_fst_succ_ge), tw0, cw0, F, pr.pred(y1), htw_le_py))),
                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(B.nat_lit(2), u), pr.pred(y1))), pr.add(n1, B.zero()), n1, B.app(B.const(rw.d_add_zero_r), n1), htw_le_py),
                                )
                            )(B.app(B.const(pr.nat_le_pred_both_d), tw0, pr.pred(y1), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(tw0), u)), y1, B.succ(pr.pred(y1)), pr.sym(B.nat(), B.succ(pr.pred(y1)), y1, hy1_eq), hge1)))
                        )(B.app(B.const(rw.d_succ_pred_of_pos), y1, B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), B.succ(tw0), y1, B.pair(pr.nat_le(B.nat_lit(1), B.succ(tw0)), tw0, B.refl_f(B.nat(), B.succ(tw0))), hge1)))
                    )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, y1))),
                ),
            ),
        )
        d_b5d3_y1_to_c2_fo2 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("cw0", B.nat()), ("y1", B.nat())],
                lambda n1, s3, cw0, y1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            and_f(
                                and_f(pr.nat_lt(cw0, B.nat_lit(2)), and_f(pr.nat_le(B.nat_lit(2), y1), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)))),
                                and_f(pr.nat_lt(y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))),
                            ),
                            B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, y1))), T),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("cw0", B.nat()), ("y1", B.nat())],
                lambda n1, s3, cw0, y1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "hh", and_f(and_f(pr.nat_lt(cw0, B.nat_lit(2)), and_f(pr.nat_le(B.nat_lit(2), y1), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)))), and_f(pr.nat_lt(y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T)))),
                            lambda hh: (
                                lambda tw0, y2, hcw0, hy_ge2, dws, hfo2_in: (
                                    lambda hy2_eq_y1, hnec: pr.trans(
                                        B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T,
                                        pr.trans(
                                            B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y1), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1),
                                            pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), u)), y2, y1, hy2_eq_y1),
                                            pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.nat_lit(1), u)), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), y1), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), pr.trans(B.nat(), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), y1), pr.add(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), y1), B.zero()), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), pr.sym(B.nat(), pr.add(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), y1), B.zero()), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), y1), B.app(B.const(rw.d_add_zero_r), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), y1))), pr.trans(B.nat(), pr.add(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), y1), B.zero()), pr.add(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), y1), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.reads_b(B.app(B.fst(C1), B.zero()), y1))), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), y1), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), F, fg.reads_b(B.app(B.fst(C1), B.zero()), y1), pr.sym(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F, B.fst(B.snd(hfo2_in)))), B.app(B.const(fg.d_wcnt_del_ne_eq), n1, B.succ(B.succ(s3)), B.fst(C1), B.fst(C2), B.zero(), cw0, F, y1, pair_f(pr.nat_le(B.zero(), B.succ(B.succ(s3))), and_f(pr.nat_lt(y1, tw0), and_f(not_f(B.idf(B.nat(), y1, cw0)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)))), B.pair(pr.nat_le(B.zero(), B.succ(B.succ(s3))), B.succ(B.succ(s3)), B.refl_f(B.nat(), B.succ(B.succ(s3)))), pair_f(pr.nat_lt(y1, tw0), and_f(not_f(B.idf(B.nat(), y1, cw0)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2))), B.fst(hfo2_in), pair_f(not_f(B.idf(B.nat(), y1, cw0)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), hnec, dws))))))),
                                        ),
                                        B.snd(B.snd(hfo2_in)),
                                    )
                                )(
                                    B.app(B.const(fg.d_remap_fst_lt), tw0, cw0, F, y1, B.fst(hfo2_in)),
                                    B.lam("heq", B.idf(B.nat(), y1, cw0), lambda heq: B.app(B.const(ge.d_lt_ne), cw0, cw0, B.app(B.const(pr.nat_le_trans_d), B.succ(cw0), B.nat_lit(2), cw0, hcw0, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), y1, cw0, heq, hy_ge2)), B.refl_f(B.nat(), cw0))),
                                )
                            )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, y1)), B.fst(B.fst(hh)), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.snd(hh)),
                        ),
                    ),
                ),
            ),
        )
        # Isolated transport of `c1_y1_case_ty` across `del g0` (`k=0`, `rw_w=cw0 < 2`, `rn=F`) to `c2_y2_case_ty`!
        d_c2_y2_tail_ty = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y2", B.nat())],
                lambda n1, s3, c0_1, y2: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(s3))), B.sort_f(0)),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y2", B.nat())],
                lambda n1, s3, c0_1, y2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: or_f(
                        pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)),
                        or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T)),
                    ),
                ),
            ),
        )
        c2_y2_tail_ty = lambda n1, s3, c0_1, y2, C2: B.app(B.const(d_c2_y2_tail_ty), n1, s3, c0_1, y2, C2)
        d_c2_y2_case_ty = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y2", B.nat())],
                lambda n1, s3, c0_1, y2: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(s3))), B.sort_f(0)),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y2", B.nat())],
                lambda n1, s3, c0_1, y2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: or_f(pr.nat_lt(y2, B.nat_lit(2)), c2_y2_tail_ty(n1, s3, c0_1, y2, C2)),
                ),
            ),
        )
        c2_y2_case_ty = lambda n1, s3, c0_1, y2, C2: B.app(B.const(d_c2_y2_case_ty), n1, s3, c0_1, y2, C2)
        d_b5d3_y1_to_c2_tail = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("cw0", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, cw0, y1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            and_f(
                                and_f(pr.nat_lt(cw0, B.nat_lit(2)), and_f(pr.nat_le(B.nat_lit(2), y1), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)))),
                                or_f(pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), or_f(pr.nat_le(B.succ(pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), y1), and_f(pr.nat_lt(y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))))),
                            ),
                            c2_y2_tail_ty(n1, s3, c0_1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, y1)), C2),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("cw0", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, cw0, y1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "hh", and_f(and_f(pr.nat_lt(cw0, B.nat_lit(2)), and_f(pr.nat_le(B.nat_lit(2), y1), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)))), or_f(pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), or_f(pr.nat_le(B.succ(pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), y1), and_f(pr.nat_lt(y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T)))))),
                            lambda hh: (
                                lambda tw0, y2, hcw0, dws: pr.or_elim(
                                    pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)),
                                    or_f(pr.nat_le(B.succ(tw0), y1), and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T)))),
                                    c2_y2_tail_ty(n1, s3, c0_1, y2, C2),
                                    B.lam("hfo1", pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), lambda hfo1: inl_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T)), B.app(B.const(d_b5d3_y1_to_c2_fo1), n1, s3, c0_1, cw0, C1, C2, pair_f(and_f(pr.nat_lt(cw0, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2))), pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), pair_f(pr.nat_lt(cw0, B.nat_lit(2)), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), hcw0, dws), hfo1)))),
                                    B.lam(
                                        "h3", or_f(pr.nat_le(B.succ(tw0), y1), and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T)))),
                                        lambda h3: inr_f(
                                            pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)),
                                            or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T)),
                                            pr.or_elim(
                                                pr.nat_le(B.succ(tw0), y1),
                                                and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))),
                                                or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T)),
                                                B.lam("hge1", pr.nat_le(B.succ(tw0), y1), lambda hge1: inl_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T), B.app(B.const(d_b5d3_y1_to_c2_ge), n1, cw0, y1, hge1))),
                                                B.lam("hfo2_in", and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))), lambda hfo2_in: inr_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T), B.app(B.const(d_b5d3_y1_to_c2_fo2), n1, s3, cw0, y1, C1, C2, pair_f(and_f(pr.nat_lt(cw0, B.nat_lit(2)), and_f(pr.nat_le(B.nat_lit(2), y1), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)))), and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))), B.fst(hh), hfo2_in)))),
                                                h3,
                                            ),
                                        ),
                                    ),
                                    B.snd(hh),
                                )
                            )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, y1)), B.fst(B.fst(hh)), B.snd(B.snd(B.fst(hh)))),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_y1_to_c2 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("cw0", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, cw0, y1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2))), and_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), c1_y1_case_ty(n1, s3, c0_1, y1, C1))),
                            c2_y2_case_ty(n1, s3, c0_1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, y1)), C2),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("cw0", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, cw0, y1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "hh", and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2))), and_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), c1_y1_case_ty(n1, s3, c0_1, y1, C1))),
                            lambda hh: (
                                lambda tw0, y2, hcw0, dws: (
                                    lambda r_ge, res_ty: pr.bool_cases_eq(
                                        ge.lt_b(y1, B.nat_lit(2)), res_ty,
                                        lambda hy_ge2: pr.or_elim(
                                            pr.nat_lt(y1, B.nat_lit(2)),
                                            or_f(B.idf(B.nat(), y1, tw0), or_f(pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), or_f(pr.nat_le(B.succ(tw0), y1), and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T)))))),
                                            res_ty,
                                            B.lam("hlt2", pr.nat_lt(y1, B.nat_lit(2)), lambda hlt2: inl_f(pr.nat_lt(y2, B.nat_lit(2)), r_ge, B.app(B.const(d_lt2_remap_lt2), tw0, cw0, F, y1, pair_f(pr.nat_lt(y1, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tw0), hlt2, B.pair(pr.nat_le(B.nat_lit(2), tw0), pr.add(n1, B.zero()), B.refl_f(B.nat(), tw0)))))),
                                            B.lam(
                                                "h1", or_f(B.idf(B.nat(), y1, tw0), or_f(pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), or_f(pr.nat_le(B.succ(tw0), y1), and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T)))))),
                                                lambda h1: pr.or_elim(
                                                    B.idf(B.nat(), y1, tw0),
                                                    or_f(pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), or_f(pr.nat_le(B.succ(tw0), y1), and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))))),
                                                    res_ty,
                                                    B.lam("heq0", B.idf(B.nat(), y1, tw0), lambda heq0: inl_f(pr.nat_lt(y2, B.nat_lit(2)), r_ge, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), cw0, y2, pr.sym(B.nat(), y2, cw0, pr.trans(B.nat(), y2, B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, tw0)), cw0, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, u))), y1, tw0, heq0), B.app(B.const(ut.d_remap_fst_eq), tw0, cw0, F))), hcw0))),
                                                    B.lam("h2", or_f(pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), or_f(pr.nat_le(B.succ(tw0), y1), and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))))), lambda h2: inr_f(pr.nat_lt(y2, B.nat_lit(2)), r_ge, B.app(B.const(d_b5d3_y1_to_c2_tail), n1, s3, c0_1, cw0, y1, C1, C2, pair_f(and_f(pr.nat_lt(cw0, B.nat_lit(2)), and_f(pr.nat_le(B.nat_lit(2), y1), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)))), or_f(pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), or_f(pr.nat_le(B.succ(tw0), y1), and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))))), pair_f(pr.nat_lt(cw0, B.nat_lit(2)), and_f(pr.nat_le(B.nat_lit(2), y1), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2))), hcw0, pair_f(pr.nat_le(B.nat_lit(2), y1), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), B.app(B.const(ge.d_lt_b_false_le), y1, B.nat_lit(2), hy_ge2), dws)), h2)))),
                                                    h1,
                                                ),
                                            ),
                                            B.snd(B.snd(hh)),
                                        ),
                                        lambda hy_lt2: inl_f(pr.nat_lt(y2, B.nat_lit(2)), r_ge, B.app(B.const(d_lt2_remap_lt2), tw0, cw0, F, y1, pair_f(pr.nat_lt(y1, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), tw0), B.app(B.const(ge.d_lt_b_sound), y1, B.nat_lit(2), hy_lt2), B.pair(pr.nat_le(B.nat_lit(2), tw0), pr.add(n1, B.zero()), B.refl_f(B.nat(), tw0))))),
                                    )
                                )(c2_y2_tail_ty(n1, s3, c0_1, y2, C2), c2_y2_case_ty(n1, s3, c0_1, y2, C2))
                            )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, y1)), B.snd(B.fst(hh)), B.fst(B.snd(hh))),
                        ),
                    ),
                ),
            ),
        )
        # Isolated helper: `del_wires_at(tw0, cw0, F, g1, g2)` + `g1` wires `(tw0, y1)` -> `g2` wires `(cw0, y2)`!
        d_b5d3_c2_wires = sb.add_import_def(
            B.pis(
                [("tw0", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("g1", cc.gate_ty), ("g2", cc.gate_ty)],
                lambda tw0, cw0, y1, g1, g2: B.arrow(
                    and_f(
                        fg.del_wires_at(tw0, cw0, F, g1, g2),
                        or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g1)), tw0), B.idf(B.nat(), B.snd(B.snd(g1)), y1)), and_f(B.idf(B.nat(), B.fst(B.snd(g1)), y1), B.idf(B.nat(), B.snd(B.snd(g1)), tw0))),
                    ),
                    (
                        lambda y2: or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw0), B.idf(B.nat(), B.snd(B.snd(g2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw0)))
                    )(B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, y1))),
                ),
            ),
            B.lams(
                [("tw0", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("g1", cc.gate_ty), ("g2", cc.gate_ty)],
                lambda tw0, cw0, y1, g1, g2: B.lam(
                    "hh", and_f(fg.del_wires_at(tw0, cw0, F, g1, g2), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g1)), tw0), B.idf(B.nat(), B.snd(B.snd(g1)), y1)), and_f(B.idf(B.nat(), B.fst(B.snd(g1)), y1), B.idf(B.nat(), B.snd(B.snd(g1)), tw0)))),
                    lambda hh: (
                        lambda y2, hat: pr.or_elim(
                            and_f(B.idf(B.nat(), B.fst(B.snd(g1)), tw0), B.idf(B.nat(), B.snd(B.snd(g1)), y1)),
                            and_f(B.idf(B.nat(), B.fst(B.snd(g1)), y1), B.idf(B.nat(), B.snd(B.snd(g1)), tw0)),
                            or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw0), B.idf(B.nat(), B.snd(B.snd(g2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw0))),
                            B.lam("hl", and_f(B.idf(B.nat(), B.fst(B.snd(g1)), tw0), B.idf(B.nat(), B.snd(B.snd(g1)), y1)), lambda hl: inl_f(and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw0), B.idf(B.nat(), B.snd(B.snd(g2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw0)), pair_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw0), B.idf(B.nat(), B.snd(B.snd(g2)), y2), pr.trans(B.nat(), B.fst(B.snd(g2)), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, B.fst(B.snd(g1)))), cw0, B.fst(hat), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, B.fst(B.snd(g1)))), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, tw0)), cw0, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, u))), B.fst(B.snd(g1)), tw0, B.fst(hl)), B.app(B.const(ut.d_remap_fst_eq), tw0, cw0, F))), pr.trans(B.nat(), B.snd(B.snd(g2)), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, B.snd(B.snd(g1)))), y2, B.snd(hat), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, u))), B.snd(B.snd(g1)), y1, B.snd(hl)))))),
                            B.lam("hr", and_f(B.idf(B.nat(), B.fst(B.snd(g1)), y1), B.idf(B.nat(), B.snd(B.snd(g1)), tw0)), lambda hr: inr_f(and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw0), B.idf(B.nat(), B.snd(B.snd(g2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw0)), pair_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw0), pr.trans(B.nat(), B.fst(B.snd(g2)), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, B.fst(B.snd(g1)))), y2, B.fst(hat), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, u))), B.fst(B.snd(g1)), y1, B.fst(hr))), pr.trans(B.nat(), B.snd(B.snd(g2)), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, B.snd(B.snd(g1)))), cw0, B.snd(hat), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, B.snd(B.snd(g1)))), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, tw0)), cw0, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, u))), B.snd(B.snd(g1)), tw0, B.snd(hr)), B.app(B.const(ut.d_remap_fst_eq), tw0, cw0, F)))))),
                            B.snd(hh),
                        )
                    )(B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, y1)), B.fst(hh)),
                ),
            ),
        )
        # Isolated helper: `cw0 < 2` + `g2` wires `(cw0, y2)` -> `g2` is wire-degenerate!
        d_b5d3_c2_deg = sb.add_import_def(
            B.pis(
                [("cw0", B.nat()), ("y2", B.nat()), ("g2", cc.gate_ty)],
                lambda cw0, y2, g2: B.arrow(
                    and_f(pr.nat_lt(cw0, B.nat_lit(2)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw0), B.idf(B.nat(), B.snd(B.snd(g2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw0)))),
                    or_f(pr.nat_lt(B.fst(B.snd(g2)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g2)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g2)), B.snd(B.snd(g2))))),
                ),
            ),
            B.lams(
                [("cw0", B.nat()), ("y2", B.nat()), ("g2", cc.gate_ty)],
                lambda cw0, y2, g2: B.lam(
                    "hh", and_f(pr.nat_lt(cw0, B.nat_lit(2)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw0), B.idf(B.nat(), B.snd(B.snd(g2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw0)))),
                    lambda hh: pr.or_elim(
                        and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw0), B.idf(B.nat(), B.snd(B.snd(g2)), y2)),
                        and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw0)),
                        or_f(pr.nat_lt(B.fst(B.snd(g2)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g2)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g2)), B.snd(B.snd(g2))))),
                        B.lam("hl", and_f(B.idf(B.nat(), B.fst(B.snd(g2)), cw0), B.idf(B.nat(), B.snd(B.snd(g2)), y2)), lambda hl: inl_f(pr.nat_lt(B.fst(B.snd(g2)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g2)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g2)), B.snd(B.snd(g2)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), cw0, B.fst(B.snd(g2)), pr.sym(B.nat(), B.fst(B.snd(g2)), cw0, B.fst(hl)), B.fst(hh)))),
                        B.lam("hr", and_f(B.idf(B.nat(), B.fst(B.snd(g2)), y2), B.idf(B.nat(), B.snd(B.snd(g2)), cw0)), lambda hr: inr_f(pr.nat_lt(B.fst(B.snd(g2)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g2)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g2)), B.snd(B.snd(g2)))), inl_f(pr.nat_lt(B.snd(B.snd(g2)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g2)), B.snd(B.snd(g2))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), cw0, B.snd(B.snd(g2)), pr.sym(B.nat(), B.snd(B.snd(g2)), cw0, B.snd(hr)), B.fst(hh))))),
                        B.snd(hh),
                    ),
                ),
            ),
        )
        # Isolated helper: derives `c0_fge2_case_ty(n1, s3, c0_1, rw_c2, C2)` from `hc2_wires`, `hrwc2_or_y2`, `hy2_cases`!
        d_b5d3_del1_c0_case = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("cw0", B.nat()), ("y2", B.nat()), ("rw_c2", B.nat())],
                lambda n1, s3, c0_1, cw0, y2, rw_c2: B.pi(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.arrow(
                        and_f(
                            or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C2), c0_1))), cw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C2), c0_1))), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C2), c0_1))), y2), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C2), c0_1))), cw0))),
                            and_f(
                                or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2)),
                                or_f(pr.nat_lt(y2, B.nat_lit(2)), or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T)))),
                            ),
                        ),
                        c0_fge2_case_ty(n1, s3, c0_1, rw_c2, C2),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("cw0", B.nat()), ("y2", B.nat()), ("rw_c2", B.nat())],
                lambda n1, s3, c0_1, cw0, y2, rw_c2: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.lam(
                        "hh", and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C2), c0_1))), cw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C2), c0_1))), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C2), c0_1))), y2), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C2), c0_1))), cw0))), and_f(or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2)), or_f(pr.nat_lt(y2, B.nat_lit(2)), or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T)))))),
                        lambda hh: (
                            lambda gc2, twc2, hc2_wires, hrwc2_or_y2, hy2_cases: pr.or_elim(
                                pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2), c0_fge2_case_ty(n1, s3, c0_1, rw_c2, C2),
                                B.lam("hlt", pr.nat_lt(rw_c2, B.nat_lit(2)), lambda hlt: inl_f(pr.nat_lt(rw_c2, B.nat_lit(2)), and_f(fg.reads_w(gc2, rw_c2), or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twc2), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T)))), hlt)),
                                B.lam(
                                    "heqy", B.idf(B.nat(), rw_c2, y2),
                                    lambda heqy: pr.or_elim(
                                        pr.nat_lt(y2, B.nat_lit(2)),
                                        or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twc2), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T))),
                                        c0_fge2_case_ty(n1, s3, c0_1, rw_c2, C2),
                                        B.lam("hy2lt", pr.nat_lt(y2, B.nat_lit(2)), lambda hy2lt: inl_f(pr.nat_lt(rw_c2, B.nat_lit(2)), and_f(fg.reads_w(gc2, rw_c2), or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twc2), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T)))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), y2, rw_c2, pr.sym(B.nat(), rw_c2, y2, heqy), hy2lt))),
                                        B.lam(
                                            "hcase", or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twc2), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T))),
                                            lambda hcase: inr_f(
                                                pr.nat_lt(rw_c2, B.nat_lit(2)),
                                                and_f(fg.reads_w(gc2, rw_c2), or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twc2), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T)))),
                                                pair_f(
                                                    fg.reads_w(gc2, rw_c2),
                                                    or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twc2), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), rw_c2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), rw_c2), T))),
                                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(gc2, u)), y2, rw_c2, pr.sym(B.nat(), rw_c2, y2, heqy), pr.or_elim(and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), cw0), B.idf(B.nat(), B.snd(B.snd(gc2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), y2), B.idf(B.nat(), B.snd(B.snd(gc2)), cw0)), fg.reads_w(gc2, y2), B.lam("hl", and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), cw0), B.idf(B.nat(), B.snd(B.snd(gc2)), y2)), lambda hl: inr_f(B.idf(B.nat(), B.fst(B.snd(gc2)), y2), B.idf(B.nat(), B.snd(B.snd(gc2)), y2), B.snd(hl))), B.lam("hr", and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), y2), B.idf(B.nat(), B.snd(B.snd(gc2)), cw0)), lambda hr: inl_f(B.idf(B.nat(), B.fst(B.snd(gc2)), y2), B.idf(B.nat(), B.snd(B.snd(gc2)), y2), B.fst(hr))), hc2_wires)),
                                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twc2), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), u), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), u), T)))), y2, rw_c2, pr.sym(B.nat(), rw_c2, y2, heqy), hcase),
                                                ),
                                            ),
                                        ),
                                        hy2_cases,
                                    ),
                                ),
                                hrwc2_or_y2,
                            )
                        )(B.app(B.fst(C2), c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), B.fst(hh), B.fst(B.snd(hh)), B.snd(B.snd(hh))),
                    ),
                ),
            ),
        )
        # Isolated worker taking `rw_c2, rn_c2, rw_k2, rn_k2, y2` as pure BVARs (ZERO `gt.d_deg_pair` inside `pair_f`!)
        d_b5d3_del1_step = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rw_c2, rn_c2, rw_k2, rn_k2, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(
                                    b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                                    and_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), and_f(B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, B.fst(B.snd(C1))))), cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2))),
                                ),
                                B.arrow(
                                    and_f(
                                        and_f(
                                            and_f(pr.nat_lt(rw_c2, pr.add(B.nat_lit(2), pr.add(n1, c0_1))), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), c0_1), rw_c2))),
                                            and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, rw_k1)))),
                                        ),
                                        and_f(
                                            and_f(
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))),
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2))),
                                            ),
                                            and_f(
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))),
                                                and_f(
                                                    e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)),
                                                    pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1))),
                                                ),
                                            ),
                                        ),
                                    ),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rw_c2, rn_c2, rw_k2, rn_k2, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "h1", and_f(b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1), and_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), and_f(B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, B.fst(B.snd(C1))))), cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2)))),
                                lambda h1: B.lam(
                                    "h2", and_f(and_f(and_f(pr.nat_lt(rw_c2, pr.add(B.nat_lit(2), pr.add(n1, c0_1))), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), c0_1), rw_c2))), and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, rw_k1))))), and_f(and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1))))))),
                                    lambda h2: (
                                        lambda tw0, twc2, twk2, gc2, y2, out_neg1, f2, hh, dws, how2, hu2_2, hrwc2_lt, hrwc2_in, hrwk2_lt, hrwk2_eq, heqs2, heq_g0, hev_all, hF2_drop1: (
                                            lambda hc0_le, hk1_le, hne_ck, hcw0_lt, hc2_wires, hy2_cases, hy2_ne_twk2: (
                                                lambda hrwc2_or_y2: B.app(
                                                    B.const(e3.d_del3_drop2_arith),
                                                    A, D, s3, pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)),
                                                    pair_f(
                                                        pr.nat_le(A, pr.add(pr.add(pr.mul(B.nat_lit(5), s3), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2))), D)),
                                                        pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(2)), pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1))),
                                                        B.app(
                                                            B.const(d_b5d3_del1_go), d, n1, A, D, s3, c0_1, k1_1, rw_c2, rn_c2, rw_k2, rn_k2, f2, C2, ihn,
                                                            pair_f(
                                                                cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2),
                                                                b5d3_del2_hh(d, n1, s3, c0_1, k1_1, rw_c2, rw_k2, f2, C2),
                                                                hu2_2,
                                                                pair_f(
                                                                    and_f(and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), pr.nat_lt(rw_c2, twc2))), and_f(and_f(pr.nat_lt(rw_k2, twk2), or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2))), and_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twk2), B.nat_lit(1)), not_f(B.idf(B.nat(), twk2, rw_c2))))),
                                                                    and_f(c0_fge2_case_ty(n1, s3, c0_1, rw_c2, C2), and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2))),
                                                                    pair_f(
                                                                        and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), pr.nat_lt(rw_c2, twc2))),
                                                                        and_f(and_f(pr.nat_lt(rw_k2, twk2), or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2))), and_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twk2), B.nat_lit(1)), not_f(B.idf(B.nat(), twk2, rw_c2)))),
                                                                        pair_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), pr.nat_lt(rw_c2, twc2)), pair_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3)), hc0_le, hk1_le), pair_f(not_f(B.idf(B.nat(), c0_1, k1_1)), pr.nat_lt(rw_c2, twc2), hne_ck, hrwc2_lt)),
                                                                        pair_f(
                                                                            and_f(pr.nat_lt(rw_k2, twk2), or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2))),
                                                                            and_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twk2), B.nat_lit(1)), not_f(B.idf(B.nat(), twk2, rw_c2))),
                                                                            pair_f(pr.nat_lt(rw_k2, twk2), or_f(pr.nat_lt(rw_k2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), rw_k2)), hrwk2_lt, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: or_f(pr.nat_lt(u, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), k1_1), u))), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, rw_k1)), rw_k2, pr.sym(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, rw_k1)), hrwk2_eq), B.app(B.const(self.d_wires_at_lt2_or_reads), tw0, cw0, F, B.app(B.fst(C1), B.succ(k1_1)), B.app(B.fst(C2), k1_1), rw_k1, pair_f(pr.nat_le(B.nat_lit(2), tw0), and_f(fg.del_wires_at(tw0, cw0, F, B.app(B.fst(C1), B.succ(k1_1)), B.app(B.fst(C2), k1_1)), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.succ(k1_1)), rw_k1))), B.pair(pr.nat_le(B.nat_lit(2), tw0), pr.add(n1, B.zero()), B.refl_f(B.nat(), tw0)), pair_f(fg.del_wires_at(tw0, cw0, F, B.app(B.fst(C1), B.succ(k1_1)), B.app(B.fst(C2), k1_1)), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.succ(k1_1)), rw_k1)), B.app(B.snd(dws), k1_1, B.pair(pr.nat_le(B.zero(), k1_1), k1_1, B.refl_f(B.nat(), k1_1))), B.snd(B.fst(B.fst(B.snd(hh))))))))),
                                                                            pair_f(
                                                                                pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twk2), B.nat_lit(1)),
                                                                                not_f(B.idf(B.nat(), twk2, rw_c2)),
                                                                                pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.nat_lit(1))), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twk2), pr.sym(B.nat(), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twk2), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), pr.trans(B.nat(), fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twk2), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), B.succ(twk2)), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(ut.d_wcnt_del_ge_eq), n1, B.succ(B.succ(s3)), B.fst(C1), B.fst(C2), B.zero(), cw0, F, twk2, pair_f(and_f(B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(s3)), B.fst(C2))), and_f(pr.nat_le(B.zero(), B.succ(B.succ(s3))), and_f(pr.nat_le(tw0, twk2), and_f(pr.nat_lt(cw0, tw0), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2))))), pair_f(B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.app(B.const(cc.acyclic_d), n1, B.succ(B.succ(s3)), B.fst(C2)), B.fst(B.snd(B.snd(C1))), B.fst(B.snd(B.snd(C2)))), pair_f(pr.nat_le(B.zero(), B.succ(B.succ(s3))), and_f(pr.nat_le(tw0, twk2), and_f(pr.nat_lt(cw0, tw0), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)))), B.pair(pr.nat_le(B.zero(), B.succ(B.succ(s3))), B.succ(B.succ(s3)), B.refl_f(B.nat(), B.succ(B.succ(s3)))), pair_f(pr.nat_le(tw0, twk2), and_f(pr.nat_lt(cw0, tw0), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n1, B.zero()), pr.add(n1, k1_1), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n1, n1, B.zero(), k1_1, B.app(B.const(pr.nat_le_refl_d), n1), B.pair(pr.nat_le(B.zero(), k1_1), k1_1, B.refl_f(B.nat(), k1_1)))), pair_f(pr.nat_lt(cw0, tw0), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), B.app(B.const(pr.nat_le_trans_d), B.succ(cw0), B.nat_lit(2), tw0, hcw0_lt, B.pair(pr.nat_le(B.nat_lit(2), tw0), pr.add(n1, B.zero()), B.refl_f(B.nat(), tw0))), dws))))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), u)), B.succ(twk2), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), B.succ(twk2), B.app(B.const(ut.d_add_succ_r_2), n1, k1_1))))), B.snd(B.fst(B.snd(hh)))),
                                                                                pr.or_elim(
                                                                                    pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2), not_f(B.idf(B.nat(), twk2, rw_c2)),
                                                                                    B.lam("hlt", pr.nat_lt(rw_c2, B.nat_lit(2)), lambda hlt: B.lam("heq", B.idf(B.nat(), twk2, rw_c2), lambda heq: B.app(B.const(ge.d_lt_ne), rw_c2, rw_c2, B.app(B.const(pr.nat_le_trans_d), B.succ(rw_c2), B.nat_lit(2), rw_c2, hlt, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), twk2, rw_c2, heq, B.pair(pr.nat_le(B.nat_lit(2), twk2), pr.add(n1, k1_1), B.refl_f(B.nat(), twk2)))), B.refl_f(B.nat(), rw_c2)))),
                                                                                    B.lam("heqy", B.idf(B.nat(), rw_c2, y2), lambda heqy: B.lam("heq", B.idf(B.nat(), twk2, rw_c2), lambda heq: B.app(hy2_ne_twk2, pr.sym(B.nat(), twk2, y2, pr.trans(B.nat(), twk2, rw_c2, y2, heq, heqy))))),
                                                                                    hrwc2_or_y2,
                                                                                ),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                    pair_f(
                                                                        c0_fge2_case_ty(n1, s3, c0_1, rw_c2, C2),
                                                                        and_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2)),
                                                                        B.app(B.const(d_b5d3_del1_c0_case), n1, s3, c0_1, cw0, y2, rw_c2, C2, pair_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), cw0), B.idf(B.nat(), B.snd(B.snd(gc2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), y2), B.idf(B.nat(), B.snd(B.snd(gc2)), cw0))), and_f(or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2)), or_f(pr.nat_lt(y2, B.nat_lit(2)), or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twc2), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T))))), hc2_wires, pair_f(or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), B.idf(B.nat(), rw_c2, y2)), or_f(pr.nat_lt(y2, B.nat_lit(2)), or_f(pr.nat_le(fg.wcnt(B.fst(C2), B.succ(B.succ(s3)), twc2), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n1), y2), B.idf(B.bool_t(), fg.has_fo2(B.fst(C2), B.succ(B.succ(s3)), y2), T)))), hrwc2_or_y2, hy2_cases))),
                                                                        pair_f(hm.is_h2mixed(d, n1, f2), cc.computes(n1, B.succ(B.succ(s3)), C2, f2), B.app(B.const(ut.d_h2mixed_xor), d, n1, out_neg1, f1, B.fst(B.snd(B.snd(hh)))), B.app(B.const(e3.d_comp_of_hev_all), n1, B.succ(B.succ(s3)), B.zero(), cw0, F, f1, C1, C2, how2, B.snd(B.snd(B.snd(hh))), heq_g0, hev_all)),
                                                                    ),
                                                                ),
                                                            ),
                                                            heqs2,
                                                        ),
                                                        pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1)))), pr.add(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), B.nat_lit(1)), pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(2)), B.app(B.const(pr.nat_add_assoc), fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1), B.nat_lit(1)), B.app(B.const(pr.nat_le_mono_add_d), pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1), B.nat_lit(1), hF2_drop1, pr.nat_le_const(1, 1))),
                                                    ),
                                                )
                                            )(B.app(B.const(d_c2_rw_lt2_or_y2), gc2, cw0, y2, rw_c2, pair_f(and_f(pr.nat_lt(cw0, B.nat_lit(2)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), cw0), B.idf(B.nat(), B.snd(B.snd(gc2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), y2), B.idf(B.nat(), B.snd(B.snd(gc2)), cw0)))), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(gc2, rw_c2)), pair_f(pr.nat_lt(cw0, B.nat_lit(2)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), cw0), B.idf(B.nat(), B.snd(B.snd(gc2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), y2), B.idf(B.nat(), B.snd(B.snd(gc2)), cw0))), hcw0_lt, hc2_wires), hrwc2_in)))
                                        )(
                                            B.fst(B.fst(B.fst(B.fst(hh)))), B.snd(B.fst(B.fst(B.fst(hh)))), B.fst(B.snd(B.fst(B.fst(hh)))), B.snd(B.snd(B.snd(B.fst(B.fst(hh))))),
                                            B.app(B.const(d_b5d3_c2_wires), tw0, cw0, y1, B.app(B.fst(C1), B.succ(c0_1)), gc2, pair_f(fg.del_wires_at(tw0, cw0, F, B.app(B.fst(C1), B.succ(c0_1)), gc2), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), tw0))), B.app(B.snd(dws), c0_1, B.pair(pr.nat_le(B.zero(), c0_1), c0_1, B.refl_f(B.nat(), c0_1))), B.fst(B.snd(B.snd(B.fst(hh)))))),
                                            B.app(B.const(d_b5d3_y1_to_c2), n1, s3, c0_1, cw0, y1, C1, C2, pair_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2))), and_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), c1_y1_case_ty(n1, s3, c0_1, y1, C1)), pair_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2)), B.fst(B.fst(B.fst(B.fst(hh)))), B.snd(B.snd(B.snd(B.fst(B.fst(hh)))))), pair_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), c1_y1_case_ty(n1, s3, c0_1, y1, C1), dws, B.snd(B.snd(B.snd(B.snd(B.fst(hh)))))))),
                                            B.app(B.const(self.d_remap_ne_ge), tw0, cw0, F, y1, twk2, pair_f(pr.nat_le(tw0, twk2), and_f(not_f(B.idf(B.nat(), twk2, cw0)), not_f(B.idf(B.nat(), y1, B.succ(twk2)))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n1, B.zero()), pr.add(n1, k1_1), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n1, n1, B.zero(), k1_1, B.app(B.const(pr.nat_le_refl_d), n1), B.pair(pr.nat_le(B.zero(), k1_1), k1_1, B.refl_f(B.nat(), k1_1)))), pair_f(not_f(B.idf(B.nat(), twk2, cw0)), not_f(B.idf(B.nat(), y1, B.succ(twk2))), B.lam("heq", B.idf(B.nat(), twk2, cw0), lambda heq: B.app(B.const(ge.d_lt_ne), cw0, cw0, B.app(B.const(pr.nat_le_trans_d), B.succ(cw0), B.nat_lit(2), cw0, B.snd(B.snd(B.snd(B.fst(B.fst(hh))))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(2), u)), twk2, cw0, heq, B.pair(pr.nat_le(B.nat_lit(2), twk2), pr.add(n1, k1_1), B.refl_f(B.nat(), twk2)))), B.refl_f(B.nat(), cw0))), B.lam("heq", B.idf(B.nat(), y1, B.succ(twk2)), lambda heq: B.app(B.fst(B.snd(B.snd(B.snd(B.fst(hh))))), pr.trans(B.nat(), y1, B.succ(twk2), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), heq, pr.sym(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), B.succ(twk2), B.app(B.const(ut.d_add_succ_r_2), n1, k1_1)))))))),
                                        )
                                    )(
                                        pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), pr.add(B.nat_lit(2), pr.add(n1, k1_1)),
                                        B.app(B.fst(C2), c0_1), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, y1)),
                                        B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, B.fst(B.snd(C1)))),
                                        ut.xor_fn(B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, B.fst(B.snd(C1)))), f1),
                                        B.fst(h1), B.fst(B.snd(h1)), B.fst(B.snd(B.snd(h1))), B.snd(B.snd(B.snd(h1))),
                                        B.fst(B.fst(B.fst(h2))), B.snd(B.fst(B.fst(h2))), B.fst(B.snd(B.fst(h2))), B.snd(B.snd(B.fst(h2))),
                                        B.fst(B.snd(h2)), B.fst(B.snd(B.snd(h2))), B.fst(B.snd(B.snd(B.snd(h2)))), B.snd(B.snd(B.snd(B.snd(h2)))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Lifted Sigma/bundle types for `d_b5d3_del1_body` (`V_DEF_LAZY` -> O(1) conv under 22 outer lambdas!)
        d_c2deg_sig_ty = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat())],
                lambda n1, s3, c0_1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(s3))), B.sort_f(0)),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat())],
                lambda n1, s3, c0_1: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.sigma(
                        "rw_c2", B.nat(),
                        lambda rw_c2: B.sigma(
                            "rn_c2", B.bool_t(),
                            lambda rn_c2: and_f(
                                and_f(pr.nat_lt(rw_c2, pr.add(B.nat_lit(2), pr.add(n1, c0_1))), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), c0_1), rw_c2))),
                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        c2deg_sig_ty = lambda n1, s3, c0_1, C2: B.app(B.const(d_c2deg_sig_ty), n1, s3, c0_1, C2)
        d_k2eq_sig_ty = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat()), ("cw0", B.nat()), ("rw_k1", B.nat())],
                lambda n1, s3, k1_1, cw0, rw_k1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(s3))), B.sort_f(0)),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat()), ("cw0", B.nat()), ("rw_k1", B.nat())],
                lambda n1, s3, k1_1, cw0, rw_k1: B.lam(
                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                    lambda C2: B.sigma(
                        "rw_k2", B.nat(),
                        lambda rw_k2: B.sigma(
                            "rn_k2", B.bool_t(),
                            lambda rn_k2: and_f(
                                and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))),
                                B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, rw_k1))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        k2eq_sig_ty = lambda n1, s3, k1_1, cw0, rw_k1, C2: B.app(B.const(d_k2eq_sig_ty), n1, s3, k1_1, cw0, rw_k1, C2)
        d_del1_c1_heqs_ty = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat()), ("cw0", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t())],
                lambda n1, s3, k1_1, cw0, rw_k1, rn_k1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.sort_f(0)),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat()), ("cw0", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t())],
                lambda n1, s3, k1_1, cw0, rw_k1, rn_k1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: and_f(
                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))),
                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), rw_k1, rn_k1))),
                    ),
                ),
            ),
        )
        del1_c1_heqs_ty = lambda n1, s3, k1_1, cw0, rw_k1, rn_k1, C1: B.app(B.const(d_del1_c1_heqs_ty), n1, s3, k1_1, cw0, rw_k1, rn_k1, C1)
        # Isolated tiny builders for `d_b5d3_del1_body` returning lifted Sigma packages!
        d_b5d3_del1_mk_c2deg = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("cw0", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, cw0, y1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            and_f(
                                and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2))),
                                and_f(
                                    fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)),
                                    or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))))),
                                ),
                            ),
                            c2deg_sig_ty(n1, s3, c0_1, C2),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("cw0", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, cw0, y1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "hh", and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2))), and_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))))))),
                            lambda hh: (
                                lambda tw0, twc2, gc2, y2, rw_c2, rn_c2, hc0_le, hcw0_lt, dws, hc1_w: B.pair(
                                    c2deg_sig_ty(n1, s3, c0_1, C2), rw_c2,
                                    B.pair(
                                        B.sigma("rn", B.bool_t(), lambda rn: and_f(and_f(pr.nat_lt(rw_c2, twc2), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(gc2, rw_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), twc2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn))))),
                                        rn_c2,
                                        pair_f(
                                            and_f(pr.nat_lt(rw_c2, twc2), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(gc2, rw_c2))),
                                            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), twc2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))),
                                            pair_f(pr.nat_lt(rw_c2, twc2), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(gc2, rw_c2)), B.app(B.const(ut.d_deg_pair_lt_lim), gc2, twc2, pair_f(pr.nat_le(B.nat_lit(2), twc2), and_f(pr.nat_lt(B.fst(B.snd(gc2)), twc2), pr.nat_lt(B.snd(B.snd(gc2)), twc2)), B.pair(pr.nat_le(B.nat_lit(2), twc2), pr.add(n1, c0_1), B.refl_f(B.nat(), twc2)), B.app(B.fst(B.snd(B.snd(C2))), c0_1, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), c0_1, B.succ(s3), pr.nat_le_const(1, 1), hc0_le)))), B.app(B.const(ut.d_deg_pair_in_01uv), gc2)),
                                            B.app(B.const(ut.d_deg_eval_at_k), n1, B.succ(s3), c0_1, C2, B.app(B.const(d_b5d3_c2_deg), cw0, y2, gc2, pair_f(pr.nat_lt(cw0, B.nat_lit(2)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), cw0), B.idf(B.nat(), B.snd(B.snd(gc2)), y2)), and_f(B.idf(B.nat(), B.fst(B.snd(gc2)), y2), B.idf(B.nat(), B.snd(B.snd(gc2)), cw0))), hcw0_lt, B.app(B.const(d_b5d3_c2_wires), tw0, cw0, y1, B.app(B.fst(C1), B.succ(c0_1)), gc2, pair_f(fg.del_wires_at(tw0, cw0, F, B.app(B.fst(C1), B.succ(c0_1)), gc2), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), tw0))), B.app(B.snd(dws), c0_1, B.pair(pr.nat_le(B.zero(), c0_1), c0_1, B.refl_f(B.nat(), c0_1))), hc1_w))))),
                                        ),
                                    ),
                                )
                            )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), B.app(B.fst(C2), c0_1), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, y1)), B.fst(B.app(B.const(gt.d_deg_pair), B.app(B.fst(C2), c0_1))), B.snd(B.app(B.const(gt.d_deg_pair), B.app(B.fst(C2), c0_1))), B.fst(B.fst(hh)), B.snd(B.fst(hh)), B.fst(B.snd(hh)), B.snd(B.snd(hh))),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del1_mk_k2eq = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat()), ("cw0", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t())],
                lambda n1, s3, k1_1, cw0, rw_k1, rn_k1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            and_f(
                                and_f(and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2))), pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))),
                                and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), del1_c1_heqs_ty(n1, s3, k1_1, cw0, rw_k1, rn_k1, C1)),
                            ),
                            k2eq_sig_ty(n1, s3, k1_1, cw0, rw_k1, C2),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat()), ("cw0", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t())],
                lambda n1, s3, k1_1, cw0, rw_k1, rn_k1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "hh", and_f(and_f(and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2))), pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))), and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), del1_c1_heqs_ty(n1, s3, k1_1, cw0, rw_k1, rn_k1, C1))),
                            lambda hh: (
                                lambda tw0, twk2, rw_k2, rn_k2, hk1_le, hcw0_lt, hrwk1_lt, hev_all, heqs: (
                                    lambda hrwk2_lt: B.pair(
                                        k2eq_sig_ty(n1, s3, k1_1, cw0, rw_k1, C2), rw_k2,
                                        B.pair(
                                            B.sigma("rn", B.bool_t(), lambda rn: and_f(and_f(pr.nat_lt(rw_k2, twk2), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), twk2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn)))), B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, rw_k1))))),
                                            rn_k2,
                                            pair_f(
                                                and_f(pr.nat_lt(rw_k2, twk2), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), twk2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))),
                                                B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, rw_k1))),
                                                pair_f(
                                                    pr.nat_lt(rw_k2, twk2),
                                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), twk2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2))),
                                                    hrwk2_lt,
                                                    B.lam("x", cc.assign_ty, lambda x: B.app(B.const(e3.d_transfer_gate_eq), n1, B.succ(B.succ(s3)), B.zero(), cw0, F, B.succ(k1_1), k1_1, rw_k1, rn_k1, C1, B.fst(C2), pair_f(and_f(pr.nat_lt(B.succ(k1_1), B.succ(B.succ(B.succ(s3)))), pr.nat_lt(k1_1, B.succ(B.succ(s3)))), and_f(pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), pr.nat_lt(rw_k2, twk2)), pair_f(pr.nat_lt(B.succ(k1_1), B.succ(B.succ(B.succ(s3)))), pr.nat_lt(k1_1, B.succ(B.succ(s3))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), k1_1, B.succ(s3), pr.nat_le_const(2, 2), hk1_le), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(1), B.nat_lit(1), k1_1, B.succ(s3), pr.nat_le_const(1, 1), hk1_le)), pair_f(pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), pr.nat_lt(rw_k2, twk2), hrwk1_lt, hrwk2_lt)), pr.trans(B.prod(B.nat(), B.bool_t()), B.app(B.const(rw.d_remap_w), tw0, cw0, F, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_remap_w), tw0, cw0, F, B.succ(twk2)), pair_f(B.nat(), B.bool_t(), twk2, F), pr.cong(B.nat(), B.prod(B.nat(), B.bool_t()), B.lam("u", B.nat(), lambda u: B.app(B.const(rw.d_remap_w), tw0, cw0, F, u)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), B.succ(twk2), B.app(B.const(ut.d_add_succ_r_2), n1, k1_1)), B.app(B.const(e3.d_remap_pair_succ_ge), tw0, cw0, F, twk2, B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n1, B.zero()), pr.add(n1, k1_1), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n1, n1, B.zero(), k1_1, B.app(B.const(pr.nat_le_refl_d), n1), B.pair(pr.nat_le(B.zero(), k1_1), k1_1, B.refl_f(B.nat(), k1_1)))))), hev_all, heqs, x)),
                                                ),
                                                B.refl_f(B.nat(), rw_k2),
                                            ),
                                        ),
                                    )
                                )(B.app(B.const(self.d_remap_lt_succ), tw0, cw0, F, twk2, rw_k1, pair_f(pr.nat_le(tw0, twk2), and_f(pr.nat_lt(cw0, tw0), pr.nat_lt(rw_k1, B.succ(twk2))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), pr.add(n1, B.zero()), pr.add(n1, k1_1), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_mono_add_d), n1, n1, B.zero(), k1_1, B.app(B.const(pr.nat_le_refl_d), n1), B.pair(pr.nat_le(B.zero(), k1_1), k1_1, B.refl_f(B.nat(), k1_1)))), pair_f(pr.nat_lt(cw0, tw0), pr.nat_lt(rw_k1, B.succ(twk2)), B.app(B.const(pr.nat_le_trans_d), B.succ(cw0), B.nat_lit(2), tw0, hcw0_lt, B.pair(pr.nat_le(B.nat_lit(2), tw0), pr.add(n1, B.zero()), B.refl_f(B.nat(), tw0))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(rw_k1, u)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), B.succ(twk2), B.app(B.const(ut.d_add_succ_r_2), n1, k1_1), hrwk1_lt)))))
                            )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, rw_k1)), bool_xor(rn_k1, B.snd(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, rw_k1))), B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))), B.snd(B.fst(hh)), B.fst(B.snd(hh)), B.snd(B.snd(hh))),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del1_pack_c2 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                            B.arrow(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), c2deg_sig_ty(n1, s3, c0_1, C2)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "hh", b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                            lambda hh: B.lam(
                                "dws", fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)),
                                lambda dws: (
                                    lambda tw0: B.app(
                                        B.const(d_b5d3_del1_mk_c2deg), n1, s3, c0_1, cw0, y1, C1, C2,
                                        pair_f(
                                            and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2))),
                                            and_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), tw0)))),
                                            pair_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2)), B.fst(B.fst(B.fst(B.fst(hh)))), B.snd(B.snd(B.snd(B.fst(B.fst(hh)))))),
                                            pair_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), tw0))), dws, B.fst(B.snd(B.snd(B.fst(hh))))),
                                        ),
                                    )
                                )(pr.add(B.nat_lit(2), pr.add(n1, B.zero()))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del1_pack_k2 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                            B.arrow(
                                del1_c1_heqs_ty(n1, s3, k1_1, cw0, rw_k1, rn_k1, C1),
                                B.arrow(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), k2eq_sig_ty(n1, s3, k1_1, cw0, rw_k1, C2)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "hh", b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                            lambda hh: B.lam(
                                "heqs", del1_c1_heqs_ty(n1, s3, k1_1, cw0, rw_k1, rn_k1, C1),
                                lambda heqs: B.lam(
                                    "hev_all", e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)),
                                    lambda hev_all: B.app(
                                        B.const(d_b5d3_del1_mk_k2eq), n1, s3, k1_1, cw0, rw_k1, rn_k1, C1, C2,
                                        pair_f(
                                            and_f(and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2))), pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))),
                                            and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), del1_c1_heqs_ty(n1, s3, k1_1, cw0, rw_k1, rn_k1, C1)),
                                            pair_f(and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2))), pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), pair_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_lt(cw0, B.nat_lit(2)), B.snd(B.fst(B.fst(B.fst(hh)))), B.snd(B.snd(B.snd(B.fst(B.fst(hh)))))), B.fst(B.fst(B.fst(B.snd(hh))))),
                                            pair_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), del1_c1_heqs_ty(n1, s3, k1_1, cw0, rw_k1, rn_k1, C1), hev_all, heqs),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del1_fge2_drop = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                            B.arrow(
                                fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)),
                                pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1))),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "hh", b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                            lambda hh: B.lam(
                                "dws", fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)),
                                lambda dws: B.app(
                                    B.const(fg.d_fge2_del_const_drop_q), n1, B.succ(B.succ(s3)), B.fst(C1), B.fst(C2), B.zero(), cw0, F, q1,
                                    pair_f(
                                        and_f(pr.nat_le(B.zero(), B.succ(B.succ(s3))), and_f(pr.nat_lt(cw0, B.nat_lit(2)), pr.nat_lt(q1, n1))),
                                        and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2))),
                                        pair_f(pr.nat_le(B.zero(), B.succ(B.succ(s3))), and_f(pr.nat_lt(cw0, B.nat_lit(2)), pr.nat_lt(q1, n1)), B.pair(pr.nat_le(B.zero(), B.succ(B.succ(s3))), B.succ(B.succ(s3)), B.refl_f(B.nat(), B.succ(B.succ(s3)))), pair_f(pr.nat_lt(cw0, B.nat_lit(2)), pr.nat_lt(q1, n1), B.snd(B.snd(B.snd(B.fst(B.fst(hh))))), B.fst(B.snd(B.snd(B.fst(B.fst(hh))))))),
                                        pair_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))), fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), B.fst(B.snd(B.fst(hh))), dws),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del1_h1_ty = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.arrow(cc.circuit_ty(n1, B.succ(B.succ(s3))), B.sort_f(0))),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: and_f(b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1), and_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), and_f(B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, B.fst(B.snd(C1))))), cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2)))),
                    ),
                ),
            ),
        )
        b5d3_del1_h1_ty = lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1, C2: B.app(B.const(d_b5d3_del1_h1_ty), d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1, C2)
        d_b5d3_del1_pack_h1 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                            B.arrow(
                                fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)),
                                B.arrow(
                                    B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, B.fst(B.snd(C1))))),
                                    B.arrow(cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2), b5d3_del1_h1_ty(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1, C2)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "hh", b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                            lambda hh: B.lam(
                                "dws", fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)),
                                lambda dws: B.lam(
                                    "how2", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, B.fst(B.snd(C1))))),
                                    lambda how2: B.lam(
                                        "hu2_2", cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2),
                                        lambda hu2_2: (
                                            lambda tw0: pair_f(b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1), and_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), and_f(B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, B.fst(B.snd(C1))))), cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2))), hh, pair_f(fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)), and_f(B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, B.fst(B.snd(C1))))), cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2)), dws, pair_f(B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, B.fst(B.snd(C1))))), cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2), how2, hu2_2)))
                                        )(pr.add(B.nat_lit(2), pr.add(n1, B.zero()))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del1_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rw_c2, rn_c2, rw_k2, rn_k2, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                b5d3_del1_h1_ty(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1, C2),
                                B.arrow(
                                    and_f(
                                        and_f(and_f(pr.nat_lt(rw_c2, pr.add(B.nat_lit(2), pr.add(n1, c0_1))), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), c0_1), rw_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2)))),
                                        and_f(
                                            and_f(and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))), B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, rw_k1)))),
                                            and_f(
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))),
                                                and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)))),
                                            ),
                                        ),
                                    ),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rw_c2", B.nat()), ("rn_c2", B.bool_t()), ("rw_k2", B.nat()), ("rn_k2", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rw_c2, rn_c2, rw_k2, rn_k2, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "h1", b5d3_del1_h1_ty(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1, C2),
                                lambda h1: B.lam(
                                    "hp", and_f(and_f(and_f(pr.nat_lt(rw_c2, pr.add(B.nat_lit(2), pr.add(n1, c0_1))), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C2), c0_1), rw_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), pr.add(B.nat_lit(2), pr.add(n1, c0_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2)))), and_f(and_f(and_f(pr.nat_lt(rw_k2, pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), pr.add(B.nat_lit(2), pr.add(n1, k1_1))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))), B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, rw_k1)))), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1))))))),
                                    lambda hp: (
                                        lambda tw0, twc2, twk2, gc2, pc2, pk2_all, htail: B.app(
                                            B.const(d_b5d3_del1_step), d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rw_c2, rn_c2, rw_k2, rn_k2, f1, C1, C2, ihn, h1,
                                            pair_f(
                                                and_f(and_f(pr.nat_lt(rw_c2, twc2), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(gc2, rw_c2))), and_f(pr.nat_lt(rw_k2, twk2), B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, rw_k1))))),
                                                and_f(and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), twc2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), twk2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), tw0), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)))))),
                                                pair_f(and_f(pr.nat_lt(rw_c2, twc2), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(gc2, rw_c2))), and_f(pr.nat_lt(rw_k2, twk2), B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, rw_k1)))), B.fst(pc2), pair_f(pr.nat_lt(rw_k2, twk2), B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, rw_k1))), B.fst(B.fst(pk2_all)), B.snd(pk2_all))),
                                                pair_f(and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), twc2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), twk2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), tw0), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1))))), pair_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), twc2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), twk2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2))), B.snd(pc2), B.snd(B.fst(pk2_all))), htail),
                                            ),
                                        )
                                    )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), B.app(B.fst(C2), c0_1), B.fst(hp), B.fst(B.snd(hp)), B.snd(B.snd(hp))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del1_unpack = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.pi(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                b5d3_del1_h1_ty(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1, C2),
                                B.arrow(
                                    and_f(
                                        c2deg_sig_ty(n1, s3, c0_1, C2),
                                        and_f(
                                            k2eq_sig_ty(n1, s3, k1_1, cw0, rw_k1, C2),
                                            and_f(
                                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))),
                                                and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)))),
                                            ),
                                        ),
                                    ),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                        lambda C2: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "h1", b5d3_del1_h1_ty(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1, C2),
                                lambda h1: B.lam(
                                    "hsig", and_f(c2deg_sig_ty(n1, s3, c0_1, C2), and_f(k2eq_sig_ty(n1, s3, k1_1, cw0, rw_k1, C2), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1))))))),
                                    lambda hsig: (
                                        lambda tw0, twc2, twk2, gc2, pc2_sig, pk2_sig, htail: (
                                            lambda rw_c2, rn_c2, rw_k2, rn_k2: B.app(
                                                B.const(d_b5d3_del1_go), d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rw_c2, rn_c2, rw_k2, rn_k2, f1, C1, C2, ihn, h1,
                                                pair_f(
                                                    and_f(and_f(pr.nat_lt(rw_c2, twc2), or_f(pr.nat_lt(rw_c2, B.nat_lit(2)), fg.reads_w(gc2, rw_c2))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(c0_1), twc2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, c0_1), rw_c2, rn_c2)))),
                                                    and_f(and_f(and_f(pr.nat_lt(rw_k2, twk2), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), twk2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))), B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, rw_k1)))), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), tw0), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)))))),
                                                    B.snd(B.snd(pc2_sig)),
                                                    pair_f(and_f(and_f(pr.nat_lt(rw_k2, twk2), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, B.succ(k1_1), twk2), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C2), x, k1_1), rw_k2, rn_k2)))), B.idf(B.nat(), rw_k2, B.fst(B.app(B.const(rw.d_remap_w), tw0, cw0, F, rw_k1)))), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), tw0), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1))))), B.snd(B.snd(pk2_sig)), htail),
                                                ),
                                            )
                                        )(B.fst(pc2_sig), B.fst(B.snd(pc2_sig)), B.fst(pk2_sig), B.fst(B.snd(pk2_sig)))
                                    )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.add(B.nat_lit(2), pr.add(n1, c0_1)), pr.add(B.nat_lit(2), pr.add(n1, k1_1)), B.app(B.fst(C2), c0_1), B.fst(hsig), B.fst(B.snd(hsig)), B.snd(B.snd(hsig))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_del1_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.arrow(
                        ut.p_u2_gen(d, n1, A, D),
                        B.arrow(
                            b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                            B.arrow(
                                del1_c1_heqs_ty(n1, s3, k1_1, cw0, rw_k1, rn_k1, C1),
                                B.pi(
                                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                                    lambda C2: B.arrow(
                                        fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)),
                                        B.arrow(
                                            B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, B.fst(B.snd(C1))))),
                                            B.arrow(
                                                cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2),
                                                B.arrow(
                                                    e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)),
                                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1))), D)),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "hh", b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                            lambda hh: B.lam(
                                "heqs", del1_c1_heqs_ty(n1, s3, k1_1, cw0, rw_k1, rn_k1, C1),
                                lambda heqs: B.lam(
                                    "C2", cc.circuit_ty(n1, B.succ(B.succ(s3))),
                                    lambda C2: B.lam(
                                        "dws", fg.del_wire_spec(n1, B.fst(C1), B.zero(), cw0, F, B.fst(C2)),
                                        lambda dws: B.lam(
                                            "how2", B.idf(B.nat(), B.fst(B.snd(C2)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), cw0, F, B.fst(B.snd(C1))))),
                                            lambda how2: B.lam(
                                                "hu2_2", cc.in_basis(n1, B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C2),
                                                lambda hu2_2: B.lam(
                                                    "hev_all", e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)),
                                                    lambda hev_all: B.app(
                                                        B.const(d_b5d3_del1_unpack), d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1, C2, ihn,
                                                        B.app(B.const(d_b5d3_del1_pack_h1), d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1, C2, hh, dws, how2, hu2_2),
                                                        pair_f(
                                                            c2deg_sig_ty(n1, s3, c0_1, C2),
                                                            and_f(k2eq_sig_ty(n1, s3, k1_1, cw0, rw_k1, C2), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)))))),
                                                            B.app(B.const(d_b5d3_del1_pack_c2), d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1, C2, hh, dws),
                                                            pair_f(k2eq_sig_ty(n1, s3, k1_1, cw0, rw_k1, C2), and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1))))), B.app(B.const(d_b5d3_del1_pack_k2), d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1, C1, C2, hh, heqs, hev_all), pair_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), and_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)))), B.fst(heqs), pair_f(e3.hev_all_ty(n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1, B.fst(C2)), pr.nat_le(pr.add(fg.fge2(n1, B.succ(B.succ(s3)), B.fst(C2)), B.nat_lit(1)), fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1))), hev_all, B.app(B.const(d_b5d3_del1_fge2_drop), d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1, C2, hh, dws)))),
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
        # Isolated worker taking pure BVARs `q1, y1, rw_k1, rn_k1` after `sub x_p = bi0` -> calls `e3.d_with_del_ckt_full` + `d_b5d3_del1_body`!
        d_b5d3_sub_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.arrow(
                        ut.p_u2_gen(d, n1, A, D),
                        B.arrow(
                            and_f(cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1), b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1)),
                            B.arrow(
                                and_f(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))),
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), rw_k1, rn_k1))),
                                ),
                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "hh", and_f(cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1), b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1)),
                            lambda hh: B.lam(
                                "heqs", and_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), rw_k1, rn_k1)))),
                                lambda heqs: B.app(
                                    B.const(e3.d_with_del_ckt_full), n1, B.succ(B.succ(s3)), B.zero(), cw0, F, C1,
                                    pair_f(pr.nat_le(B.zero(), B.succ(B.succ(s3))), pr.nat_lt(cw0, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.pair(pr.nat_le(B.zero(), B.succ(B.succ(s3))), B.succ(B.succ(s3)), B.refl_f(B.nat(), B.succ(B.succ(s3)))), B.app(B.const(pr.nat_le_trans_d), B.succ(cw0), B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.snd(B.snd(B.snd(B.fst(B.fst(B.snd(hh)))))), B.pair(pr.nat_le(B.nat_lit(2), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), pr.add(n1, B.zero()), B.refl_f(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))))),
                                    B.fst(hh),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1))), D)),
                                    B.app(B.const(d_b5d3_del1_body), d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1, C1, ihn, B.snd(hh), heqs),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Isolated transport of original `y` condition in `C` across `sub x_p = bi0` to `c1_y1_case_ty`!
        self.d_c_y_case_ty = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("y", B.nat())],
                lambda n1, s3, c0_1, p, q, y: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))), B.sort_f(0)),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("y", B.nat())],
                lambda n1, s3, c0_1, p, q, y: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: or_f(
                        pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), B.nat_lit(1)),
                        or_f(
                            pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y),
                            and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))),
                        ),
                    ),
                ),
            ),
        )
        c_y_case_ty = lambda n1, s3, c0_1, p, q, y, C: B.app(B.const(self.d_c_y_case_ty), n1, s3, c0_1, p, q, y, C)
        self.c_y_case_ty = c_y_case_ty
        # Helper for the `p < r` subcase inside `d_b5d3_y_to_c1` (zero `rw.d_gt_imp_pos_and_le_pred` duplication)
        d_b5d3_y_to_c1_in_gt = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("y", B.nat()), ("r", B.nat()), ("r1", B.nat())],
                lambda n1, s3, p, bi0, y, r, r1: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            and_f(
                                and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)), B.idf(B.nat(), B.succ(r1), r))),
                                and_f(and_f(pr.nat_le(p, r1), pr.nat_lt(r1, n1)), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), B.zero()), y), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))),
                            ),
                            (
                                lambda y1: and_f(pr.nat_lt(y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T)))
                            )(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("y", B.nat()), ("r", B.nat()), ("r1", B.nat())],
                lambda n1, s3, p, bi0, y, r, r1: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", and_f(and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)), B.idf(B.nat(), B.succ(r1), r))), and_f(and_f(pr.nat_le(p, r1), pr.nat_lt(r1, n1)), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), B.zero()), y), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T)))),
                            lambda hh: (
                                lambda wp, cw_b, y1, hfst, hy_eq_2r, hr_eq_sr1, hp_le_r1, hr1_lt_n1, hrb0_f, hfo2_y: (
                                    lambda hy1_eq_2r1: pair_f(
                                        pr.nat_lt(y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))),
                                        and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T)),
                                        pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, pr.add(B.nat_lit(2), pr.add(n1, B.zero())))), pr.add(B.nat_lit(2), r1), y1, pr.sym(B.nat(), y1, pr.add(B.nat_lit(2), r1), hy1_eq_2r1), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), r1), pr.add(B.nat_lit(2), u))), n1, pr.add(n1, B.zero()), pr.sym(B.nat(), pr.add(n1, B.zero()), n1, B.app(B.const(rw.d_add_zero_r), n1)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(r1), n1, pr.nat_le_const(2, 2), hr1_lt_n1))),
                                        pair_f(
                                            B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F),
                                            B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T),
                                            pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), fg.reads_b(B.app(B.fst(C), B.zero()), y), F, pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), fg.reads_b(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.zero()), pr.add(B.nat_lit(2), r1)), fg.reads_b(B.app(B.fst(C), B.zero()), y), pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), fg.reads_b(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), r1)), fg.reads_b(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.zero()), pr.add(B.nat_lit(2), r1)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: fg.reads_b(B.app(B.fst(C1), B.zero()), u)), y1, pr.add(B.nat_lit(2), r1), hy1_eq_2r1), pr.cong(rw.gates_ty, B.bool_t(), B.lam("gs", rw.gates_ty, lambda gs: fg.reads_b(B.app(gs, B.zero()), pr.add(B.nat_lit(2), r1))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst)), pr.trans(B.bool_t(), fg.reads_b(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.zero()), pr.add(B.nat_lit(2), r1)), fg.reads_b(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), B.succ(r1))), fg.reads_b(B.app(B.fst(C), B.zero()), y), B.app(B.const(fg.d_sub_reads_ge), B.fst(C), p, bi0, r1, B.zero(), hp_le_r1), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: fg.reads_b(B.app(B.fst(C), B.zero()), u)), pr.add(B.nat_lit(2), B.succ(r1)), y, pr.trans(B.nat(), pr.add(B.nat_lit(2), B.succ(r1)), pr.add(B.nat_lit(2), r), y, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), B.succ(r1), r, hr_eq_sr1), pr.sym(B.nat(), y, pr.add(B.nat_lit(2), r), hy_eq_2r))))), hrb0_f),
                                            pr.trans(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T, pr.trans(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), fg.has_fo2(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r1)), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), pr.trans(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r1)), fg.has_fo2(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r1)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), u)), y1, pr.add(B.nat_lit(2), r1), hy1_eq_2r1), pr.cong(rw.gates_ty, B.bool_t(), B.lam("gs", rw.gates_ty, lambda gs: fg.has_fo2(gs, B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r1))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.nat_lit(1), u)), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r1)), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), y), pr.trans(B.nat(), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r1)), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), B.succ(r1))), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), y), B.app(B.const(fg.d_wcnt_sub_ge), B.fst(C), B.succ(B.succ(B.succ(s3))), p, bi0, r1, hp_le_r1), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), u)), pr.add(B.nat_lit(2), B.succ(r1)), y, pr.trans(B.nat(), pr.add(B.nat_lit(2), B.succ(r1)), pr.add(B.nat_lit(2), r), y, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), B.succ(r1), r, hr_eq_sr1), pr.sym(B.nat(), y, pr.add(B.nat_lit(2), r), hy_eq_2r)))))), hfo2_y),
                                        ),
                                    )
                                )(pr.trans(B.nat(), y1, B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, B.succ(pr.add(B.nat_lit(2), r1)))), pr.add(B.nat_lit(2), r1), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, u))), y, B.succ(pr.add(B.nat_lit(2), r1)), pr.trans(B.nat(), y, pr.add(B.nat_lit(2), B.succ(r1)), B.succ(pr.add(B.nat_lit(2), r1)), pr.trans(B.nat(), y, pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), B.succ(r1)), hy_eq_2r, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), r, B.succ(r1), pr.sym(B.nat(), B.succ(r1), r, hr_eq_sr1))), B.app(B.const(rw.d_add_succ_r), B.nat_lit(2), r1))), B.app(B.const(fg.d_remap_fst_succ_ge), wp, cw_b, F, pr.add(B.nat_lit(2), r1), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), p, r1, pr.nat_le_const(2, 2), hp_le_r1))))
                            )(
                                pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0),
                                B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)),
                                B.fst(B.fst(hh)), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))),
                                B.fst(B.fst(B.snd(hh))), B.snd(B.fst(B.snd(hh))), B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_y_to_c1_in_gt_wrap = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("y", B.nat()), ("r", B.nat())],
                lambda n1, s3, p, bi0, y, r: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            and_f(
                                and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)), pr.nat_lt(r, B.succ(n1)))),
                                and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_le(p, pr.pred(r))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), B.zero()), y), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))),
                            ),
                            (
                                lambda y1: and_f(pr.nat_lt(y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T)))
                            )(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("y", B.nat()), ("r", B.nat())],
                lambda n1, s3, p, bi0, y, r: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", and_f(and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)), pr.nat_lt(r, B.succ(n1)))), and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_le(p, pr.pred(r))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), B.zero()), y), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T)))),
                            lambda hh: (
                                lambda hr_eq: B.app(
                                    B.const(d_b5d3_y_to_c1_in_gt), n1, s3, p, bi0, y, r, pr.pred(r), C, C1,
                                    pair_f(
                                        and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)), B.idf(B.nat(), B.succ(pr.pred(r)), r))),
                                        and_f(and_f(pr.nat_le(p, pr.pred(r)), pr.nat_lt(pr.pred(r), n1)), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), B.zero()), y), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))),
                                        pair_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)), B.idf(B.nat(), B.succ(pr.pred(r)), r)), B.fst(B.fst(hh)), pair_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)), B.idf(B.nat(), B.succ(pr.pred(r)), r), B.fst(B.snd(B.fst(hh))), hr_eq)),
                                        pair_f(and_f(pr.nat_le(p, pr.pred(r)), pr.nat_lt(pr.pred(r), n1)), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), B.zero()), y), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T)), pair_f(pr.nat_le(p, pr.pred(r)), pr.nat_lt(pr.pred(r), n1), B.snd(B.fst(B.snd(hh))), B.app(B.const(pr.nat_le_pred_both_d), B.succ(pr.pred(r)), n1, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(n1))), r, B.succ(pr.pred(r)), pr.sym(B.nat(), B.succ(pr.pred(r)), r, hr_eq), B.snd(B.snd(B.fst(hh)))))), B.snd(B.snd(hh))),
                                    ),
                                )
                            )(B.app(B.const(rw.d_succ_pred_of_pos), r, B.fst(B.fst(B.snd(hh))))),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_y_to_c1_in = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("y", B.nat()), ("r", B.nat())],
                lambda n1, s3, p, q, bi0, y, r: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            and_f(
                                and_f(pr.nat_lt(p, B.succ(n1)), and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)))),
                                and_f(
                                    and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), p))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p))))),
                                    and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))),
                                ),
                            ),
                            (
                                lambda y1: and_f(pr.nat_lt(y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T)))
                            )(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("y", B.nat()), ("r", B.nat())],
                lambda n1, s3, p, q, bi0, y, r: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", and_f(and_f(pr.nat_lt(p, B.succ(n1)), and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)))), and_f(and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), p))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p))))), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))))),
                            lambda hh: (
                                lambda wp, cw_b, y1, hp, hfst, hy_eq_2r, hnep, hg0_w, hin, out_ty: (
                                    lambda hr_lt, hr_ne_p, hrb0_f: pr.bool_cases_eq(
                                        ge.lt_b(r, p), out_ty,
                                        lambda hlf: B.app(
                                            B.const(d_b5d3_y_to_c1_in_gt_wrap), n1, s3, p, bi0, y, r, C, C1,
                                            pair_f(
                                                and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)), pr.nat_lt(r, B.succ(n1)))),
                                                and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_le(p, pr.pred(r))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), B.zero()), y), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))),
                                                pair_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)), pr.nat_lt(r, B.succ(n1))), hfst, pair_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), r)), pr.nat_lt(r, B.succ(n1)), hy_eq_2r, hr_lt)),
                                                pair_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_le(p, pr.pred(r))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), B.zero()), y), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T)), B.app(B.const(rw.d_gt_imp_pos_and_le_pred), p, r, B.app(B.const(ge.d_lt_b_false_le), r, p, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), r, p, hr_ne_p)), pair_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), B.zero()), y), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T), hrb0_f, B.snd(B.snd(hin)))),
                                            ),
                                        ),
                                        lambda hlt: (
                                            lambda hr_lt_p, hy1_eq_2r: pair_f(
                                                pr.nat_lt(y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))),
                                                and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T)),
                                                pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, pr.add(B.nat_lit(2), pr.add(n1, B.zero())))), pr.add(B.nat_lit(2), r), y1, pr.sym(B.nat(), y1, pr.add(B.nat_lit(2), r), hy1_eq_2r), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), u))), n1, pr.add(n1, B.zero()), pr.sym(B.nat(), pr.add(n1, B.zero()), n1, B.app(B.const(rw.d_add_zero_r), n1)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(r), n1, pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_trans_d), B.succ(r), p, n1, hr_lt_p, B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp))))),
                                                pair_f(
                                                    B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F),
                                                    B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T),
                                                    pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), fg.reads_b(B.app(B.fst(C), B.zero()), y), F, pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), fg.reads_b(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.zero()), pr.add(B.nat_lit(2), r)), fg.reads_b(B.app(B.fst(C), B.zero()), y), pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), fg.reads_b(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), r)), fg.reads_b(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.zero()), pr.add(B.nat_lit(2), r)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: fg.reads_b(B.app(B.fst(C1), B.zero()), u)), y1, pr.add(B.nat_lit(2), r), hy1_eq_2r), pr.cong(rw.gates_ty, B.bool_t(), B.lam("gs", rw.gates_ty, lambda gs: fg.reads_b(B.app(gs, B.zero()), pr.add(B.nat_lit(2), r))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst)), pr.trans(B.bool_t(), fg.reads_b(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.zero()), pr.add(B.nat_lit(2), r)), fg.reads_b(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), r)), fg.reads_b(B.app(B.fst(C), B.zero()), y), B.app(B.const(fg.d_sub_reads_lt), B.fst(C), p, bi0, r, B.zero(), hr_lt_p), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: fg.reads_b(B.app(B.fst(C), B.zero()), u)), pr.add(B.nat_lit(2), r), y, pr.sym(B.nat(), y, pr.add(B.nat_lit(2), r), hy_eq_2r)))), hrb0_f),
                                                    pr.trans(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T, pr.trans(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), fg.has_fo2(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r)), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), pr.trans(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r)), fg.has_fo2(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), u)), y1, pr.add(B.nat_lit(2), r), hy1_eq_2r), pr.cong(rw.gates_ty, B.bool_t(), B.lam("gs", rw.gates_ty, lambda gs: fg.has_fo2(gs, B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.nat_lit(1), u)), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r)), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), y), pr.trans(B.nat(), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r)), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), r)), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), y), B.app(B.const(fg.d_wcnt_sub_lt), B.fst(C), B.succ(B.succ(B.succ(s3))), p, bi0, r, hr_lt_p), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), u)), pr.add(B.nat_lit(2), r), y, pr.sym(B.nat(), y, pr.add(B.nat_lit(2), r), hy_eq_2r))))), B.snd(B.snd(hin))),
                                                ),
                                            )
                                        )(B.app(B.const(ge.d_lt_b_sound), r, p, hlt), pr.trans(B.nat(), y1, y, pr.add(B.nat_lit(2), r), B.app(B.const(fg.d_remap_fst_lt), wp, cw_b, F, y, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, wp)), pr.add(B.nat_lit(2), r), y, pr.sym(B.nat(), y, pr.add(B.nat_lit(2), r), hy_eq_2r), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(r), p, pr.nat_le_const(2, 2), B.app(B.const(ge.d_lt_b_sound), r, p, hlt)))), hy_eq_2r)),
                                    )
                                )(
                                    B.app(B.const(pr.nat_le_pred_both_d), B.succ(r), B.succ(n1), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(r)), B.succ(B.succ(n1)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, pr.add(B.nat_lit(2), B.succ(n1)))), y, pr.add(B.nat_lit(2), r), hy_eq_2r, B.fst(hin)))),
                                    B.lam("heq", B.idf(B.nat(), r, p), lambda heq: B.app(hnep, pr.trans(B.nat(), y, pr.add(B.nat_lit(2), r), wp, hy_eq_2r, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), r, p, heq)))),
                                    B.app(B.const(ut.d_reads_b_false_of_nr), B.app(B.fst(C), B.zero()), y, pr.or_elim(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), wp)), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), y)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), y))), B.lam("hl", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), lambda hl: pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), y)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), y)), B.lam("h", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), y), lambda h: B.app(hnep, pr.trans(B.nat(), y, B.fst(B.snd(B.app(B.fst(C), B.zero()))), wp, pr.sym(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), y, h), B.fst(hl)))), B.lam("h", B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), y), lambda h: B.app(B.fst(B.snd(hin)), pr.trans(B.nat(), y, B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q), pr.sym(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), y, h), B.snd(hl)))))), B.lam("hr", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), wp)), lambda hr: pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), y)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), y)), B.lam("h", B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), y), lambda h: B.app(B.fst(B.snd(hin)), pr.trans(B.nat(), y, B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q), pr.sym(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), y, h), B.fst(hr)))), B.lam("h", B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), y), lambda h: B.app(hnep, pr.trans(B.nat(), y, B.snd(B.snd(B.app(B.fst(C), B.zero()))), wp, pr.sym(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), y, h), B.snd(hr)))))), hg0_w)),
                                )
                            )(
                                pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0),
                                B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)),
                                B.fst(B.fst(hh)), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))),
                                B.fst(B.fst(B.snd(hh))), B.snd(B.fst(B.snd(hh))), B.snd(B.snd(hh)),
                                and_f(pr.nat_lt(B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y))), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y))), T))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_y_to_c1_gate = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("y", B.nat())],
                lambda n1, p, bi0, y: B.arrow(
                    and_f(pr.nat_lt(p, B.succ(n1)), pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y)),
                    pr.nat_le(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y))),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("y", B.nat())],
                lambda n1, p, bi0, y: B.lam(
                    "hh", and_f(pr.nat_lt(p, B.succ(n1)), pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y)),
                    lambda hh: (
                        lambda wp, cw_b, y1, hp, hgate: (
                            lambda hy_eq: (
                                lambda hpy_ge_2n1: pr.transport(
                                    B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(B.nat_lit(2), u), y1)), n1, pr.add(n1, B.zero()),
                                    pr.sym(B.nat(), pr.add(n1, B.zero()), n1, B.app(B.const(rw.d_add_zero_r), n1)),
                                    pr.transport(
                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(B.nat_lit(2), n1), u)), pr.pred(y), y1,
                                        pr.sym(B.nat(), y1, pr.pred(y), pr.trans(B.nat(), y1, B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, B.succ(pr.pred(y)))), pr.pred(y), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, u))), y, B.succ(pr.pred(y)), pr.sym(B.nat(), B.succ(pr.pred(y)), y, hy_eq)), B.app(B.const(fg.d_remap_fst_succ_ge), wp, cw_b, F, pr.pred(y), B.app(B.const(pr.nat_le_trans_d), wp, pr.add(B.nat_lit(2), n1), pr.pred(y), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), p, n1, pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp)), hpy_ge_2n1)))),
                                        hpy_ge_2n1,
                                    ),
                                )
                            )(B.app(B.const(pr.nat_le_pred_both_d), pr.add(B.nat_lit(2), n1), pr.pred(y), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.succ(pr.add(B.nat_lit(2), n1)), u)), y, B.succ(pr.pred(y)), pr.sym(B.nat(), B.succ(pr.pred(y)), y, hy_eq), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, y)), pr.add(B.nat_lit(2), B.succ(n1)), B.succ(pr.add(B.nat_lit(2), n1)), B.app(B.const(rw.d_add_succ_r), B.nat_lit(2), n1), hgate))))
                        )(B.app(B.const(rw.d_succ_pred_of_pos), y, B.app(B.const(pr.nat_le_trans_d), B.nat_lit(1), pr.add(B.nat_lit(2), B.succ(n1)), y, B.pair(pr.nat_le(B.nat_lit(1), pr.add(B.nat_lit(2), B.succ(n1))), B.succ(B.succ(n1)), B.refl_f(B.nat(), pr.add(B.nat_lit(2), B.succ(n1)))), hgate)))
                    )(pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)), B.fst(hh), B.snd(hh)),
                ),
            ),
        )
        d_b5d3_y_to_c1_fo1 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, c0_1, p, bi0: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            and_f(
                                and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))),
                                pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), B.nat_lit(1)),
                            ),
                            pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, c0_1, p, bi0: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", and_f(and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))), pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), B.nat_lit(1))),
                            lambda hh: pr.transport(
                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.nat_lit(1))),
                                fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))),
                                fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))),
                                pr.sym(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: fg.wcnt(gs, B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1))))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.snd(B.fst(hh))), B.app(B.const(fg.d_wcnt_sub_ge), B.fst(C), B.succ(B.succ(B.succ(s3))), p, bi0, pr.add(n1, B.succ(c0_1)), B.app(B.const(pr.nat_le_trans_d), p, n1, pr.add(n1, B.succ(c0_1)), B.app(B.const(pr.nat_le_pred_both_d), p, n1, B.fst(B.fst(hh))), B.pair(pr.nat_le(n1, pr.add(n1, B.succ(c0_1))), B.succ(c0_1), B.refl_f(B.nat(), pr.add(n1, B.succ(c0_1)))))))),
                                B.snd(hh),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Lifted tail disjunct types for `c1_y1_case_ty` (`V_DEF_LAZY` -> ZERO `rw.d_remap_w` duplication!)
        d_c1_y1_r3_ty = sb.add_import_def(
            B.pis([("n1", B.nat()), ("s3", B.nat()), ("y1", B.nat())], lambda n1, s3, y1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.sort_f(0))),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("y1", B.nat())],
                lambda n1, s3, y1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: or_f(
                        pr.nat_le(B.succ(pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), y1),
                        and_f(pr.nat_lt(y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))),
                    ),
                ),
            ),
        )
        c1_y1_r3_ty = lambda n1, s3, y1, C1: B.app(B.const(d_c1_y1_r3_ty), n1, s3, y1, C1)
        d_c1_y1_r2_ty = sb.add_import_def(
            B.pis([("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y1", B.nat())], lambda n1, s3, c0_1, y1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.sort_f(0))),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, y1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: or_f(pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), c1_y1_r3_ty(n1, s3, y1, C1)),
                ),
            ),
        )
        c1_y1_r2_ty = lambda n1, s3, c0_1, y1, C1: B.app(B.const(d_c1_y1_r2_ty), n1, s3, c0_1, y1, C1)
        d_c1_y1_r1_ty = sb.add_import_def(
            B.pis([("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y1", B.nat())], lambda n1, s3, c0_1, y1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.sort_f(0))),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, y1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: or_f(B.idf(B.nat(), y1, pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), c1_y1_r2_ty(n1, s3, c0_1, y1, C1)),
                ),
            ),
        )
        c1_y1_r1_ty = lambda n1, s3, c0_1, y1, C1: B.app(B.const(d_c1_y1_r1_ty), n1, s3, c0_1, y1, C1)
        d_b5d3_y_to_c1_tail_h2 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("y", B.nat())],
                lambda n1, s3, c0_1, p, q, bi0, y: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            and_f(
                                and_f(and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))), and_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), p))))),
                                and_f(
                                    or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))),
                                    or_f(pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T)))),
                                ),
                            ),
                            c1_y1_case_ty(n1, s3, c0_1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)), C1),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("y", B.nat())],
                lambda n1, s3, c0_1, p, q, bi0, y: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", and_f(and_f(and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))), and_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), p))))), and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))), or_f(pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T)))))),
                            lambda hh: (
                                lambda wp, tw0, y1, hp, hfst, hy_ge2, hnep, hg0_w: (
                                    lambda res_ty, r1_ty, r2_ty, r3_ty: pr.or_elim(
                                        pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y),
                                        and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))),
                                        res_ty,
                                        B.lam(
                                            "hgate", pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y),
                                            lambda hgate: (
                                                lambda htw0_le_y1: pr.or_elim(
                                                    B.idf(B.nat(), y1, tw0), not_f(B.idf(B.nat(), y1, tw0)), res_ty,
                                                    B.lam("heq0", B.idf(B.nat(), y1, tw0), lambda heq0: inr_f(pr.nat_lt(y1, B.nat_lit(2)), r1_ty, inl_f(B.idf(B.nat(), y1, tw0), r2_ty, heq0))),
                                                    B.lam("hne0", not_f(B.idf(B.nat(), y1, tw0)), lambda hne0: inr_f(pr.nat_lt(y1, B.nat_lit(2)), r1_ty, inr_f(B.idf(B.nat(), y1, tw0), r2_ty, inr_f(pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), r3_ty, inl_f(pr.nat_le(B.succ(tw0), y1), and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))), B.app(B.const(e3.d_lt_of_le_ne), tw0, y1, htw0_le_y1, B.lam("h", B.idf(B.nat(), tw0, y1), lambda h: B.app(hne0, pr.sym(B.nat(), tw0, y1, h))))))))),
                                                    B.app(B.const(pr.nat_eq_dec_d), y1, tw0),
                                                )
                                            )(B.app(B.const(d_b5d3_y_to_c1_gate), n1, p, bi0, y, pair_f(pr.nat_lt(p, B.succ(n1)), pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y), hp, hgate))),
                                        ),
                                        B.lam(
                                            "hin", and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))),
                                            lambda hin: inr_f(
                                                pr.nat_lt(y1, B.nat_lit(2)), r1_ty,
                                                inr_f(
                                                    B.idf(B.nat(), y1, tw0), r2_ty,
                                                    inr_f(
                                                        pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), r3_ty,
                                                        inr_f(
                                                            pr.nat_le(B.succ(tw0), y1),
                                                            and_f(pr.nat_lt(y1, tw0), and_f(B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), y1), F), B.idf(B.bool_t(), fg.has_fo2(B.fst(C1), B.succ(B.succ(B.succ(s3))), y1), T))),
                                                            B.app(
                                                                B.const(d_b5d3_y_to_c1_in), n1, s3, p, q, bi0, y, pr.pred(pr.pred(y)), C, C1,
                                                                pair_f(
                                                                    and_f(pr.nat_lt(p, B.succ(n1)), and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.pred(pr.pred(y)))))),
                                                                    and_f(and_f(not_f(B.idf(B.nat(), y, wp)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), wp)))), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T)))),
                                                                    pair_f(pr.nat_lt(p, B.succ(n1)), and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.pred(pr.pred(y))))), hp, pair_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.pred(pr.pred(y)))), hfst, B.app(B.const(self.d_ge2_to_add2), y, hy_ge2))),
                                                                    pair_f(and_f(not_f(B.idf(B.nat(), y, wp)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), wp)))), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))), pair_f(not_f(B.idf(B.nat(), y, wp)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), wp))), hnep, hg0_w), hin),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        B.snd(B.snd(hh)),
                                    )
                                )(c1_y1_case_ty(n1, s3, c0_1, y1, C1), c1_y1_r1_ty(n1, s3, c0_1, y1, C1), c1_y1_r2_ty(n1, s3, c0_1, y1, C1), c1_y1_r3_ty(n1, s3, y1, C1))
                            )(
                                pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), pr.add(n1, B.zero())),
                                B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)),
                                B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.fst(B.snd(hh)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_y_to_c1_tail = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("y", B.nat())],
                lambda n1, s3, c0_1, p, q, bi0, y: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            and_f(
                                and_f(and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))), and_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), p))))),
                                and_f(
                                    or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))),
                                    c_y_case_ty(n1, s3, c0_1, p, q, y, C),
                                ),
                            ),
                            c1_y1_case_ty(n1, s3, c0_1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)), C1),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("y", B.nat())],
                lambda n1, s3, c0_1, p, q, bi0, y: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", and_f(and_f(and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))), and_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), p))))), and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))), c_y_case_ty(n1, s3, c0_1, p, q, y, C))),
                            lambda hh: (
                                lambda tw0, y1: pr.or_elim(
                                    pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), B.nat_lit(1)),
                                    or_f(pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T)))),
                                    c1_y1_case_ty(n1, s3, c0_1, y1, C1),
                                    B.lam("hfo1", pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), B.nat_lit(1)), lambda hfo1: inr_f(pr.nat_lt(y1, B.nat_lit(2)), c1_y1_r1_ty(n1, s3, c0_1, y1, C1), inr_f(B.idf(B.nat(), y1, tw0), c1_y1_r2_ty(n1, s3, c0_1, y1, C1), inl_f(pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(c0_1)))), B.nat_lit(1)), c1_y1_r3_ty(n1, s3, y1, C1), B.app(B.const(d_b5d3_y_to_c1_fo1), n1, s3, c0_1, p, bi0, C, C1, pair_f(and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))), pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), B.nat_lit(1)), B.fst(B.fst(hh)), hfo1)))))),
                                    B.lam("h2", or_f(pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T)))), lambda h2: B.app(B.const(d_b5d3_y_to_c1_tail_h2), n1, s3, c0_1, p, q, bi0, y, C, C1, pair_f(and_f(and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))), and_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), p))))), and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))), or_f(pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))))), B.fst(hh), pair_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))), or_f(pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T)))), B.fst(B.snd(hh)), h2)))),
                                    B.snd(B.snd(hh)),
                                )
                            )(pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y))),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_y_to_c1 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("y", B.nat())],
                lambda n1, s3, c0_1, p, q, bi0, y: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            and_f(
                                and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))),
                                and_f(
                                    or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))),
                                    c_y_case_ty(n1, s3, c0_1, p, q, y, C),
                                ),
                            ),
                            c1_y1_case_ty(n1, s3, c0_1, B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)), C1),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("y", B.nat())],
                lambda n1, s3, c0_1, p, q, bi0, y: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", and_f(and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))), and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))), c_y_case_ty(n1, s3, c0_1, p, q, y, C))),
                            lambda hh: (
                                lambda wp, cw_b, y1, hcw_b: (
                                    lambda res_ty, r1_ty: pr.bool_cases_eq(
                                        ge.lt_b(y, B.nat_lit(2)), res_ty,
                                        lambda hy_ge2: pr.or_elim(
                                            B.idf(B.nat(), y, wp), not_f(B.idf(B.nat(), y, wp)), res_ty,
                                            B.lam("heqp", B.idf(B.nat(), y, wp), lambda heqp: inl_f(pr.nat_lt(y1, B.nat_lit(2)), r1_ty, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.nat_lit(2))), cw_b, y1, pr.sym(B.nat(), y1, cw_b, pr.trans(B.nat(), y1, B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, wp)), cw_b, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, u))), y, wp, heqp), B.app(B.const(ut.d_remap_fst_eq), wp, cw_b, F))), hcw_b))),
                                            B.lam("hnep", not_f(B.idf(B.nat(), y, wp)), lambda hnep: B.app(B.const(d_b5d3_y_to_c1_tail), n1, s3, c0_1, p, q, bi0, y, C, C1, pair_f(and_f(and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))), and_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, wp)))), and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), wp))), c_y_case_ty(n1, s3, c0_1, p, q, y, C)), pair_f(and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))), and_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, wp))), B.fst(hh), pair_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, wp)), B.app(B.const(ge.d_lt_b_false_le), y, B.nat_lit(2), hy_ge2), hnep)), B.snd(hh)))),
                                            B.app(B.const(pr.nat_eq_dec_d), y, wp),
                                        ),
                                        lambda hy_lt2: inl_f(pr.nat_lt(y1, B.nat_lit(2)), r1_ty, B.app(B.const(d_lt2_remap_lt2), wp, cw_b, F, y, pair_f(pr.nat_lt(y, B.nat_lit(2)), pr.nat_le(B.nat_lit(2), wp), B.app(B.const(ge.d_lt_b_sound), y, B.nat_lit(2), hy_lt2), B.pair(pr.nat_le(B.nat_lit(2), wp), p, B.refl_f(B.nat(), wp))))),
                                    )
                                )(c1_y1_case_ty(n1, s3, c0_1, y1, C1), c1_y1_r1_ty(n1, s3, c0_1, y1, C1))
                            )(
                                pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0),
                                B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)),
                                B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(bool_if(B.nat(), B.zero(), B.nat_lit(1), bv), B.nat_lit(2))), pr.nat_le_const(1, 2), pr.nat_le_const(2, 2), bi0),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_b5d3_hh_ty = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))), B.sort_f(0)),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: and_f(
                        and_f(
                            and_f(and_f(pr.nat_lt(p, B.succ(n1)), and_f(pr.nat_lt(q, B.succ(n1)), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), not_f(B.idf(B.nat(), c0_1, k1_1)))),
                            and_f(
                                and_f(
                                    or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))),
                                    B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), cg0))),
                                ),
                                and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), p)), T), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2))),
                            ),
                        ),
                        and_f(
                            and_f(
                                and_f(
                                    or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))),
                                    and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))), c_y_case_ty(n1, s3, c0_1, p, q, y, C)),
                                ),
                                and_f(fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), B.nat_lit(1))),
                            ),
                            and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C), cc.computes(B.succ(n1), B.succ(B.succ(B.succ(s3))), C, f))),
                        ),
                    ),
                ),
            ),
        )
        b5d3_hh_ty = lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C: B.app(B.const(self.d_b5d3_hh_ty), d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C)
        self.b5d3_hh_ty = b5d3_hh_ty
        # Helper for `p < q` case of `d_b5d3_sub_q1` (zero `rw.d_gt_imp_pos_and_le_pred` duplication)
        d_b5d3_sub_q1_gt = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, p, q, bi0: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            and_f(
                                and_f(pr.nat_lt(q, B.succ(n1)), and_f(pr.nat_le(B.nat_lit(1), q), pr.nat_le(p, pr.pred(q)))),
                                and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)))),
                            ),
                            B.sigma("q1", B.nat(), lambda q1: and_f(pr.nat_lt(q1, n1), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, p, q, bi0: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", and_f(and_f(pr.nat_lt(q, B.succ(n1)), and_f(pr.nat_le(B.nat_lit(1), q), pr.nat_le(p, pr.pred(q)))), and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q))))),
                            lambda hh: (
                                lambda q1, hq_eq, hp_le_q1, hfst, hwcnt_q, hr0q, res_ty: B.pair(
                                    res_ty, q1,
                                    pair_f(
                                        pr.nat_lt(q1, n1),
                                        and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))),
                                        B.app(B.const(pr.nat_le_pred_both_d), B.succ(q1), n1, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(n1))), q, B.succ(q1), pr.sym(B.nat(), B.succ(q1), q, hq_eq), B.fst(B.fst(hh)))),
                                        pair_f(
                                            B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)),
                                            fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1)),
                                            pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2), pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: fg.wcnt(gs, B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst), pr.trans(B.nat(), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), B.succ(q1))), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.app(B.const(fg.d_wcnt_sub_ge), B.fst(C), B.succ(B.succ(B.succ(s3))), p, bi0, q1, hp_le_q1), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), u))), B.succ(q1), q, hq_eq))), hwcnt_q),
                                            B.app(B.const(fg.d_reads_b_sound), B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1), pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1)), fg.reads_b(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)), T, pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1)), fg.reads_b(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.zero()), pr.add(B.nat_lit(2), q1)), fg.reads_b(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)), pr.cong(rw.gates_ty, B.bool_t(), B.lam("gs", rw.gates_ty, lambda gs: fg.reads_b(B.app(gs, B.zero()), pr.add(B.nat_lit(2), q1))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst), pr.trans(B.bool_t(), fg.reads_b(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.zero()), pr.add(B.nat_lit(2), q1)), fg.reads_b(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), B.succ(q1))), fg.reads_b(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)), B.app(B.const(fg.d_sub_reads_ge), B.fst(C), p, bi0, q1, B.zero(), hp_le_q1), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: fg.reads_b(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), u))), B.succ(q1), q, hq_eq))), B.app(B.const(fg.d_reads_b_true), B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q), hr0q))),
                                        ),
                                    ),
                                )
                            )(
                                pr.pred(q), B.app(B.const(rw.d_succ_pred_of_pos), q, B.fst(B.snd(B.fst(hh)))), B.snd(B.snd(B.fst(hh))),
                                B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh))),
                                B.sigma("q1", B.nat(), lambda q1: and_f(pr.nat_lt(q1, n1), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Shared extractor: `q` (`!= p`) -> `Σ q1, q1 < n1 /\ wcnt(C1, 2+q1) = 2 /\ reads_w(C1[0], 2+q1)`!
        d_b5d3_sub_q1 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, p, q, bi0: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            and_f(
                                and_f(pr.nat_lt(p, B.succ(n1)), and_f(pr.nat_lt(q, B.succ(n1)), not_f(B.idf(B.nat(), p, q)))),
                                and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)))),
                            ),
                            B.sigma("q1", B.nat(), lambda q1: and_f(pr.nat_lt(q1, n1), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, p, q, bi0: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", and_f(and_f(pr.nat_lt(p, B.succ(n1)), and_f(pr.nat_lt(q, B.succ(n1)), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q))))),
                            lambda hh: (
                                lambda hp, hq, hpneq, hfst, hwcnt_q, hr0q, res_ty: pr.bool_cases_eq(
                                    ge.lt_b(q, p), res_ty,
                                    lambda hlf: B.app(
                                        B.const(d_b5d3_sub_q1_gt), n1, s3, p, q, bi0, C, C1,
                                        pair_f(
                                            and_f(pr.nat_lt(q, B.succ(n1)), and_f(pr.nat_le(B.nat_lit(1), q), pr.nat_le(p, pr.pred(q)))),
                                            and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)))),
                                            pair_f(pr.nat_lt(q, B.succ(n1)), and_f(pr.nat_le(B.nat_lit(1), q), pr.nat_le(p, pr.pred(q))), hq, B.app(B.const(rw.d_gt_imp_pos_and_le_pred), p, q, B.app(B.const(ge.d_lt_b_false_le), q, p, hlf), B.app(B.const(rw.d_eq_b_false_of_ne), q, p, B.lam("heq", B.idf(B.nat(), q, p), lambda heq: B.app(hpneq, pr.sym(B.nat(), q, p, heq)))))),
                                            B.snd(hh),
                                        ),
                                    ),
                                    lambda hlt: (
                                        lambda hq_lt_p: B.pair(
                                            res_ty, q,
                                            pair_f(
                                                pr.nat_lt(q, n1),
                                                and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q))),
                                                B.app(B.const(pr.nat_le_trans_d), B.succ(q), p, n1, hq_lt_p, B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp)),
                                                pair_f(
                                                    B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)),
                                                    fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q)),
                                                    pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2), pr.trans(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: fg.wcnt(gs, B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst), B.app(B.const(fg.d_wcnt_sub_lt), B.fst(C), B.succ(B.succ(B.succ(s3))), p, bi0, q, hq_lt_p)), hwcnt_q),
                                                    B.app(B.const(fg.d_reads_b_sound), B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q), pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q)), fg.reads_b(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)), T, pr.trans(B.bool_t(), fg.reads_b(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q)), fg.reads_b(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.zero()), pr.add(B.nat_lit(2), q)), fg.reads_b(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)), pr.cong(rw.gates_ty, B.bool_t(), B.lam("gs", rw.gates_ty, lambda gs: fg.reads_b(B.app(gs, B.zero()), pr.add(B.nat_lit(2), q))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst), B.app(B.const(fg.d_sub_reads_lt), B.fst(C), p, bi0, q, B.zero(), hq_lt_p)), B.app(B.const(fg.d_reads_b_true), B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q), hr0q))),
                                                ),
                                            ),
                                        )
                                    )(B.app(B.const(ge.d_lt_b_sound), q, p, hlt)),
                                )
                            )(
                                B.fst(B.fst(hh)), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))),
                                B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh))),
                                B.sigma("q1", B.nat(), lambda q1: and_f(pr.nat_lt(q1, n1), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Lifted Sigma/bundle types for `d_b5d3_sub_finish` / `d_b5d3_sub_body` (`V_DEF_LAZY` -> O(1) conv!)
        d_sub_q1_sig_ty = sb.add_import_def(
            B.pis([("n1", B.nat()), ("s3", B.nat())], lambda n1, s3: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.sort_f(0))),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat())],
                lambda n1, s3: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.sigma("q1", B.nat(), lambda q1: and_f(pr.nat_lt(q1, n1), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))))),
                ),
            ),
        )
        sub_q1_sig_ty = lambda n1, s3, C1: B.app(B.const(d_sub_q1_sig_ty), n1, s3, C1)
        d_sub_k1deg_sig_ty = sb.add_import_def(
            B.pis([("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat())], lambda n1, s3, k1_1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.sort_f(0))),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat())],
                lambda n1, s3, k1_1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.sigma(
                        "rw_k1", B.nat(),
                        lambda rw_k1: B.sigma(
                            "rn_k1", B.bool_t(),
                            lambda rn_k1: and_f(
                                and_f(pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.succ(k1_1)), rw_k1))),
                                B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), rw_k1, rn_k1))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        sub_k1deg_sig_ty = lambda n1, s3, k1_1, C1: B.app(B.const(d_sub_k1deg_sig_ty), n1, s3, k1_1, C1)
        d_sub_h1_ty = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))), B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.sort_f(0))),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: and_f(b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C), and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, B.fst(B.snd(C))))), cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1)))),
                    ),
                ),
            ),
        )
        sub_h1_ty = lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, C1: B.app(B.const(d_sub_h1_ty), d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, C1)
        d_sub_h2_ty = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t())],
                lambda n1, s3, k1_1, q1, rw_k1, rn_k1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.sort_f(0)),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t())],
                lambda n1, s3, k1_1, q1, rw_k1, rn_k1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: and_f(
                        and_f(pr.nat_lt(q1, n1), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1)))),
                        and_f(
                            and_f(pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.succ(k1_1)), rw_k1))),
                            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), rw_k1, rn_k1))),
                        ),
                    ),
                ),
            ),
        )
        sub_h2_ty = lambda n1, s3, k1_1, q1, rw_k1, rn_k1, C1: B.app(B.const(d_sub_h2_ty), n1, s3, k1_1, q1, rw_k1, rn_k1, C1)
        d_c1_c0_wires_ty = sb.add_import_def(
            B.pis([("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y1", B.nat())], lambda n1, s3, c0_1, y1: B.arrow(cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))), B.sort_f(0))),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, y1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: or_f(
                        and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1)),
                        and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))),
                    ),
                ),
            ),
        )
        c1_c0_wires_ty = lambda n1, s3, c0_1, y1, C1: B.app(B.const(d_c1_c0_wires_ty), n1, s3, c0_1, y1, C1)
        d_b5d3_sub_mk_hF_eq = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, p, bi0: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            pr.nat_lt(p, B.succ(n1)),
                            B.arrow(
                                B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                B.arrow(
                                    B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), p)), T),
                                    B.idf(B.nat(), pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1)), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, p, bi0: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hp", pr.nat_lt(p, B.succ(n1)),
                            lambda hp: B.lam(
                                "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                lambda hfst: B.lam(
                                    "hfo2", B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), p)), T),
                                    lambda hfo2: pr.trans(
                                        B.nat(),
                                        pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1)),
                                        pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), p)))),
                                        fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C)),
                                        pr.trans(
                                            B.nat(),
                                            pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1)),
                                            pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), B.nat_lit(1)),
                                            pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), bool_if(B.nat(), B.zero(), B.nat_lit(1), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), p)))),
                                            pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), gs), B.nat_lit(1))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst),
                                            pr.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), bool_if(B.nat(), B.zero(), B.nat_lit(1), c))), T, fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), p)), pr.sym(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), p)), T, hfo2)),
                                        ),
                                        B.app(B.const(fg.d_fge2_sub_eq), n1, B.succ(B.succ(B.succ(s3))), B.fst(C), p, bi0, hp),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_sub_mk_c1_c0w_go = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("y", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, p, bi0, y, y1: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)), y1),
                            B.arrow(
                                pr.nat_lt(p, B.succ(n1)),
                                B.arrow(
                                    B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                    B.arrow(
                                        or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))),
                                        c1_c0_wires_ty(n1, s3, c0_1, y1, C1),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("y", B.nat()), ("y1", B.nat())],
                lambda n1, s3, c0_1, p, bi0, y, y1: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hy1", B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)), y1),
                            lambda hy1: B.lam(
                                "hp", pr.nat_lt(p, B.succ(n1)),
                                lambda hp: B.lam(
                                    "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                    lambda hfst: B.lam(
                                        "hc0w", or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))),
                                        lambda hc0w: (
                                            lambda wp, cw_b, hg1_eq, hrm_g0: pr.or_elim(
                                                and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)),
                                                and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))),
                                                c1_c0_wires_ty(n1, s3, c0_1, y1, C1),
                                                B.lam("hl", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), lambda hl: inl_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))), pair_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), pr.trans(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))))), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.fst(B.snd(g))), B.app(B.fst(C1), B.succ(c0_1)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.succ(c0_1)), hg1_eq), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))))), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, u))), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.fst(hl)), hrm_g0)), pr.trans(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))))), y1, pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.snd(B.snd(g))), B.app(B.fst(C1), B.succ(c0_1)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.succ(c0_1)), hg1_eq), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))))), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, y)), y1, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, u))), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y, B.snd(hl)), hy1))))),
                                                B.lam("hr", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))), lambda hr: inr_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero())))), pair_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), y1), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), pr.trans(B.nat(), B.fst(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))))), y1, pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.fst(B.snd(g))), B.app(B.fst(C1), B.succ(c0_1)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.succ(c0_1)), hg1_eq), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))))), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, y)), y1, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, u))), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y, B.fst(hr)), hy1)), pr.trans(B.nat(), B.snd(B.snd(B.app(B.fst(C1), B.succ(c0_1)))), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))))), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.cong(cc.gate_ty, B.nat(), B.lam("g", cc.gate_ty, lambda g: B.snd(B.snd(g))), B.app(B.fst(C1), B.succ(c0_1)), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.succ(c0_1)), hg1_eq), pr.trans(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))))), B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))), pr.add(B.nat_lit(2), pr.add(n1, B.zero())), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.fst(B.app(B.const(rw.d_remap_w), wp, cw_b, F, u))), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.snd(hr)), hrm_g0))))),
                                                hc0w,
                                            )
                                        )(
                                            pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0),
                                            pr.cong(rw.gates_ty, cc.gate_ty, B.lam("gs", rw.gates_ty, lambda gs: B.app(gs, B.succ(c0_1))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst),
                                            B.app(B.const(fg.d_remap_fst_succ_ge), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, pr.add(B.nat_lit(2), pr.add(n1, B.zero())), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), p, pr.add(n1, B.zero()), pr.nat_le_const(2, 2), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(p, u)), n1, pr.add(n1, B.zero()), pr.sym(B.nat(), pr.add(n1, B.zero()), n1, B.app(B.const(rw.d_add_zero_r), n1)), B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp)))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_sub_mk_hy1_ne = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("k1_1", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("y", B.nat())],
                lambda n1, k1_1, p, bi0, y: B.arrow(
                    pr.nat_lt(p, B.succ(n1)),
                    B.arrow(
                        not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))),
                        not_f(B.idf(B.nat(), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("k1_1", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("y", B.nat())],
                lambda n1, k1_1, p, bi0, y: B.lam(
                    "hp", pr.nat_lt(p, B.succ(n1)),
                    lambda hp: B.lam(
                        "hy_ne", not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))),
                        lambda hy_ne: (
                            lambda wp, cw_b: B.app(
                                B.const(self.d_remap_ne_ge), wp, cw_b, F, y, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))),
                                pair_f(
                                    pr.nat_le(wp, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))),
                                    and_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), cw_b)), not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))))),
                                    B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), p, pr.add(n1, B.succ(k1_1)), pr.nat_le_const(2, 2), B.app(B.const(pr.nat_le_trans_d), p, n1, pr.add(n1, B.succ(k1_1)), B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp), B.pair(pr.nat_le(n1, pr.add(n1, B.succ(k1_1))), B.succ(k1_1), B.refl_f(B.nat(), pr.add(n1, B.succ(k1_1)))))),
                                    pair_f(not_f(B.idf(B.nat(), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), cw_b)), not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))), B.app(B.const(fg.d_add2_ne_cw), pr.add(n1, B.succ(k1_1)), bi0), hy_ne),
                                ),
                            )
                        )(pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0)),
                    ),
                ),
            ),
        )
        d_b5d3_sub_mk_hwcnt_k1 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat()), ("p", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, k1_1, p, bi0: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            pr.nat_lt(p, B.succ(n1)),
                            B.arrow(
                                B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                B.arrow(
                                    pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), B.nat_lit(1)),
                                    pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.nat_lit(1)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("k1_1", B.nat()), ("p", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, k1_1, p, bi0: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hp", pr.nat_lt(p, B.succ(n1)),
                            lambda hp: B.lam(
                                "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                lambda hfst: B.lam(
                                    "hwc", pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), B.nat_lit(1)),
                                    lambda hwc: pr.transport(
                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.nat_lit(1))),
                                        fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))),
                                        fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))),
                                        pr.sym(
                                            B.nat(),
                                            fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))),
                                            fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))),
                                            pr.trans(
                                                B.nat(),
                                                fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))),
                                                fg.wcnt(B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))),
                                                fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))),
                                                pr.cong(rw.gates_ty, B.nat(), B.lam("gs", rw.gates_ty, lambda gs: fg.wcnt(gs, B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst),
                                                B.app(B.const(fg.d_wcnt_sub_ge), B.fst(C), B.succ(B.succ(B.succ(s3))), p, bi0, pr.add(n1, B.succ(k1_1)), B.app(B.const(pr.nat_le_trans_d), p, n1, pr.add(n1, B.succ(k1_1)), B.app(B.const(pr.nat_le_pred_both_d), p, n1, hp), B.pair(pr.nat_le(n1, pr.add(n1, B.succ(k1_1))), B.succ(k1_1), B.refl_f(B.nat(), pr.add(n1, B.succ(k1_1)))))),
                                            ),
                                        ),
                                        hwc,
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_sub_mk_heval_g0 = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t())],
                lambda n1, s3, p, bi0, cg0: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            pr.nat_lt(p, B.succ(n1)),
                            B.arrow(
                                B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), cg0))),
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), bool_if(B.nat(), B.zero(), B.nat_lit(1), cg0), F))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t())],
                lambda n1, s3, p, bi0, cg0: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hp", pr.nat_lt(p, B.succ(n1)),
                            lambda hp: B.lam(
                                "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                lambda hfst: B.lam(
                                    "hfix", B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), cg0))),
                                    lambda hfix: B.app(
                                        B.const(e3.d_sub_eval_gate_const), n1, B.succ(B.succ(B.succ(s3))), B.zero(), p, bi0, cg0, C, B.fst(C1),
                                        pair_f(and_f(pr.nat_lt(p, B.succ(n1)), pr.nat_lt(B.zero(), B.succ(B.succ(B.succ(s3))))), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), pair_f(pr.nat_lt(p, B.succ(n1)), pr.nat_lt(B.zero(), B.succ(B.succ(B.succ(s3)))), hp, B.pair(pr.nat_lt(B.zero(), B.succ(B.succ(B.succ(s3)))), B.succ(B.succ(s3)), B.refl_f(B.nat(), B.succ(B.succ(B.succ(s3)))))), hfst),
                                        B.lam("x", cc.assign_ty, lambda x: B.app(hfix, B.app(B.const(rw.d_insert_bit), x, p, bi0), B.app(B.const(e3.d_insert_bit_eq), x, p, bi0))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Pure-BVAR packer for `b5d3_del1_hh` (`cw0, y1, f1` are pure BVARs -> ZERO `d_remap_w` / `restrict_fn` duplication!)
        d_b5d3_sub_pack_del1 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.arrow(
                        pr.nat_le(c0_1, B.succ(s3)),
                        B.arrow(
                            pr.nat_le(k1_1, B.succ(s3)),
                            B.arrow(
                                not_f(B.idf(B.nat(), c0_1, k1_1)),
                                B.arrow(
                                    pr.nat_lt(q1, n1),
                                    B.arrow(
                                        pr.nat_lt(cw0, B.nat_lit(2)),
                                        B.arrow(
                                            and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))),
                                            B.arrow(
                                                c1_c0_wires_ty(n1, s3, c0_1, y1, C1),
                                                B.arrow(
                                                    not_f(B.idf(B.nat(), y1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))),
                                                    B.arrow(
                                                        c1_y1_case_ty(n1, s3, c0_1, y1, C1),
                                                        B.arrow(
                                                            and_f(pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.succ(k1_1)), rw_k1))),
                                                            B.arrow(
                                                                pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.nat_lit(1)),
                                                                B.arrow(
                                                                    hm.is_h2mixed(d, n1, f1),
                                                                    B.arrow(cc.computes(n1, B.succ(B.succ(B.succ(s3))), C1, f1), b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1)),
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
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("f1", cc.boolfn_ty)],
                lambda d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "hc0_le", pr.nat_le(c0_1, B.succ(s3)),
                        lambda hc0_le: B.lam(
                            "hk1_le", pr.nat_le(k1_1, B.succ(s3)),
                            lambda hk1_le: B.lam(
                                "hne_ck", not_f(B.idf(B.nat(), c0_1, k1_1)),
                                lambda hne_ck: B.lam(
                                    "hq1_lt", pr.nat_lt(q1, n1),
                                    lambda hq1_lt: B.lam(
                                        "hcw0_lt", pr.nat_lt(cw0, B.nat_lit(2)),
                                        lambda hcw0_lt: B.lam(
                                            "hq1_w", and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))),
                                            lambda hq1_w: B.lam(
                                                "hc1_c0w", c1_c0_wires_ty(n1, s3, c0_1, y1, C1),
                                                lambda hc1_c0w: B.lam(
                                                    "hy1_ne", not_f(B.idf(B.nat(), y1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))),
                                                    lambda hy1_ne: B.lam(
                                                        "hy1_cases", c1_y1_case_ty(n1, s3, c0_1, y1, C1),
                                                        lambda hy1_cases: B.lam(
                                                            "hrwk1_p", and_f(pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.succ(k1_1)), rw_k1))),
                                                            lambda hrwk1_p: B.lam(
                                                                "hwcnt_k1", pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.nat_lit(1)),
                                                                lambda hwcnt_k1: B.lam(
                                                                    "hh2m1", hm.is_h2mixed(d, n1, f1),
                                                                    lambda hh2m1: B.lam(
                                                                        "hcomp1", cc.computes(n1, B.succ(B.succ(B.succ(s3))), C1, f1),
                                                                        lambda hcomp1: pair_f(
                                                                            and_f(and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(pr.nat_lt(q1, n1), pr.nat_lt(cw0, B.nat_lit(2))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))), and_f(c1_c0_wires_ty(n1, s3, c0_1, y1, C1), and_f(not_f(B.idf(B.nat(), y1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))), c1_y1_case_ty(n1, s3, c0_1, y1, C1))))),
                                                                            and_f(and_f(and_f(pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.succ(k1_1)), rw_k1))), pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.nat_lit(1))), and_f(hm.is_h2mixed(d, n1, f1), cc.computes(n1, B.succ(B.succ(B.succ(s3))), C1, f1))),
                                                                            pair_f(
                                                                                and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(pr.nat_lt(q1, n1), pr.nat_lt(cw0, B.nat_lit(2))))),
                                                                                and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))), and_f(c1_c0_wires_ty(n1, s3, c0_1, y1, C1), and_f(not_f(B.idf(B.nat(), y1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))), c1_y1_case_ty(n1, s3, c0_1, y1, C1)))),
                                                                                pair_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(pr.nat_lt(q1, n1), pr.nat_lt(cw0, B.nat_lit(2)))), pair_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3)), hc0_le, hk1_le), pair_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(pr.nat_lt(q1, n1), pr.nat_lt(cw0, B.nat_lit(2))), hne_ck, pair_f(pr.nat_lt(q1, n1), pr.nat_lt(cw0, B.nat_lit(2)), hq1_lt, hcw0_lt))),
                                                                                pair_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1))), and_f(c1_c0_wires_ty(n1, s3, c0_1, y1, C1), and_f(not_f(B.idf(B.nat(), y1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))), c1_y1_case_ty(n1, s3, c0_1, y1, C1))), hq1_w, pair_f(c1_c0_wires_ty(n1, s3, c0_1, y1, C1), and_f(not_f(B.idf(B.nat(), y1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))), c1_y1_case_ty(n1, s3, c0_1, y1, C1)), hc1_c0w, pair_f(not_f(B.idf(B.nat(), y1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))))), c1_y1_case_ty(n1, s3, c0_1, y1, C1), hy1_ne, hy1_cases))),
                                                                            ),
                                                                            pair_f(and_f(and_f(pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.succ(k1_1)), rw_k1))), pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.nat_lit(1))), and_f(hm.is_h2mixed(d, n1, f1), cc.computes(n1, B.succ(B.succ(B.succ(s3))), C1, f1)), pair_f(and_f(pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.succ(k1_1)), rw_k1))), pr.nat_le(fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.nat_lit(1)), hrwk1_p, hwcnt_k1), pair_f(hm.is_h2mixed(d, n1, f1), cc.computes(n1, B.succ(B.succ(B.succ(s3))), C1, f1), hh2m1, hcomp1)),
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
                ),
            ),
        )
        d_b5d3_sub_finish_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1: B.pi(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.arrow(
                        ut.p_u2_gen(d, n1, A, D),
                        B.arrow(
                            cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1),
                            B.arrow(
                                b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                                B.arrow(
                                    B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))),
                                    B.arrow(
                                        B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), rw_k1, rn_k1))),
                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1))), D)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("q1", B.nat()), ("cw0", B.nat()), ("y1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t()), ("f1", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1: B.lam(
                    "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                    lambda C1: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "hu2_1", cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1),
                            lambda hu2_1: B.lam(
                                "hdel1", b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1),
                                lambda hdel1: B.lam(
                                    "heval_g0", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))),
                                    lambda heval_g0: B.lam(
                                        "heq_k1", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), rw_k1, rn_k1))),
                                        lambda heq_k1: B.app(
                                            B.const(d_b5d3_sub_go), d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1, C1, ihn,
                                            pair_f(cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1), b5d3_del1_hh(d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1), hu2_1, hdel1),
                                            pair_f(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(n1, B.zero()))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.zero()), cw0, F))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), rw_k1, rn_k1))), heval_g0, heq_k1),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Isolated flat finisher: ZERO inline `pair_f` trees, ZERO `d_remap_w` duplication!
        d_b5d3_sub_finish = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("q1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, q1, rw_k1, rn_k1, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                sub_h1_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, C1),
                                B.arrow(
                                    sub_h2_ty(n1, s3, k1_1, q1, rw_k1, rn_k1, C1),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("q1", B.nat()), ("rw_k1", B.nat()), ("rn_k1", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, q1, rw_k1, rn_k1, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "h1", sub_h1_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, C1),
                                lambda h1: B.lam(
                                    "h2", sub_h2_ty(n1, s3, k1_1, q1, rw_k1, rn_k1, C1),
                                    lambda h2: (
                                        lambda wp, cw0, y1, f1, hh, hfst, how1, hu2_1, hq1_lt, hq1_w, hrwk1_pair, heq_k1: (
                                            lambda hp, hc0_le, hk1_le, hne_ck, hfc: pr.transport(
                                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), u), D))),
                                                pr.add(fg.fge2(n1, B.succ(B.succ(B.succ(s3))), B.fst(C1)), B.nat_lit(1)),
                                                fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C)),
                                                B.app(B.const(d_b5d3_sub_mk_hF_eq), n1, s3, p, bi0, C, C1, hp, hfst, B.fst(B.snd(B.snd(B.fst(hh))))),
                                                B.app(
                                                    B.const(d_b5d3_sub_finish_go), d, n1, A, D, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, rn_k1, f1, C1, ihn, hu2_1,
                                                    B.app(
                                                        B.const(d_b5d3_sub_pack_del1), d, n1, s3, c0_1, k1_1, q1, cw0, y1, rw_k1, f1, C1,
                                                        hc0_le, hk1_le, hne_ck, hq1_lt,
                                                        B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: pr.nat_lt(bool_if(B.nat(), B.zero(), B.nat_lit(1), bv), B.nat_lit(2))), pr.nat_le_const(1, 2), pr.nat_le_const(2, 2), cg0),
                                                        hq1_w,
                                                        B.app(B.const(d_b5d3_sub_mk_c1_c0w_go), n1, s3, c0_1, p, bi0, y, y1, C, C1, B.refl_f(B.nat(), y1), hp, hfst, B.fst(B.fst(B.fst(B.snd(hh))))),
                                                        B.app(B.const(d_b5d3_sub_mk_hy1_ne), n1, k1_1, p, bi0, y, hp, B.fst(B.snd(B.fst(B.fst(B.snd(hh)))))),
                                                        B.app(B.const(d_b5d3_y_to_c1), n1, s3, c0_1, p, q, bi0, y, C, C1, pair_f(and_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0))), and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), wp))), c_y_case_ty(n1, s3, c0_1, p, q, y, C)), pair_f(pr.nat_lt(p, B.succ(n1)), B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), hp, hfst), pair_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), wp))), c_y_case_ty(n1, s3, c0_1, p, q, y, C), B.fst(B.fst(B.snd(B.fst(hh)))), B.snd(B.snd(B.fst(B.fst(B.snd(hh)))))))),
                                                        hrwk1_pair,
                                                        B.app(B.const(d_b5d3_sub_mk_hwcnt_k1), n1, s3, k1_1, p, bi0, C, C1, hp, hfst, B.snd(B.snd(B.fst(B.snd(hh))))),
                                                        B.app(B.snd(B.fst(hfc)), p, hp, bi0),
                                                        B.app(B.const(e3.d_sub_computes), n1, B.succ(B.succ(B.succ(s3))), p, bi0, f, C, C1, hp, hfst, how1, B.snd(B.snd(hfc))),
                                                    ),
                                                    B.app(B.const(d_b5d3_sub_mk_heval_g0), n1, s3, p, bi0, cg0, C, C1, hp, hfst, B.snd(B.fst(B.snd(B.fst(hh))))),
                                                    heq_k1,
                                                ),
                                            )
                                        )(
                                            B.fst(B.fst(B.fst(B.fst(hh)))), B.fst(B.fst(B.snd(B.fst(B.fst(hh))))), B.snd(B.fst(B.snd(B.fst(B.fst(hh))))), B.snd(B.snd(B.fst(B.fst(hh)))), B.snd(B.snd(hh)),
                                        )
                                    )(
                                        pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), cg0),
                                        B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, y)),
                                        hm.restrict_fn(f, p, bi0),
                                        B.fst(h1), B.fst(B.snd(h1)), B.fst(B.snd(B.snd(h1))), B.snd(B.snd(B.snd(h1))),
                                        B.fst(B.fst(h2)), B.snd(B.fst(h2)), B.fst(B.snd(h2)), B.snd(B.snd(h2)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_sub_mk_k1deg = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, p, k1_1, bi0: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            and_f(
                                pr.nat_le(k1_1, B.succ(s3)),
                                and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p))),
                            ),
                            sub_k1deg_sig_ty(n1, s3, k1_1, C1),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t())],
                lambda n1, s3, p, k1_1, bi0: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", and_f(pr.nat_le(k1_1, B.succ(s3)), and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)))),
                            lambda hh: (
                                lambda g1k, twk1, rw_k1, rn_k1, hk1_le, hfst, hrk1: B.pair(
                                    sub_k1deg_sig_ty(n1, s3, k1_1, C1), rw_k1,
                                    B.pair(
                                        B.sigma("rn", B.bool_t(), lambda rn: and_f(and_f(pr.nat_lt(rw_k1, twk1), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(g1k, rw_k1))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), twk1), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), rw_k1, rn))))),
                                        rn_k1,
                                        pair_f(
                                            and_f(pr.nat_lt(rw_k1, twk1), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(g1k, rw_k1))),
                                            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), twk1), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), rw_k1, rn_k1))),
                                            pair_f(pr.nat_lt(rw_k1, twk1), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(g1k, rw_k1)), B.app(B.const(ut.d_deg_pair_lt_lim), g1k, twk1, pair_f(pr.nat_le(B.nat_lit(2), twk1), and_f(pr.nat_lt(B.fst(B.snd(g1k)), twk1), pr.nat_lt(B.snd(B.snd(g1k)), twk1)), B.pair(pr.nat_le(B.nat_lit(2), twk1), pr.add(n1, B.succ(k1_1)), B.refl_f(B.nat(), twk1)), B.app(B.fst(B.snd(B.snd(C1))), B.succ(k1_1), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), k1_1, B.succ(s3), pr.nat_le_const(2, 2), hk1_le)))), B.app(B.const(ut.d_deg_pair_in_01uv), g1k)),
                                            B.app(B.const(ut.d_deg_eval_at_k), n1, B.succ(B.succ(s3)), B.succ(k1_1), C1, pr.transport(cc.gate_ty, B.lam("g", cc.gate_ty, lambda g: or_f(pr.nat_lt(B.fst(B.snd(g)), B.nat_lit(2)), or_f(pr.nat_lt(B.snd(B.snd(g)), B.nat_lit(2)), B.idf(B.nat(), B.fst(B.snd(g)), B.snd(B.snd(g)))))), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.succ(k1_1)), g1k, pr.sym(cc.gate_ty, g1k, B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0, B.succ(k1_1)), pr.cong(rw.gates_ty, cc.gate_ty, B.lam("gs", rw.gates_ty, lambda gs: B.app(gs, B.succ(k1_1))), B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0), hfst)), B.app(B.const(e3.d_sub_gate_deg_of_reads), B.app(B.fst(C), B.succ(k1_1)), p, bi0, hrk1))),
                                        ),
                                    ),
                                )
                            )(B.app(B.fst(C1), B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1))), B.fst(B.app(B.const(gt.d_deg_pair), B.app(B.fst(C1), B.succ(k1_1)))), B.snd(B.app(B.const(gt.d_deg_pair), B.app(B.fst(C1), B.succ(k1_1)))), B.fst(hh), B.fst(B.snd(hh)), B.snd(B.snd(hh))),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_sub_pack_q1 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C),
                            B.arrow(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), sub_q1_sig_ty(n1, s3, C1)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C),
                            lambda hh: B.lam(
                                "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                lambda hfst: B.app(
                                    B.const(d_b5d3_sub_q1), n1, s3, p, q, bi0, C, C1,
                                    pair_f(
                                        and_f(pr.nat_lt(p, B.succ(n1)), and_f(pr.nat_lt(q, B.succ(n1)), not_f(B.idf(B.nat(), p, q)))),
                                        and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)))),
                                        B.fst(B.fst(B.fst(hh))),
                                        pair_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q))), hfst, pair_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)), B.snd(B.snd(B.snd(B.fst(hh)))), pr.or_elim(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p))), fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)), B.lam("hl", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), lambda hl: inr_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.snd(hl))), B.lam("hr", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p))), lambda hr: inl_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.fst(hr))), B.fst(B.fst(B.snd(B.fst(hh))))))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_sub_pack_k1 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C),
                            B.arrow(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), sub_k1deg_sig_ty(n1, s3, k1_1, C1)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C),
                            lambda hh: B.lam(
                                "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                lambda hfst: B.app(
                                    B.const(d_b5d3_sub_mk_k1deg), n1, s3, p, k1_1, bi0, C, C1,
                                    pair_f(pr.nat_le(k1_1, B.succ(s3)), and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p))), B.snd(B.fst(B.snd(B.fst(B.fst(hh))))), pair_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), hfst, B.fst(B.snd(B.fst(B.snd(hh)))))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_sub_pack_h1 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C),
                            B.arrow(
                                B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                B.arrow(
                                    B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, B.fst(B.snd(C))))),
                                    B.arrow(cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1), sub_h1_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, C1)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "hh", b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C),
                            lambda hh: B.lam(
                                "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                lambda hfst: B.lam(
                                    "how1", B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, B.fst(B.snd(C))))),
                                    lambda how1: B.lam(
                                        "hu2_1", cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1),
                                        lambda hu2_1: pair_f(b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C), and_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, B.fst(B.snd(C))))), cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1))), hh, pair_f(B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)), and_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, B.fst(B.snd(C))))), cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1)), hfst, pair_f(B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, B.fst(B.snd(C))))), cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1), how1, hu2_1))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_sub_unpack = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.pi(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                sub_h1_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, C1),
                                B.arrow(
                                    sub_q1_sig_ty(n1, s3, C1),
                                    B.arrow(
                                        sub_k1deg_sig_ty(n1, s3, k1_1, C1),
                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                        lambda C1: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "h1", sub_h1_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, C1),
                                lambda h1: B.lam(
                                    "pq1", sub_q1_sig_ty(n1, s3, C1),
                                    lambda pq1: B.lam(
                                        "pk1", sub_k1deg_sig_ty(n1, s3, k1_1, C1),
                                        lambda pk1: (
                                            lambda q1, rw_k1, rn_k1: B.app(
                                                B.const(d_b5d3_sub_finish), d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, q1, rw_k1, rn_k1, f, C, C1, ihn, h1,
                                                pair_f(
                                                    and_f(pr.nat_lt(q1, n1), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q1)), B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.zero()), pr.add(B.nat_lit(2), q1)))),
                                                    and_f(and_f(pr.nat_lt(rw_k1, pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), or_f(pr.nat_lt(rw_k1, B.nat_lit(2)), fg.reads_w(B.app(B.fst(C1), B.succ(k1_1)), rw_k1))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(B.succ(k1_1)), pr.add(B.nat_lit(2), pr.add(n1, B.succ(k1_1)))), B.app(B.const(rw.d_eval_wn), B.app(B.const(cc.eval_table_d), n1, B.fst(C1), x, B.succ(k1_1)), rw_k1, rn_k1)))),
                                                    B.snd(pq1),
                                                    B.snd(B.snd(pk1)),
                                                ),
                                            )
                                        )(B.fst(pq1), B.fst(pk1), B.fst(B.snd(pk1))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_b5d3_sub_body = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        ut.p_u2_gen(d, n1, A, D),
                        B.arrow(
                            b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C),
                            B.pi(
                                "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                                lambda C1: B.arrow(
                                    B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                    B.arrow(
                                        B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, B.fst(B.snd(C))))),
                                        B.arrow(
                                            cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1),
                                            pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "hh", b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C),
                            lambda hh: B.lam(
                                "C1", cc.circuit_ty(n1, B.succ(B.succ(B.succ(s3)))),
                                lambda C1: B.lam(
                                    "hfst", B.idf(rw.gates_ty, B.fst(C1), B.app(B.const(rw.d_sub_gates), B.fst(C), p, bi0)),
                                    lambda hfst: B.lam(
                                        "how1", B.idf(B.nat(), B.fst(B.snd(C1)), B.fst(B.app(B.const(rw.d_remap_w), pr.add(B.nat_lit(2), p), bool_if(B.nat(), B.zero(), B.nat_lit(1), bi0), F, B.fst(B.snd(C))))),
                                        lambda how1: B.lam(
                                            "hu2_1", cc.in_basis(n1, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C1),
                                            lambda hu2_1: B.app(
                                                B.const(d_b5d3_sub_unpack), d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, C1, ihn,
                                                B.app(B.const(d_b5d3_sub_pack_h1), d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, C1, hh, hfst, how1, hu2_1),
                                                B.app(B.const(d_b5d3_sub_pack_q1), d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, C1, hh, hfst),
                                                B.app(B.const(d_b5d3_sub_pack_k1), d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, C1, hh, hfst),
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
        self.d_branch5_del3 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        ut.p_u2_gen(d, n1, A, D),
                        B.arrow(
                            b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C),
                            pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "hh", b5d3_hh_ty(d, n1, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C),
                            lambda hh: B.app(
                                B.const(ut.d_with_sub_ckt), n1, B.succ(B.succ(B.succ(s3))), p, bi0, C, B.fst(B.fst(B.fst(B.fst(hh)))), B.fst(B.snd(B.snd(B.snd(hh)))),
                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                B.app(B.const(d_b5d3_sub_body), d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, ihn, hh),
                            ),
                        ),
                    ),
                ),
            ),
        )

    def _init_main_theorem(self) -> None:
        sb, pr, cc, ge, rw, hm, fg, ut, gt, e3 = (
            self.sb, self.pr, self.cc, self.ge, self.rw, self.hm, self.fg, self.ut, self.gt, self.e3
        )
        F, T = B.false_v(), B.true_v()

        # ------------------------------------------------------------------
        # Stage 6 Micro-Helpers (flat, pure-BVAR, reused across dispatch!)
        # ------------------------------------------------------------------
        # (0a) `d_nat_add_cancel_l`: `k + a = k + b -> a = b`
        d_nat_add_cancel_l = sb.add_import_def(
            B.pis([("k", B.nat()), ("a", B.nat()), ("b", B.nat())], lambda k, a, b: B.arrow(B.idf(B.nat(), pr.add(k, a), pr.add(k, b)), B.idf(B.nat(), a, b))),
            B.lams(
                [("k", B.nat()), ("a", B.nat()), ("b", B.nat())],
                lambda k, a, b: B.nat_rec(
                    B.lam("kv", B.nat(), lambda kv: B.arrow(B.idf(B.nat(), pr.add(kv, a), pr.add(kv, b)), B.idf(B.nat(), a, b))),
                    B.lam("h", B.idf(B.nat(), a, b), lambda h: h),
                    B.lam("k1", B.nat(), lambda k1: B.lam("ih", B.arrow(B.idf(B.nat(), pr.add(k1, a), pr.add(k1, b)), B.idf(B.nat(), a, b)), lambda ih: B.lam("h", B.idf(B.nat(), B.succ(pr.add(k1, a)), B.succ(pr.add(k1, b))), lambda h: B.app(ih, B.app(B.const(pr.nat_succ_inj), pr.add(k1, a), pr.add(k1, b), h))))),
                    k,
                ),
            ),
        )
        # (0b) `d_nat_le_mono_mul_r`: `a <= b -> k * a <= k * b`
        d_nat_le_mono_mul_r = sb.add_import_def(
            B.pis([("k", B.nat()), ("a", B.nat()), ("b", B.nat())], lambda k, a, b: B.arrow(pr.nat_le(a, b), pr.nat_le(pr.mul(k, a), pr.mul(k, b)))),
            B.lams(
                [("k", B.nat()), ("a", B.nat()), ("b", B.nat())],
                lambda k, a, b: B.lam(
                    "hab", pr.nat_le(a, b),
                    lambda hab: B.nat_rec(
                        B.lam("kv", B.nat(), lambda kv: pr.nat_le(pr.mul(kv, a), pr.mul(kv, b))),
                        pr.nat_le_const(0, 0),
                        B.lam("k1", B.nat(), lambda k1: B.lam("ih", pr.nat_le(pr.mul(k1, a), pr.mul(k1, b)), lambda ih: B.app(B.const(pr.nat_le_mono_add_d), a, b, pr.mul(k1, a), pr.mul(k1, b), hab, ih))),
                        k,
                    ),
                ),
            ),
        )
        # (1) `d_ge2_to_add2`: reuse `self.d_ge2_to_add2`
        d_ge2_to_add2 = self.d_ge2_to_add2
        # (2) `d_eq2_eq1_of_sum_le3`: `2 <= a /\ 1 <= b /\ a + b <= 3 -> a = 2 /\ b = 1`
        d_eq2_eq1_of_sum_le3 = sb.add_import_def(
            B.pis(
                [("a", B.nat()), ("b", B.nat())],
                lambda a, b: B.arrow(and_f(pr.nat_le(B.nat_lit(2), a), and_f(pr.nat_le(B.nat_lit(1), b), pr.nat_le(pr.add(a, b), B.nat_lit(3)))), and_f(B.idf(B.nat(), a, B.nat_lit(2)), B.idf(B.nat(), b, B.nat_lit(1)))),
            ),
            B.lams(
                [("a", B.nat()), ("b", B.nat())],
                lambda a, b: B.lam(
                    "hh", and_f(pr.nat_le(B.nat_lit(2), a), and_f(pr.nat_le(B.nat_lit(1), b), pr.nat_le(pr.add(a, b), B.nat_lit(3)))),
                    lambda hh: (
                        lambda ha2, hb1, hsum: (
                            lambda ha_le2, hb_le1: pair_f(
                                B.idf(B.nat(), a, B.nat_lit(2)), B.idf(B.nat(), b, B.nat_lit(1)),
                                pr.or_elim(B.idf(B.nat(), a, B.nat_lit(2)), not_f(B.idf(B.nat(), a, B.nat_lit(2))), B.idf(B.nat(), a, B.nat_lit(2)), B.lam("h", B.idf(B.nat(), a, B.nat_lit(2)), lambda h: h), B.lam("hne", not_f(B.idf(B.nat(), a, B.nat_lit(2))), lambda hne: exfalso_f(B.idf(B.nat(), a, B.nat_lit(2)), B.app(B.const(ge.d_lt_ne), a, a, B.app(B.const(pr.nat_le_trans_d), B.succ(a), B.nat_lit(2), a, B.app(B.const(e3.d_lt_of_le_ne), a, B.nat_lit(2), ha_le2, hne), ha2), B.refl_f(B.nat(), a)))), B.app(B.const(pr.nat_eq_dec_d), a, B.nat_lit(2))),
                                pr.or_elim(B.idf(B.nat(), b, B.nat_lit(1)), not_f(B.idf(B.nat(), b, B.nat_lit(1))), B.idf(B.nat(), b, B.nat_lit(1)), B.lam("h", B.idf(B.nat(), b, B.nat_lit(1)), lambda h: h), B.lam("hne", not_f(B.idf(B.nat(), b, B.nat_lit(1))), lambda hne: exfalso_f(B.idf(B.nat(), b, B.nat_lit(1)), B.app(B.const(ge.d_lt_ne), b, b, B.app(B.const(pr.nat_le_trans_d), B.succ(b), B.nat_lit(1), b, B.app(B.const(e3.d_lt_of_le_ne), b, B.nat_lit(1), hb_le1, hne), hb1), B.refl_f(B.nat(), b)))), B.app(B.const(pr.nat_eq_dec_d), b, B.nat_lit(1))),
                            )
                        )(
                            # `a <= 2`: `a + 1 <= a + b <= 3 = 2 + 1` -> cancel `+1` via `e3.d_le_cancel_r`!
                            B.app(B.const(e3.d_le_cancel_r), B.nat_lit(1), a, B.nat_lit(2), B.app(B.const(pr.nat_le_trans_d), pr.add(a, B.nat_lit(1)), pr.add(a, b), B.nat_lit(3), B.app(B.const(pr.nat_le_mono_add_d), a, a, B.nat_lit(1), b, B.app(B.const(pr.nat_le_refl_d), a), hb1), hsum)),
                            # `b <= 1`: `b + 2 = 2 + b <= a + b <= 3 = 1 + 2` -> cancel `+2` via `e3.d_le_cancel_r`!
                            B.app(B.const(e3.d_le_cancel_r), B.nat_lit(2), b, B.nat_lit(1), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, B.nat_lit(3))), pr.add(B.nat_lit(2), b), pr.add(b, B.nat_lit(2)), B.app(B.const(pr.nat_add_comm), B.nat_lit(2), b), B.app(B.const(pr.nat_le_trans_d), pr.add(B.nat_lit(2), b), pr.add(a, b), B.nat_lit(3), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), a, b, b, ha2, B.app(B.const(pr.nat_le_refl_d), b)), hsum))),
                        )
                    )(B.fst(hh), B.fst(B.snd(hh)), B.snd(B.snd(hh))),
                ),
            ),
        )
        # (3) `d_two_reads_eq_pair`: `u != v /\ reads_w g a /\ reads_w g b /\ a != b -> (u = a /\ v = b) \/ (u = b /\ v = a)`
        d_two_reads_eq_pair = sb.add_import_def(
            B.pis(
                [("g", cc.gate_ty), ("a", B.nat()), ("b", B.nat())],
                lambda g, a, b: B.arrow(
                    and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(g)), B.snd(B.snd(g)))), not_f(B.idf(B.nat(), a, b))), and_f(fg.reads_w(g, a), fg.reads_w(g, b))),
                    or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g)), a), B.idf(B.nat(), B.snd(B.snd(g)), b)), and_f(B.idf(B.nat(), B.fst(B.snd(g)), b), B.idf(B.nat(), B.snd(B.snd(g)), a))),
                ),
            ),
            B.lams(
                [("g", cc.gate_ty), ("a", B.nat()), ("b", B.nat())],
                lambda g, a, b: B.lam(
                    "hh", and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(g)), B.snd(B.snd(g)))), not_f(B.idf(B.nat(), a, b))), and_f(fg.reads_w(g, a), fg.reads_w(g, b))),
                    lambda hh: (
                        lambda u, v, res_ty: pr.or_elim(
                            B.idf(B.nat(), u, a), B.idf(B.nat(), v, a), res_ty,
                            B.lam("hua", B.idf(B.nat(), u, a), lambda hua: pr.or_elim(B.idf(B.nat(), u, b), B.idf(B.nat(), v, b), res_ty, B.lam("hub", B.idf(B.nat(), u, b), lambda hub: exfalso_f(res_ty, B.app(B.snd(B.fst(hh)), pr.trans(B.nat(), a, u, b, pr.sym(B.nat(), u, a, hua), hub)))), B.lam("hvb", B.idf(B.nat(), v, b), lambda hvb: inl_f(and_f(B.idf(B.nat(), u, a), B.idf(B.nat(), v, b)), and_f(B.idf(B.nat(), u, b), B.idf(B.nat(), v, a)), pair_f(B.idf(B.nat(), u, a), B.idf(B.nat(), v, b), hua, hvb))), B.snd(B.snd(hh)))),
                            B.lam("hva", B.idf(B.nat(), v, a), lambda hva: pr.or_elim(B.idf(B.nat(), u, b), B.idf(B.nat(), v, b), res_ty, B.lam("hub", B.idf(B.nat(), u, b), lambda hub: inr_f(and_f(B.idf(B.nat(), u, a), B.idf(B.nat(), v, b)), and_f(B.idf(B.nat(), u, b), B.idf(B.nat(), v, a)), pair_f(B.idf(B.nat(), u, b), B.idf(B.nat(), v, a), hub, hva))), B.lam("hvb", B.idf(B.nat(), v, b), lambda hvb: exfalso_f(res_ty, B.app(B.snd(B.fst(hh)), pr.trans(B.nat(), a, v, b, pr.sym(B.nat(), v, a, hva), hvb)))), B.snd(B.snd(hh)))),
                            B.fst(B.snd(hh)),
                        )
                    )(B.fst(B.snd(g)), B.snd(B.snd(g)), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g)), a), B.idf(B.nat(), B.snd(B.snd(g)), b)), and_f(B.idf(B.nat(), B.fst(B.snd(g)), b), B.idf(B.nat(), B.snd(B.snd(g)), a)))),
                ),
            ),
        )
        # (4) `d_other_wire_of_reads`: `2 <= u /\ 2 <= v /\ u != v /\ reads_w g a -> Σ y, (2 <= y /\ y != a) /\ ((u = a /\ v = y) \/ (u = y /\ v = a))`
        d_other_wire_of_reads = sb.add_import_def(
            B.pis(
                [("g", cc.gate_ty), ("a", B.nat())],
                lambda g, a: B.arrow(
                    and_f(and_f(pr.nat_le(B.nat_lit(2), B.fst(B.snd(g))), and_f(pr.nat_le(B.nat_lit(2), B.snd(B.snd(g))), not_f(B.idf(B.nat(), B.fst(B.snd(g)), B.snd(B.snd(g)))))), fg.reads_w(g, a)),
                    B.sigma("y", B.nat(), lambda y: and_f(and_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, a))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g)), a), B.idf(B.nat(), B.snd(B.snd(g)), y)), and_f(B.idf(B.nat(), B.fst(B.snd(g)), y), B.idf(B.nat(), B.snd(B.snd(g)), a))))),
                ),
            ),
            B.lams(
                [("g", cc.gate_ty), ("a", B.nat())],
                lambda g, a: B.lam(
                    "hh", and_f(and_f(pr.nat_le(B.nat_lit(2), B.fst(B.snd(g))), and_f(pr.nat_le(B.nat_lit(2), B.snd(B.snd(g))), not_f(B.idf(B.nat(), B.fst(B.snd(g)), B.snd(B.snd(g)))))), fg.reads_w(g, a)),
                    lambda hh: (
                        lambda u, v, res_ty: pr.or_elim(
                            B.idf(B.nat(), u, a), B.idf(B.nat(), v, a), res_ty,
                            B.lam("hu", B.idf(B.nat(), u, a), lambda hu: B.pair(res_ty, v, pair_f(and_f(pr.nat_le(B.nat_lit(2), v), not_f(B.idf(B.nat(), v, a))), or_f(and_f(B.idf(B.nat(), u, a), B.idf(B.nat(), v, v)), and_f(B.idf(B.nat(), u, v), B.idf(B.nat(), v, a))), pair_f(pr.nat_le(B.nat_lit(2), v), not_f(B.idf(B.nat(), v, a)), B.fst(B.snd(B.fst(hh))), B.lam("hva", B.idf(B.nat(), v, a), lambda hva: B.app(B.snd(B.snd(B.fst(hh))), pr.trans(B.nat(), u, a, v, hu, pr.sym(B.nat(), v, a, hva))))), inl_f(and_f(B.idf(B.nat(), u, a), B.idf(B.nat(), v, v)), and_f(B.idf(B.nat(), u, v), B.idf(B.nat(), v, a)), pair_f(B.idf(B.nat(), u, a), B.idf(B.nat(), v, v), hu, B.refl_f(B.nat(), v)))))),
                            B.lam("hv", B.idf(B.nat(), v, a), lambda hv: B.pair(res_ty, u, pair_f(and_f(pr.nat_le(B.nat_lit(2), u), not_f(B.idf(B.nat(), u, a))), or_f(and_f(B.idf(B.nat(), u, a), B.idf(B.nat(), v, u)), and_f(B.idf(B.nat(), u, u), B.idf(B.nat(), v, a))), pair_f(pr.nat_le(B.nat_lit(2), u), not_f(B.idf(B.nat(), u, a)), B.fst(B.fst(hh)), B.lam("hua", B.idf(B.nat(), u, a), lambda hua: B.app(B.snd(B.snd(B.fst(hh))), pr.trans(B.nat(), u, a, v, hua, pr.sym(B.nat(), v, a, hv))))), inr_f(and_f(B.idf(B.nat(), u, a), B.idf(B.nat(), v, u)), and_f(B.idf(B.nat(), u, u), B.idf(B.nat(), v, a)), pair_f(B.idf(B.nat(), u, u), B.idf(B.nat(), v, a), B.refl_f(B.nat(), u), hv))))),
                            B.snd(hh),
                        )
                    )(B.fst(B.snd(g)), B.snd(B.snd(g)), B.sigma("y", B.nat(), lambda y: and_f(and_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, a))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g)), a), B.idf(B.nat(), B.snd(B.snd(g)), y)), and_f(B.idf(B.nat(), B.fst(B.snd(g)), y), B.idf(B.nat(), B.snd(B.snd(g)), a)))))),
                ),
            ),
        )
        # (5) `d_u2_gate_fix`: given nondeg U2 gate `k` reading input `2+r` (`r < n`), returns `Σ b, Σ c, ∀ x, x r = b -> eval_table(succ k, 2+n+k) = c`!
        d_u2_gate_fix = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("gates", rw.gates_ty), ("k", B.nat()), ("r", B.nat())],
                lambda n, gates, k, r: B.arrow(
                    and_f(pr.nat_lt(r, n), and_f(hm.u2_nondeg_ty(B.fst(B.app(gates, k))), fg.reads_w(B.app(gates, k), pr.add(B.nat_lit(2), r)))),
                    B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), c))))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("gates", rw.gates_ty), ("k", B.nat()), ("r", B.nat())],
                lambda n, gates, k, r: B.lam(
                    "hh", and_f(pr.nat_lt(r, n), and_f(hm.u2_nondeg_ty(B.fst(B.app(gates, k))), fg.reads_w(B.app(gates, k), pr.add(B.nat_lit(2), r)))),
                    lambda hh: (
                        lambda gk, wr, res_ty, hm_nd, ev_wr: (
                            lambda bi, bj, c0, hrow, hcol: pr.or_elim(
                                B.idf(B.nat(), B.fst(B.snd(gk)), wr), B.idf(B.nat(), B.snd(B.snd(gk)), wr), res_ty,
                                B.lam(
                                    "hu", B.idf(B.nat(), B.fst(B.snd(gk)), wr),
                                    lambda hu: B.pair(
                                        res_ty, bi,
                                        B.pair(
                                            B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), bi), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), c)))),
                                            c0,
                                            B.lam("x", cc.assign_ty, lambda x: B.lam("hxr", B.idf(B.bool_t(), B.app(x, r), bi), lambda hxr: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(cc.eval_b2), B.fst(gk), bi, B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(gk)))), c0, pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(gk)))), B.app(B.const(cc.eval_b2), B.fst(gk), bi, B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(gk)))), B.app(B.const(e3.d_eval_table_at), n, gates, x, k), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gk), a, B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(gk))))), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(gk))), bi, pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(gk))), B.app(x, r), bi, pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, gates, x, k, wr), B.app(x, r), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, gates, x, k, u)), B.fst(B.snd(gk)), wr, hu), ev_wr(x)), hxr))), B.app(hrow, B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(gk))))))),
                                        ),
                                    ),
                                ),
                                B.lam(
                                    "hv", B.idf(B.nat(), B.snd(B.snd(gk)), wr),
                                    lambda hv: B.pair(
                                        res_ty, bj,
                                        B.pair(
                                            B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), bj), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), c)))),
                                            c0,
                                            B.lam("x", cc.assign_ty, lambda x: B.lam("hxr", B.idf(B.bool_t(), B.app(x, r), bj), lambda hxr: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(gk))), bj), c0, pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(gk)))), B.app(B.const(cc.eval_b2), B.fst(gk), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(gk))), bj), B.app(B.const(e3.d_eval_table_at), n, gates, x, k), pr.cong(B.bool_t(), B.bool_t(), B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), B.fst(gk), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(gk))), a)), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(gk))), bj, pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(gk))), B.app(x, r), bj, pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(gk))), B.app(B.const(cc.eval_table_d), n, gates, x, k, wr), B.app(x, r), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_table_d), n, gates, x, k, u)), B.snd(B.snd(gk)), wr, hv), ev_wr(x)), hxr))), B.app(hcol, B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(gk))))))),
                                        ),
                                    ),
                                ),
                                B.snd(B.snd(hh)),
                            )
                        )(B.fst(hm_nd), B.fst(B.snd(hm_nd)), B.fst(B.snd(B.snd(hm_nd))), B.fst(B.fst(B.snd(B.snd(B.snd(hm_nd))))), B.snd(B.fst(B.snd(B.snd(B.snd(hm_nd))))))
                    )(
                        B.app(gates, k), pr.add(B.nat_lit(2), r),
                        B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))), c))))),
                        B.fst(B.snd(hh)),
                        lambda x: B.app(B.const(rw.d_eval_table_mono), pair_f(B.nat(), B.prod(rw.gates_ty, cc.assign_ty), n, pair_f(rw.gates_ty, cc.assign_ty, gates, x)), B.zero(), k, pr.add(B.nat_lit(2), r), B.pair(pr.nat_le(B.zero(), k), k, B.refl_f(B.nat(), k)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), r), pr.add(B.nat_lit(2), u))), n, pr.add(n, B.zero()), pr.sym(B.nat(), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), B.succ(r), n, pr.nat_le_const(2, 2), B.fst(hh)))),
                    ),
                ),
            ),
        )

        # ------------------------------------------------------------------
        # Stage 6 Flat Dispatch Workers (`d_disp_branch5`, `d_disp_b45`, `d_disp_b345`, `d_active_dispatch`)
        # ------------------------------------------------------------------
        # Shared `c_y_case_ty` (reuses `self.d_c_y_case_ty`)
        c_y_case_ty = self.c_y_case_ty
        # Worker 1: `d_disp_branch5`: dispatches 5b-ii, 5a-i, 5b-i (gate & fo>=2), and 5a-ii!
        d_disp5_hh_ty = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))), B.sort_f(0)),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: and_f(
                        and_f(
                            and_f(and_f(pr.nat_lt(p, B.succ(n1)), and_f(pr.nat_lt(q, B.succ(n1)), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1)))))),
                            and_f(
                                and_f(
                                    and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                    and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), dh0)))),
                                ),
                                and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))))),
                            ),
                        ),
                        and_f(
                            and_f(
                                and_f(pr.nat_le(B.nat_lit(2), y), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))))),
                                and_f(and_f(fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), B.nat_lit(1))), and_f(fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)), pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1)))), B.nat_lit(1)))),
                            ),
                            and_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.succ(c0_1)))), and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(B.succ(B.succ(s3))), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(B.succ(B.succ(s3))), C))))),
                        ),
                    ),
                ),
            ),
        )
        disp5_hh_ty = lambda d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C: B.app(B.const(d_disp5_hh_ty), d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C)
        d_disp5_call_5bii = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        ut.p_u2_gen(d, n1, A, D),
                        B.arrow(
                            and_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))),
                            pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "arg", and_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))),
                            lambda arg: (
                                lambda n, s, tw0, twc, twk1, twk2, hh, hyk1: (
                                    lambda hpq, hidx, hg0, hwcnts, hc0y, hk12, hfc_full: B.app(
                                        B.const(self.d_branch5_del3), d, n1, A, D, s3, q, p, c0_1, k2_1, bj0, dh0, y, f, C, ihn,
                                        pair_f(
                                            and_f(and_f(and_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3))), not_f(B.idf(B.nat(), c0_1, k2_1)))), and_f(and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0)))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, pr.add(B.nat_lit(2), q)), T), B.idf(B.nat(), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), p)), B.nat_lit(2))))),
                                            and_f(and_f(and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0))), and_f(not_f(B.idf(B.nat(), y, twk2)), c_y_case_ty(n1, s3, c0_1, q, p, y, C))), and_f(fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)), pr.nat_le(fg.wcnt(B.fst(C), s, twk2), B.nat_lit(1)))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), cc.computes(n, s, C, f)))),
                                            pair_f(
                                                and_f(and_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3))), not_f(B.idf(B.nat(), c0_1, k2_1)))),
                                                and_f(and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0)))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, pr.add(B.nat_lit(2), q)), T), B.idf(B.nat(), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), p)), B.nat_lit(2)))),
                                                pair_f(and_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3))), not_f(B.idf(B.nat(), c0_1, k2_1))), pair_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p))), B.fst(B.snd(hpq)), pair_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)), B.fst(hpq), B.lam("h", B.idf(B.nat(), q, p), lambda h: B.app(B.snd(B.snd(hpq)), pr.sym(B.nat(), q, p, h))))), pair_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3))), not_f(B.idf(B.nat(), c0_1, k2_1)), pair_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)), B.fst(B.fst(hidx)), B.snd(B.snd(B.fst(hidx)))), B.fst(B.snd(B.snd(hidx))))),
                                                pair_f(and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0)))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, pr.add(B.nat_lit(2), q)), T), B.idf(B.nat(), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), p)), B.nat_lit(2))), pair_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0))), inr_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), B.fst(hg0)), B.snd(B.snd(hg0))), pair_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, pr.add(B.nat_lit(2), q)), T), B.idf(B.nat(), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), p)), B.nat_lit(2)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.nat_lit(1), u)), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), q)), B.nat_lit(2), B.snd(B.fst(hwcnts))), B.fst(B.fst(hwcnts)))),
                                            ),
                                            pair_f(
                                                and_f(and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0))), and_f(not_f(B.idf(B.nat(), y, twk2)), c_y_case_ty(n1, s3, c0_1, q, p, y, C))), and_f(fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)), pr.nat_le(fg.wcnt(B.fst(C), s, twk2), B.nat_lit(1)))),
                                                and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), cc.computes(n, s, C, f))),
                                                pair_f(
                                                    and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0))), and_f(not_f(B.idf(B.nat(), y, twk2)), c_y_case_ty(n1, s3, c0_1, q, p, y, C))),
                                                    and_f(fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)), pr.nat_le(fg.wcnt(B.fst(C), s, twk2), B.nat_lit(1))),
                                                    pair_f(
                                                        or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0))),
                                                        and_f(not_f(B.idf(B.nat(), y, twk2)), c_y_case_ty(n1, s3, c0_1, q, p, y, C)),
                                                        B.snd(hc0y),
                                                        pair_f(
                                                            not_f(B.idf(B.nat(), y, twk2)), c_y_case_ty(n1, s3, c0_1, q, p, y, C),
                                                            B.lam("hyk2", B.idf(B.nat(), y, twk2), lambda hyk2: B.app(B.snd(B.snd(B.snd(hidx))), B.app(B.const(pr.nat_succ_inj), k1_1, k2_1, B.app(B.const(d_nat_add_cancel_l), n, B.succ(k1_1), B.succ(k2_1), B.app(B.const(d_nat_add_cancel_l), B.nat_lit(2), pr.add(n, B.succ(k1_1)), pr.add(n, B.succ(k2_1)), pr.trans(B.nat(), twk1, y, twk2, pr.sym(B.nat(), y, twk1, hyk1), hyk2)))))),
                                                            inr_f(pr.nat_le(fg.wcnt(B.fst(C), s, twc), B.nat_lit(1)), or_f(pr.nat_le(pr.add(B.nat_lit(2), n), y), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), n)), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), p))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, y), T)))), inl_f(pr.nat_le(pr.add(B.nat_lit(2), n), y), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), n)), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), p))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, y), T))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(B.nat_lit(2), n), u)), twk1, y, pr.sym(B.nat(), y, twk1, hyk1), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), n, pr.add(n, B.succ(k1_1)), pr.nat_le_const(2, 2), B.pair(pr.nat_le(n, pr.add(n, B.succ(k1_1))), B.succ(k1_1), B.refl_f(B.nat(), pr.add(n, B.succ(k1_1)))))))),
                                                        ),
                                                    ),
                                                    B.snd(hk12),
                                                ),
                                                pair_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), cc.computes(n, s, C, f)), B.fst(B.snd(hfc_full)), pair_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), cc.computes(n, s, C, f), B.fst(B.snd(B.snd(hfc_full))), B.fst(B.snd(B.snd(B.snd(hfc_full)))))),
                                            ),
                                        ),
                                    )
                                )(B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.fst(B.fst(B.snd(hh))), B.snd(B.fst(B.snd(hh))), B.snd(B.snd(hh)))
                            )(B.succ(n1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1))), B.fst(arg), B.snd(arg)),
                        ),
                    ),
                ),
            ),
        )
        d_disp5_call_p = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        ut.p_u2_gen(d, n1, A, D),
                        B.arrow(
                            and_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))), c_y_case_ty(n1, s3, c0_1, p, q, y, C))),
                            pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "arg", and_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))), c_y_case_ty(n1, s3, c0_1, p, q, y, C))),
                            lambda arg: (
                                lambda n, s, tw0, twk1, hh, hynek1, hcy: (
                                    lambda hpq, hidx, hg0, hwcnts, hc0y, hk12, hfc_full: B.app(
                                        B.const(self.d_branch5_del3), d, n1, A, D, s3, p, q, c0_1, k1_1, bi0, cg0, y, f, C, ihn,
                                        pair_f(
                                            and_f(and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), not_f(B.idf(B.nat(), c0_1, k1_1)))), and_f(and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0)))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, pr.add(B.nat_lit(2), p)), T), B.idf(B.nat(), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), q)), B.nat_lit(2))))),
                                            and_f(and_f(and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0))), and_f(not_f(B.idf(B.nat(), y, twk1)), c_y_case_ty(n1, s3, c0_1, p, q, y, C))), and_f(fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), pr.nat_le(fg.wcnt(B.fst(C), s, twk1), B.nat_lit(1)))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), cc.computes(n, s, C, f)))),
                                            pair_f(and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), not_f(B.idf(B.nat(), c0_1, k1_1)))), and_f(and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0)))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, pr.add(B.nat_lit(2), p)), T), B.idf(B.nat(), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), q)), B.nat_lit(2)))), pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), not_f(B.idf(B.nat(), c0_1, k1_1))), hpq, pair_f(and_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3))), not_f(B.idf(B.nat(), c0_1, k1_1)), pair_f(pr.nat_le(c0_1, B.succ(s3)), pr.nat_le(k1_1, B.succ(s3)), B.fst(B.fst(hidx)), B.fst(B.snd(B.fst(hidx)))), B.fst(B.snd(hidx)))), pair_f(and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0)))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, pr.add(B.nat_lit(2), p)), T), B.idf(B.nat(), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), q)), B.nat_lit(2))), pair_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), inl_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p))), B.fst(hg0)), B.fst(B.snd(hg0))), pair_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, pr.add(B.nat_lit(2), p)), T), B.idf(B.nat(), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), q)), B.nat_lit(2)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: ge.lt_b(B.nat_lit(1), u)), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), p)), B.nat_lit(2), B.fst(B.fst(hwcnts))), B.snd(B.fst(hwcnts))))),
                                            pair_f(and_f(and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0))), and_f(not_f(B.idf(B.nat(), y, twk1)), c_y_case_ty(n1, s3, c0_1, p, q, y, C))), and_f(fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), pr.nat_le(fg.wcnt(B.fst(C), s, twk1), B.nat_lit(1)))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), cc.computes(n, s, C, f))), pair_f(and_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0))), and_f(not_f(B.idf(B.nat(), y, twk1)), c_y_case_ty(n1, s3, c0_1, p, q, y, C))), and_f(fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), pr.nat_le(fg.wcnt(B.fst(C), s, twk1), B.nat_lit(1))), pair_f(or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0))), and_f(not_f(B.idf(B.nat(), y, twk1)), c_y_case_ty(n1, s3, c0_1, p, q, y, C)), B.snd(hc0y), pair_f(not_f(B.idf(B.nat(), y, twk1)), c_y_case_ty(n1, s3, c0_1, p, q, y, C), hynek1, hcy)), B.fst(hk12)), pair_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), cc.computes(n, s, C, f)), B.fst(B.snd(hfc_full)), pair_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), cc.computes(n, s, C, f), B.fst(B.snd(B.snd(hfc_full))), B.fst(B.snd(B.snd(B.snd(hfc_full))))))),
                                        ),
                                    )
                                )(B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.fst(B.fst(B.snd(hh))), B.snd(B.fst(B.snd(hh))), B.snd(B.snd(hh)))
                            )(B.succ(n1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))), B.fst(arg), B.fst(B.snd(arg)), B.snd(B.snd(arg))),
                        ),
                    ),
                ),
            ),
        )
        d_disp5_5aii_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("r", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, r, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))))), pr.nat_lt(r, B.succ(n1)))),
                                B.arrow(
                                    B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.succ(B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), c))))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("r", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, r, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "arg", and_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))))), pr.nat_lt(r, B.succ(n1)))),
                                lambda arg: B.lam(
                                    "pfix", B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.succ(B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1)))), c))))),
                                    lambda pfix: (
                                        lambda n, s, tw0, twc, hh, hfo2c, hr_lt: (
                                            lambda hidx, hwcnts, hc0y, hfc_full: B.app(
                                                B.const(self.d_branch5aii), d, n1, A, D, B.succ(s3), c0_1, r, B.fst(pfix), B.fst(B.snd(pfix)), f, C, hdn, ihn,
                                                pair_f(
                                                    and_f(and_f(pr.nat_lt(r, n), pr.nat_le(c0_1, B.succ(s3))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), B.fst(pfix)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(B.succ(c0_1)), twc), B.fst(B.snd(pfix)))))),
                                                    and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), tw0)), and_f(and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twc)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), tw0))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), and_f(cc.computes(n, s, C, f), ut.all_live_from(B.zero(), n, s, C)))))),
                                                    pair_f(and_f(pr.nat_lt(r, n), pr.nat_le(c0_1, B.succ(s3))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), B.fst(pfix)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(B.succ(c0_1)), twc), B.fst(B.snd(pfix))))), pair_f(pr.nat_lt(r, n), pr.nat_le(c0_1, B.succ(s3)), hr_lt, B.fst(B.fst(hidx))), B.snd(B.snd(pfix))),
                                                    pair_f(
                                                        and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), tw0)),
                                                        and_f(and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twc)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), tw0))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), and_f(cc.computes(n, s, C, f), ut.all_live_from(B.zero(), n, s, C))))),
                                                        pair_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), tw0), B.fst(B.snd(hwcnts)), pr.or_elim(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0)), fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), tw0), B.lam("hl", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), lambda hl: inl_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.fst(hl))), B.lam("hr", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0)), lambda hr: inr_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.snd(hr))), B.snd(hc0y))),
                                                        pair_f(and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twc)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), tw0))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), and_f(cc.computes(n, s, C, f), ut.all_live_from(B.zero(), n, s, C)))), pair_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twc)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), tw0)), hfo2c, B.snd(B.snd(hwcnts))), B.snd(hfc_full)),
                                                    ),
                                                ),
                                            )
                                        )(B.snd(B.fst(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.fst(B.fst(B.snd(hh))), B.snd(B.snd(hh)))
                                    )(B.succ(n1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))), B.fst(arg), B.fst(B.snd(arg)), B.snd(B.snd(arg))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp5_call_5aii = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))))), pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))))),
                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "arg", and_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))))), pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))))),
                                lambda arg: (
                                    lambda n, tw0, twc, r, hh, hfo2c, hy_lt: (
                                        lambda hc0y, hfc_full, hy_eq_2r: (
                                            lambda hc0_reads_y, hr_lt: B.app(
                                                B.const(d_disp5_5aii_go), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, r, f, C, hdn, ihn,
                                                pair_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), twc)), pr.nat_lt(r, n)), hh, pair_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), twc)), pr.nat_lt(r, n), hfo2c, hr_lt)),
                                                B.app(B.const(d_u2_gate_fix), n, B.fst(C), B.succ(c0_1), r, pair_f(pr.nat_lt(r, n), and_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.succ(c0_1)))), fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), pr.add(B.nat_lit(2), r))), hr_lt, pair_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.succ(c0_1)))), fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), pr.add(B.nat_lit(2), r)), B.fst(hfc_full), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), u)), y, pr.add(B.nat_lit(2), r), hy_eq_2r, hc0_reads_y)))),
                                            )
                                        )(
                                            pr.or_elim(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0)), fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), y), B.lam("hl", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), lambda hl: inr_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.snd(hl))), B.lam("hr", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0)), lambda hr: inl_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.fst(hr))), B.snd(hc0y)),
                                            B.app(B.const(pr.nat_le_pred_both_d), B.succ(r), n, B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(r)), B.succ(n), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, pr.add(B.nat_lit(2), n))), y, pr.add(B.nat_lit(2), r), hy_eq_2r, hy_lt))),
                                        )
                                    )(B.fst(B.fst(B.snd(hh))), B.snd(B.snd(hh)), B.app(B.const(d_ge2_to_add2), y, B.fst(B.fst(B.fst(B.snd(hh))))))
                                )(B.succ(n1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))), pr.pred(pr.pred(y)), B.fst(arg), B.fst(B.snd(arg)), B.snd(B.snd(arg))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_c_y_case_r_ty = sb.add_import_def(
            B.pis([("n1", B.nat()), ("s3", B.nat()), ("q", B.nat()), ("y", B.nat())], lambda n1, s3, q, y: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))), B.sort_f(0))),
            B.lams(
                [("n1", B.nat()), ("s3", B.nat()), ("q", B.nat()), ("y", B.nat())],
                lambda n1, s3, q, y: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: or_f(
                        pr.nat_le(pr.add(B.nat_lit(2), B.succ(n1)), y),
                        and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(B.succ(B.succ(s3))), y), T))),
                    ),
                ),
            ),
        )
        c_y_case_r_ty = lambda n1, s3, q, y, C: B.app(B.const(d_c_y_case_r_ty), n1, s3, q, y, C)
        d_disp5_mk_hyneq = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s3", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k2_1", B.nat()), ("y", B.nat())],
                lambda n1, s3, q, c0_1, k2_1, y: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        pr.nat_le(c0_1, B.succ(s3)),
                        B.arrow(
                            pr.nat_le(k2_1, B.succ(s3)),
                            B.arrow(
                                not_f(B.idf(B.nat(), c0_1, k2_1)),
                                B.arrow(
                                    B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)),
                                    B.arrow(
                                        B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)),
                                        B.arrow(
                                            or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))),
                                            B.arrow(
                                                fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)),
                                                not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))),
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
                [("n1", B.nat()), ("s3", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k2_1", B.nat()), ("y", B.nat())],
                lambda n1, s3, q, c0_1, k2_1, y: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hc0_le", pr.nat_le(c0_1, B.succ(s3)),
                        lambda hc0_le: B.lam(
                            "hk2_le", pr.nat_le(k2_1, B.succ(s3)),
                            lambda hk2_le: B.lam(
                                "hne", not_f(B.idf(B.nat(), c0_1, k2_1)),
                                lambda hne: B.lam(
                                    "hwq", B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2)),
                                    lambda hwq: B.lam(
                                        "hg0q", B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)),
                                        lambda hg0q: B.lam(
                                            "hc0w", or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))),
                                            lambda hc0w: B.lam(
                                                "hk2q", fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)),
                                                lambda hk2q: (
                                                    lambda s, tw0, wq: B.lam(
                                                        "hyq", B.idf(B.nat(), y, wq),
                                                        lambda hyq: B.app(
                                                            B.const(pr.nat_not_succ_le_zero_d), B.zero(),
                                                            B.app(
                                                                B.const(pr.nat_le_pred_both_d), B.nat_lit(1), B.zero(),
                                                                B.app(
                                                                    B.const(pr.nat_le_pred_both_d), B.nat_lit(2), B.nat_lit(1),
                                                                    pr.transport(
                                                                        B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(3), u)),
                                                                        fg.wcnt(B.fst(C), s, wq), B.nat_lit(2), hwq,
                                                                        B.app(
                                                                            B.const(e3.d_wcnt_3readers_0ab), B.fst(C), s, wq, B.succ(c0_1), B.succ(k2_1),
                                                                            pair_f(
                                                                                and_f(and_f(pr.nat_le(B.nat_lit(1), B.succ(c0_1)), pr.nat_lt(B.succ(c0_1), s)), and_f(and_f(pr.nat_le(B.nat_lit(1), B.succ(k2_1)), pr.nat_lt(B.succ(k2_1), s)), not_f(B.idf(B.nat(), B.succ(c0_1), B.succ(k2_1))))),
                                                                                and_f(fg.reads_w(B.app(B.fst(C), B.zero()), wq), and_f(fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), wq), fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), wq))),
                                                                                pair_f(and_f(pr.nat_le(B.nat_lit(1), B.succ(c0_1)), pr.nat_lt(B.succ(c0_1), s)), and_f(and_f(pr.nat_le(B.nat_lit(1), B.succ(k2_1)), pr.nat_lt(B.succ(k2_1), s)), not_f(B.idf(B.nat(), B.succ(c0_1), B.succ(k2_1)))), pair_f(pr.nat_le(B.nat_lit(1), B.succ(c0_1)), pr.nat_lt(B.succ(c0_1), s), B.pair(pr.nat_le(B.nat_lit(1), B.succ(c0_1)), c0_1, B.refl_f(B.nat(), B.succ(c0_1))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), c0_1, B.succ(s3), pr.nat_le_const(2, 2), hc0_le)), pair_f(and_f(pr.nat_le(B.nat_lit(1), B.succ(k2_1)), pr.nat_lt(B.succ(k2_1), s)), not_f(B.idf(B.nat(), B.succ(c0_1), B.succ(k2_1))), pair_f(pr.nat_le(B.nat_lit(1), B.succ(k2_1)), pr.nat_lt(B.succ(k2_1), s), B.pair(pr.nat_le(B.nat_lit(1), B.succ(k2_1)), k2_1, B.refl_f(B.nat(), B.succ(k2_1))), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), k2_1, B.succ(s3), pr.nat_le_const(2, 2), hk2_le)), B.lam("heq", B.idf(B.nat(), B.succ(c0_1), B.succ(k2_1)), lambda heq: B.app(hne, B.app(B.const(pr.nat_succ_inj), c0_1, k2_1, heq))))),
                                                                                pair_f(fg.reads_w(B.app(B.fst(C), B.zero()), wq), and_f(fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), wq), fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), wq)), inr_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), wq), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), wq), hg0q), pair_f(fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), wq), fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), wq), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), u)), y, wq, hyq, pr.or_elim(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0)), fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), y), B.lam("hl", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), lambda hl: inr_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.snd(hl))), B.lam("hr", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0)), lambda hr: inl_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.fst(hr))), hc0w)), hk2q)),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    )
                                                )(B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), q)),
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
        d_disp5_y_in = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C),
                                B.arrow(
                                    not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))),
                                    B.arrow(
                                        pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))))),
                                        B.arrow(
                                            pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))),
                                            pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C),
                                lambda hh: B.lam(
                                    "hynek1", not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))),
                                    lambda hynek1: B.lam(
                                        "hfo2c", pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))))),
                                        lambda hfo2c: B.lam(
                                            "hin", pr.nat_lt(y, pr.add(B.nat_lit(2), B.succ(n1))),
                                            lambda hin: (
                                                lambda n, s, twc, twk1, hidx, hg0, hwcnts, hc0y, hk12, goal_ty: pr.bool_cases_eq(
                                                    fg.has_fo2(B.fst(C), s, y), goal_ty,
                                                    lambda hnotfo2: B.app(
                                                        B.const(d_disp5_call_5aii), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C, hdn, ihn,
                                                        pair_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twc)), pr.nat_lt(y, pr.add(B.nat_lit(2), n))), hh, pair_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twc)), pr.nat_lt(y, pr.add(B.nat_lit(2), n)), hfo2c, hin)),
                                                    ),
                                                    lambda hfo2y: B.app(
                                                        B.const(d_disp5_call_p), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C, ihn,
                                                        pair_f(
                                                            disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C),
                                                            and_f(not_f(B.idf(B.nat(), y, twk1)), c_y_case_ty(n1, s3, c0_1, p, q, y, C)),
                                                            hh,
                                                            pair_f(
                                                                not_f(B.idf(B.nat(), y, twk1)),
                                                                c_y_case_ty(n1, s3, c0_1, p, q, y, C),
                                                                hynek1,
                                                                inr_f(
                                                                    pr.nat_le(fg.wcnt(B.fst(C), s, twc), B.nat_lit(1)),
                                                                    c_y_case_r_ty(n1, s3, q, y, C),
                                                                    inr_f(
                                                                        pr.nat_le(pr.add(B.nat_lit(2), n), y),
                                                                        and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), n)), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, y), T))),
                                                                        pair_f(
                                                                            pr.nat_lt(y, pr.add(B.nat_lit(2), n)),
                                                                            and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, y), T)),
                                                                            hin,
                                                                            pair_f(
                                                                                not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, y), T),
                                                                                B.app(B.const(d_disp5_mk_hyneq), n1, s3, q, c0_1, k2_1, y, C, B.fst(B.fst(hidx)), B.snd(B.snd(B.fst(hidx))), B.fst(B.snd(B.snd(hidx))), B.snd(B.fst(hwcnts)), B.snd(B.fst(hg0)), B.snd(hc0y), B.fst(B.snd(hk12))),
                                                                                hfo2y,
                                                                            ),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                )
                                            )(
                                                B.succ(n1), B.succ(B.succ(B.succ(s3))),
                                                pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))),
                                                pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))),
                                                B.snd(B.fst(B.fst(hh))), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))),
                                                B.fst(B.fst(B.snd(hh))), B.snd(B.fst(B.snd(hh))),
                                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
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
        d_disp5_y_not_k1 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C),
                                B.arrow(
                                    not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C),
                                lambda hh: B.lam(
                                    "hynek1", not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))),
                                    lambda hynek1: (
                                        lambda n, s, twc, twk1, goal_ty: pr.bool_cases_eq(
                                            ge.lt_b(B.nat_lit(1), fg.wcnt(B.fst(C), s, twc)), goal_ty,
                                            lambda hfo1: B.app(
                                                B.const(d_disp5_call_p), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C, ihn,
                                                pair_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), and_f(not_f(B.idf(B.nat(), y, twk1)), c_y_case_ty(n1, s3, c0_1, p, q, y, C)), hh, pair_f(not_f(B.idf(B.nat(), y, twk1)), c_y_case_ty(n1, s3, c0_1, p, q, y, C), hynek1, inl_f(pr.nat_le(fg.wcnt(B.fst(C), s, twc), B.nat_lit(1)), c_y_case_r_ty(n1, s3, q, y, C), B.app(B.const(ge.d_lt_b_false_le), B.nat_lit(1), fg.wcnt(B.fst(C), s, twc), hfo1)))),
                                            ),
                                            lambda hfo2c: pr.bool_cases_eq(
                                                ge.lt_b(y, pr.add(B.nat_lit(2), n)), goal_ty,
                                                lambda hgate: B.app(
                                                    B.const(d_disp5_call_p), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C, ihn,
                                                    pair_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), and_f(not_f(B.idf(B.nat(), y, twk1)), c_y_case_ty(n1, s3, c0_1, p, q, y, C)), hh, pair_f(not_f(B.idf(B.nat(), y, twk1)), c_y_case_ty(n1, s3, c0_1, p, q, y, C), hynek1, inr_f(pr.nat_le(fg.wcnt(B.fst(C), s, twc), B.nat_lit(1)), c_y_case_r_ty(n1, s3, q, y, C), inl_f(pr.nat_le(pr.add(B.nat_lit(2), n), y), and_f(pr.nat_lt(y, pr.add(B.nat_lit(2), n)), and_f(not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), q))), B.idf(B.bool_t(), fg.has_fo2(B.fst(C), s, y), T))), B.app(B.const(ge.d_lt_b_false_le), y, pr.add(B.nat_lit(2), n), hgate))))),
                                                ),
                                                lambda hin: B.app(
                                                    B.const(d_disp5_y_in), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C, hdn, ihn, hh, hynek1,
                                                    B.app(B.const(ge.d_lt_b_sound), B.nat_lit(1), fg.wcnt(B.fst(C), s, twc), hfo2c),
                                                    B.app(B.const(ge.d_lt_b_sound), y, pr.add(B.nat_lit(2), n), hin),
                                                ),
                                            ),
                                        )
                                    )(
                                        B.succ(n1), B.succ(B.succ(B.succ(s3))),
                                        pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(c0_1))),
                                        pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))),
                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp_branch5 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C),
                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C),
                                lambda hh: (
                                    lambda twk1, goal_ty: pr.or_elim(
                                        B.idf(B.nat(), y, twk1), not_f(B.idf(B.nat(), y, twk1)), goal_ty,
                                        B.lam("hyk1", B.idf(B.nat(), y, twk1), lambda hyk1: B.app(B.const(d_disp5_call_5bii), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C, ihn, pair_f(disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C), B.idf(B.nat(), y, twk1), hh, hyk1))),
                                        B.lam("hynek1", not_f(B.idf(B.nat(), y, twk1)), lambda hynek1: B.app(B.const(d_disp5_y_not_k1), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C, hdn, ihn, hh, hynek1)),
                                        B.app(B.const(pr.nat_eq_dec_d), y, twk1),
                                    )
                                )(
                                    pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Worker 2: `d_disp_b45_s3`: takes `s3` already unpacked (`s = succ(succ(succ s3))`), dispatches 4a -> 4b -> `d_disp_branch5`!
        d_disp45_s3_hh = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))), B.sort_f(0)),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: and_f(
                        and_f(
                            and_f(and_f(pr.nat_lt(p, B.succ(n1)), and_f(pr.nat_lt(q, B.succ(n1)), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1)))))),
                            and_f(
                                and_f(
                                    and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                    and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), dh0)))),
                                ),
                                and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))))),
                            ),
                        ),
                        and_f(
                            and_f(fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), and_f(fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)))),
                            and_f(e3.all_nondeg(B.succ(n1), B.succ(B.succ(B.succ(s3))), C), and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(B.succ(B.succ(s3))), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(B.succ(B.succ(s3))), C))))),
                        ),
                    ),
                ),
            ),
        )
        disp45_s3_hh = lambda d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C: B.app(B.const(d_disp45_s3_hh), d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C)
        d_disp45_pack_b5 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C),
                        B.arrow(
                            pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), B.nat_lit(1)),
                            B.arrow(
                                pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1)))), B.nat_lit(1)),
                                B.arrow(
                                    pr.nat_le(B.nat_lit(2), y),
                                    B.arrow(
                                        or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))),
                                        disp5_hh_ty(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f, C),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("y", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, y, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hh", disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C),
                        lambda hh: B.lam(
                            "hk1_le1", pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), B.nat_lit(1)),
                            lambda hk1_le1: B.lam(
                                "hk2_le1", pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1)))), B.nat_lit(1)),
                                lambda hk2_le1: B.lam(
                                    "hy_ge2", pr.nat_le(B.nat_lit(2), y),
                                    lambda hy_ge2: B.lam(
                                        "hc0_w", or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))),
                                        lambda hc0_w: (
                                            lambda n, s, tw0, twk1, twk2, hidx, hreads, hnd, hfc: pair_f(
                                                and_f(and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1)))))), and_f(and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), s, pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), tw0)))))),
                                                and_f(and_f(and_f(pr.nat_le(B.nat_lit(2), y), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0)))), and_f(and_f(fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), pr.nat_le(fg.wcnt(B.fst(C), s, twk1), B.nat_lit(1))), and_f(fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)), pr.nat_le(fg.wcnt(B.fst(C), s, twk2), B.nat_lit(1))))), and_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.succ(c0_1)))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), and_f(cc.computes(n, s, C, f), ut.all_live_from(B.zero(), n, s, C)))))),
                                                B.fst(hh),
                                                pair_f(
                                                    and_f(and_f(pr.nat_le(B.nat_lit(2), y), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0)))), and_f(and_f(fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), pr.nat_le(fg.wcnt(B.fst(C), s, twk1), B.nat_lit(1))), and_f(fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)), pr.nat_le(fg.wcnt(B.fst(C), s, twk2), B.nat_lit(1))))),
                                                    and_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.succ(c0_1)))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), and_f(cc.computes(n, s, C, f), ut.all_live_from(B.zero(), n, s, C))))),
                                                    pair_f(and_f(pr.nat_le(B.nat_lit(2), y), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0)))), and_f(and_f(fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), pr.nat_le(fg.wcnt(B.fst(C), s, twk1), B.nat_lit(1))), and_f(fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)), pr.nat_le(fg.wcnt(B.fst(C), s, twk2), B.nat_lit(1)))), pair_f(pr.nat_le(B.nat_lit(2), y), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), tw0))), hy_ge2, hc0_w), pair_f(and_f(fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), pr.nat_le(fg.wcnt(B.fst(C), s, twk1), B.nat_lit(1))), and_f(fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)), pr.nat_le(fg.wcnt(B.fst(C), s, twk2), B.nat_lit(1))), pair_f(fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), pr.nat_le(fg.wcnt(B.fst(C), s, twk1), B.nat_lit(1)), B.fst(B.snd(hreads)), hk1_le1), pair_f(fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)), pr.nat_le(fg.wcnt(B.fst(C), s, twk2), B.nat_lit(1)), B.snd(B.snd(hreads)), hk2_le1))),
                                                    pair_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.succ(c0_1)))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), and_f(cc.computes(n, s, C, f), ut.all_live_from(B.zero(), n, s, C)))), B.snd(B.snd(B.app(hnd, B.succ(c0_1), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), c0_1, B.succ(s3), pr.nat_le_const(2, 2), B.fst(B.fst(hidx)))))), hfc),
                                                ),
                                            )
                                        )(B.succ(n1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1))), B.snd(B.fst(B.fst(hh))), B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh)))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp45_to_b5 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C), and_f(pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), B.nat_lit(1)), pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1)))), B.nat_lit(1)))),
                                B.arrow(
                                    B.sigma("y", B.nat(), lambda y: and_f(and_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "arg", and_f(disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C), and_f(pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), B.nat_lit(1)), pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1)))), B.nat_lit(1)))),
                                lambda arg: B.lam(
                                    "py", B.sigma("y", B.nat(), lambda y: and_f(and_f(pr.nat_le(B.nat_lit(2), y), not_f(B.idf(B.nat(), y, pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), y), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))))),
                                    lambda py: B.app(
                                        B.const(d_disp_branch5), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, B.fst(py), f, C, hdn, ihn,
                                        B.app(B.const(d_disp45_pack_b5), d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, B.fst(py), f, C, B.fst(arg), B.fst(B.snd(arg)), B.snd(B.snd(arg)), B.fst(B.fst(B.snd(py))), B.snd(B.snd(py))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp45_to_b4 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("r", B.nat()), ("kr_1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, r, kr_1, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(
                                    and_f(and_f(pr.nat_lt(r, B.succ(n1)), pr.nat_le(kr_1, B.succ(s3))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), r)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(kr_1)))))))),
                                    and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(B.succ(B.succ(s3))), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(B.succ(B.succ(s3))), C)))),
                                ),
                                B.arrow(
                                    B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.succ(B.succ(kr_1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(kr_1)))), c))))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("r", B.nat()), ("kr_1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, r, kr_1, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "arg", and_f(and_f(and_f(pr.nat_lt(r, B.succ(n1)), pr.nat_le(kr_1, B.succ(s3))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), r)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(kr_1)))))))), and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(B.succ(B.succ(s3))), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(B.succ(B.succ(s3))), C))))),
                                lambda arg: B.lam(
                                    "pfix", B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.succ(B.succ(kr_1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(kr_1)))), c))))),
                                    lambda pfix: (
                                        lambda n, s, tw0, twkr: B.app(
                                            B.const(e3.d_branch4_sym), d, n1, A, D, B.succ(s3), r, kr_1, B.fst(pfix), B.fst(B.snd(pfix)), f, C, hdn, ihn,
                                            pair_f(
                                                and_f(and_f(pr.nat_lt(r, n), pr.nat_le(kr_1, B.succ(s3))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), r)), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), B.fst(pfix)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(B.succ(kr_1)), twkr), B.fst(B.snd(pfix))))))),
                                                and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twkr))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), and_f(cc.computes(n, s, C, f), ut.all_live_from(B.zero(), n, s, C))))),
                                                pair_f(and_f(pr.nat_lt(r, n), pr.nat_le(kr_1, B.succ(s3))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), r)), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), B.fst(pfix)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(B.succ(kr_1)), twkr), B.fst(B.snd(pfix)))))), B.fst(B.fst(arg)), pair_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), r)), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, r), B.fst(pfix)), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.succ(B.succ(kr_1)), twkr), B.fst(B.snd(pfix))))), B.fst(B.snd(B.fst(arg))), B.snd(B.snd(pfix)))),
                                                pair_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twkr))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), and_f(cc.computes(n, s, C, f), ut.all_live_from(B.zero(), n, s, C)))), B.snd(B.snd(B.fst(arg))), B.snd(arg)),
                                            ),
                                        )
                                    )(B.succ(n1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(kr_1)))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp45_call_b5 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C),
                                B.arrow(
                                    pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), B.nat_lit(1)),
                                    B.arrow(
                                        pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1)))), B.nat_lit(1)),
                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C),
                                lambda hh: B.lam(
                                    "hk1", pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1)))), B.nat_lit(1)),
                                    lambda hk1: B.lam(
                                        "hk2", pr.nat_le(fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1)))), B.nat_lit(1)),
                                        lambda hk2: (
                                            lambda s, tw0, twk1, twk2, hidx, hreads, hnd: (
                                                lambda hnd_c0: B.app(
                                                    B.const(d_disp45_to_b5), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C, hdn, ihn,
                                                    pair_f(disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C), and_f(pr.nat_le(fg.wcnt(B.fst(C), s, twk1), B.nat_lit(1)), pr.nat_le(fg.wcnt(B.fst(C), s, twk2), B.nat_lit(1))), hh, pair_f(pr.nat_le(fg.wcnt(B.fst(C), s, twk1), B.nat_lit(1)), pr.nat_le(fg.wcnt(B.fst(C), s, twk2), B.nat_lit(1)), hk1, hk2)),
                                                    B.app(B.const(d_other_wire_of_reads), B.app(B.fst(C), B.succ(c0_1)), tw0, pair_f(and_f(pr.nat_le(B.nat_lit(2), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1))))), and_f(pr.nat_le(B.nat_lit(2), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1))))), not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))))))), fg.reads_w(B.app(B.fst(C), B.succ(c0_1)), tw0), pair_f(pr.nat_le(B.nat_lit(2), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1))))), and_f(pr.nat_le(B.nat_lit(2), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1))))), not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1))))))), B.fst(B.fst(hnd_c0)), pair_f(pr.nat_le(B.nat_lit(2), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1))))), not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.succ(c0_1)))), B.snd(B.snd(B.app(B.fst(C), B.succ(c0_1)))))), B.snd(B.fst(hnd_c0)), B.fst(B.snd(hnd_c0)))), B.fst(hreads))),
                                                )
                                            )(B.app(hnd, B.succ(c0_1), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), c0_1, B.succ(s3), pr.nat_le_const(2, 2), B.fst(B.fst(hidx)))))
                                        )(B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1))), B.snd(B.fst(B.fst(hh))), B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh)))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp45_call_b4_p = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C),
                                B.arrow(
                                    pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C),
                                lambda hh: B.lam(
                                    "hk1_ge2", pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))))),
                                    lambda hk1_ge2: (
                                        lambda n, s, tw0, twk1, hpq, hidx, hg0, hwcnts, hreads, hnd, hfc: B.app(
                                            B.const(d_disp45_to_b4), d, n1, A, D, s3, p, k1_1, f, C, hdn, ihn,
                                            pair_f(and_f(and_f(pr.nat_lt(p, n), pr.nat_le(k1_1, B.succ(s3))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twk1))))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), and_f(cc.computes(n, s, C, f), ut.all_live_from(B.zero(), n, s, C)))), pair_f(and_f(pr.nat_lt(p, n), pr.nat_le(k1_1, B.succ(s3))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twk1)))), pair_f(pr.nat_lt(p, n), pr.nat_le(k1_1, B.succ(s3)), B.fst(hpq), B.fst(B.snd(B.fst(hidx)))), pair_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), p)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twk1))), inl_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.fst(B.fst(hg0))), pair_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twk1)), B.fst(B.snd(hwcnts)), hk1_ge2))), hfc),
                                            B.app(B.const(d_u2_gate_fix), n, B.fst(C), B.succ(k1_1), p, pair_f(pr.nat_lt(p, n), and_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.succ(k1_1)))), fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p))), B.fst(hpq), pair_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.succ(k1_1)))), fg.reads_w(B.app(B.fst(C), B.succ(k1_1)), pr.add(B.nat_lit(2), p)), B.snd(B.snd(B.app(hnd, B.succ(k1_1), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), k1_1, B.succ(s3), pr.nat_le_const(2, 2), B.fst(B.snd(B.fst(hidx))))))), B.fst(B.snd(hreads))))),
                                        )
                                    )(B.succ(n1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))), B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh)))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp45_call_b4_q = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C),
                                B.arrow(
                                    pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1))))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C),
                                lambda hh: B.lam(
                                    "hk2_ge2", pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1))))),
                                    lambda hk2_ge2: (
                                        lambda n, s, tw0, twk2, hpq, hidx, hg0, hwcnts, hreads, hnd, hfc: B.app(
                                            B.const(d_disp45_to_b4), d, n1, A, D, s3, q, k2_1, f, C, hdn, ihn,
                                            pair_f(and_f(and_f(pr.nat_lt(q, n), pr.nat_le(k2_1, B.succ(s3))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twk2))))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), and_f(cc.computes(n, s, C, f), ut.all_live_from(B.zero(), n, s, C)))), pair_f(and_f(pr.nat_lt(q, n), pr.nat_le(k2_1, B.succ(s3))), and_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twk2)))), pair_f(pr.nat_lt(q, n), pr.nat_le(k2_1, B.succ(s3)), B.fst(B.snd(hpq)), B.snd(B.snd(B.fst(hidx)))), pair_f(fg.reads_w(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), q)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twk2))), inr_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)), B.snd(B.fst(hg0))), pair_f(B.idf(B.nat(), fg.wcnt(B.fst(C), s, tw0), B.nat_lit(1)), pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), s, twk2)), B.fst(B.snd(hwcnts)), hk2_ge2))), hfc),
                                            B.app(B.const(d_u2_gate_fix), n, B.fst(C), B.succ(k2_1), q, pair_f(pr.nat_lt(q, n), and_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.succ(k2_1)))), fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q))), B.fst(B.snd(hpq)), pair_f(hm.u2_nondeg_ty(B.fst(B.app(B.fst(C), B.succ(k2_1)))), fg.reads_w(B.app(B.fst(C), B.succ(k2_1)), pr.add(B.nat_lit(2), q)), B.snd(B.snd(B.app(hnd, B.succ(k2_1), B.app(B.const(pr.nat_le_mono_add_d), B.nat_lit(2), B.nat_lit(2), k2_1, B.succ(s3), pr.nat_le_const(2, 2), B.snd(B.snd(B.fst(hidx))))))), B.snd(B.snd(hreads))))),
                                        )
                                    )(B.succ(n1), B.succ(B.succ(B.succ(s3))), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1))), B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh)))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp_b45_s3 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C),
                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", disp45_s3_hh(d, n1, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C),
                                lambda hh: (
                                    lambda s, twk1, twk2, goal_ty: pr.bool_cases_eq(
                                        ge.lt_b(B.nat_lit(1), fg.wcnt(B.fst(C), s, twk1)), goal_ty,
                                        lambda hk1_le1: pr.bool_cases_eq(
                                            ge.lt_b(B.nat_lit(1), fg.wcnt(B.fst(C), s, twk2)), goal_ty,
                                            lambda hk2_le1: B.app(
                                                B.const(d_disp45_call_b5), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C, hdn, ihn, hh,
                                                B.app(B.const(ge.d_lt_b_false_le), B.nat_lit(1), fg.wcnt(B.fst(C), s, twk1), hk1_le1),
                                                B.app(B.const(ge.d_lt_b_false_le), B.nat_lit(1), fg.wcnt(B.fst(C), s, twk2), hk2_le1),
                                            ),
                                            lambda hk2_ge2: B.app(
                                                B.const(d_disp45_call_b4_q), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C, hdn, ihn, hh,
                                                B.app(B.const(ge.d_lt_b_sound), B.nat_lit(1), fg.wcnt(B.fst(C), s, twk2), hk2_ge2),
                                            ),
                                        ),
                                        lambda hk1_ge2: B.app(
                                            B.const(d_disp45_call_b4_p), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C, hdn, ihn, hh,
                                            B.app(B.const(ge.d_lt_b_sound), B.nat_lit(1), fg.wcnt(B.fst(C), s, twk1), hk1_ge2),
                                        ),
                                    )
                                )(
                                    B.succ(B.succ(B.succ(s3))),
                                    pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k1_1))),
                                    pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.succ(k2_1))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Worker 3: `d_disp_b345`: checks `c0 == k1` (3a-1), `c0 == k2` (3a-2), `k1 == k2` (3b), else unpacks `s1 = succ(succ s3)` and calls `d_disp_b45_s3`!
        d_disp345_hh = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(s1)), B.sort_f(0)),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: and_f(
                        and_f(
                            and_f(and_f(pr.nat_lt(p, B.succ(n1)), and_f(pr.nat_lt(q, B.succ(n1)), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(pr.nat_le(B.nat_lit(1), k2), pr.nat_lt(k2, B.succ(s1)))))),
                            and_f(
                                and_f(
                                    and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                    and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), dh0)))),
                                ),
                                and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1)), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), B.succ(n1)))))))),
                            ),
                        ),
                        and_f(
                            and_f(fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), and_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k2), pr.add(B.nat_lit(2), q)))),
                            and_f(e3.all_nondeg(B.succ(n1), B.succ(s1), C), and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(s1), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(s1), C))))),
                        ),
                    ),
                ),
            ),
        )
        disp345_hh = lambda d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C: B.app(B.const(d_disp345_hh), d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C)
        d_disp345_b3a1 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            B.arrow(
                                and_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), B.idf(B.nat(), c0, k1)),
                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "arg", and_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), B.idf(B.nat(), c0, k1)),
                                lambda arg: (
                                    lambda n, wp, wn, tw0, g0, hh, hck1: (
                                        lambda hpq, hidx, hg0, hwcnts, hreads, hnd, hfc: B.app(
                                            B.const(e3.d_branch3a_sym), d, n, pr.add(A, B.nat_lit(17)), D, s1, p, q, c0, B.fst(g0), f, C, ihs,
                                            pair_f(
                                                and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(B.app(B.const(cc.basis_u2_d), B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wn)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wn), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wp)))))),
                                                and_f(and_f(fg.reads_w(g0, wp), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn))))), and_f(hm.is_h2mixed(d, n, f), and_f(hm.is_2mixed(n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f))))),
                                                pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(B.app(B.const(cc.basis_u2_d), B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wn)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wn), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wp))))), hpq, pair_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(B.app(B.const(cc.basis_u2_d), B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wn)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wn), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wp)))), B.fst(hidx), pair_f(and_f(B.app(B.const(cc.basis_u2_d), B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q))))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wn)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wn), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wp))), pair_f(B.app(B.const(cc.basis_u2_d), B.fst(g0)), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q)))), B.app(B.fst(B.snd(hfc)), B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1)))), B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q)), B.app(B.const(e3.d_eval_table_at), n, B.fst(C), x, B.zero()), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, u), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0))))), B.fst(B.snd(g0)), wp, B.fst(B.fst(hg0))), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(B.const(cc.eval_init_d), x, u))), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q), B.snd(B.fst(hg0))))))), B.app(B.const(d_two_reads_eq_pair), B.app(B.fst(C), c0), wp, wn, pair_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), B.snd(B.snd(B.app(B.fst(C), c0))))), not_f(B.idf(B.nat(), wp, wn))), and_f(fg.reads_w(B.app(B.fst(C), c0), wp), fg.reads_w(B.app(B.fst(C), c0), wn)), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), B.snd(B.snd(B.app(B.fst(C), c0))))), not_f(B.idf(B.nat(), wp, wn)), B.fst(B.snd(B.app(hnd, c0, B.snd(B.fst(hidx))))), B.lam("h", B.idf(B.nat(), wp, wn), lambda h: B.app(B.const(ge.d_lt_ne), p, n, B.fst(hpq), B.app(B.const(d_nat_add_cancel_l), B.nat_lit(2), p, n, h)))), pair_f(fg.reads_w(B.app(B.fst(C), c0), wp), fg.reads_w(B.app(B.fst(C), c0), wn), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(B.fst(C), u), wp)), k1, c0, pr.sym(B.nat(), c0, k1, hck1), B.fst(B.snd(hreads))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(B.fst(C), c0), u)), tw0, wn, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)), B.fst(hreads)))))))),
                                                pair_f(and_f(fg.reads_w(g0, wp), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn))))), and_f(hm.is_h2mixed(d, n, f), and_f(hm.is_2mixed(n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f)))), pair_f(fg.reads_w(g0, wp), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn)))), inl_f(B.idf(B.nat(), B.fst(B.snd(g0)), wp), B.idf(B.nat(), B.snd(B.snd(g0)), wp), B.fst(B.fst(hg0))), pair_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn))), pair_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1)), B.fst(B.fst(hwcnts)), pr.trans(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), fg.wcnt(B.fst(C), B.succ(s1), tw0), B.nat_lit(1), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: fg.wcnt(B.fst(C), B.succ(s1), u)), wn, tw0, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), n, pr.add(n, B.zero()), pr.sym(B.nat(), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)))), B.fst(B.snd(hwcnts)))), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn)), B.fst(B.snd(B.snd(hwcnts))), B.snd(B.snd(B.snd(B.snd(hwcnts))))))), pair_f(hm.is_h2mixed(d, n, f), and_f(hm.is_2mixed(n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f))), B.fst(hfc), pair_f(hm.is_2mixed(n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f)), B.app(B.const(ut.d_h2mixed_to_2mixed), d, n, f, pair_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n), B.fst(hdn), B.app(B.const(pr.nat_le_succ_r_d), d, n1, B.snd(hdn))), B.fst(hfc)), pair_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f), B.fst(B.snd(hfc)), B.fst(B.snd(B.snd(hfc))))))),
                                            ),
                                        )
                                    )(B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh))))
                                )(B.succ(n1), pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), B.succ(n1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.app(B.fst(C), B.zero()), B.fst(arg), B.snd(arg)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp345_b3a2 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            B.arrow(
                                and_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), B.idf(B.nat(), c0, k2)),
                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "arg", and_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), B.idf(B.nat(), c0, k2)),
                                lambda arg: (
                                    lambda n, wp, wq, wn, tw0, g0, hh, hck2: (
                                        lambda hpq, hidx, hg0, hwcnts, hreads, hnd, hfc: B.app(
                                            B.const(e3.d_branch3a_sym), d, n, pr.add(A, B.nat_lit(17)), D, s1, q, p, c0, e3.swap_op(B.fst(g0)), f, C, ihs,
                                            pair_f(
                                                and_f(and_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(B.app(B.const(cc.basis_u2_d), e3.swap_op(B.fst(g0))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), e3.swap_op(B.fst(g0)), B.app(x, q), B.app(x, p))))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wq), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wn)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wn), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wq)))))),
                                                and_f(and_f(fg.reads_w(g0, wq), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wq), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wq)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn))))), and_f(hm.is_h2mixed(d, n, f), and_f(hm.is_2mixed(n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f))))),
                                                pair_f(and_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(B.app(B.const(cc.basis_u2_d), e3.swap_op(B.fst(g0))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), e3.swap_op(B.fst(g0)), B.app(x, q), B.app(x, p))))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wq), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wn)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wn), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wq))))), pair_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p))), B.fst(B.snd(hpq)), pair_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)), B.fst(hpq), B.lam("h", B.idf(B.nat(), q, p), lambda h: B.app(B.snd(B.snd(hpq)), pr.sym(B.nat(), q, p, h))))), pair_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(B.app(B.const(cc.basis_u2_d), e3.swap_op(B.fst(g0))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), e3.swap_op(B.fst(g0)), B.app(x, q), B.app(x, p))))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wq), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wn)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wn), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wq)))), B.fst(hidx), pair_f(and_f(B.app(B.const(cc.basis_u2_d), e3.swap_op(B.fst(g0))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), e3.swap_op(B.fst(g0)), B.app(x, q), B.app(x, p))))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wq), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wn)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), wn), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), c0))), wq))), pair_f(B.app(B.const(cc.basis_u2_d), e3.swap_op(B.fst(g0))), B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), e3.swap_op(B.fst(g0)), B.app(x, q), B.app(x, p)))), B.app(B.const(e3.d_swap_op_u2), B.fst(g0), B.app(B.fst(B.snd(hfc)), B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1))))), B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q)), B.app(B.const(cc.eval_b2), e3.swap_op(B.fst(g0)), B.app(x, q), B.app(x, p)), pr.trans(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q)), B.app(B.const(e3.d_eval_table_at), n, B.fst(C), x, B.zero()), pr.trans(B.bool_t(), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, B.fst(B.snd(g0))), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0)))), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q)), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_b2), B.fst(g0), B.app(B.const(cc.eval_init_d), x, u), B.app(B.const(cc.eval_init_d), x, B.snd(B.snd(g0))))), B.fst(B.snd(g0)), wp, B.fst(B.fst(hg0))), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(B.const(cc.eval_init_d), x, u))), B.snd(B.snd(g0)), wq, B.snd(B.fst(hg0))))), pr.sym(B.bool_t(), B.app(B.const(cc.eval_b2), e3.swap_op(B.fst(g0)), B.app(x, q), B.app(x, p)), B.app(B.const(cc.eval_b2), B.fst(g0), B.app(x, p), B.app(x, q)), B.app(B.const(e3.d_swap_op_eval), B.fst(g0), B.app(x, q), B.app(x, p)))))), B.app(B.const(d_two_reads_eq_pair), B.app(B.fst(C), c0), wq, wn, pair_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), B.snd(B.snd(B.app(B.fst(C), c0))))), not_f(B.idf(B.nat(), wq, wn))), and_f(fg.reads_w(B.app(B.fst(C), c0), wq), fg.reads_w(B.app(B.fst(C), c0), wn)), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), c0))), B.snd(B.snd(B.app(B.fst(C), c0))))), not_f(B.idf(B.nat(), wq, wn)), B.fst(B.snd(B.app(hnd, c0, B.snd(B.fst(hidx))))), B.lam("h", B.idf(B.nat(), wq, wn), lambda h: B.app(B.const(ge.d_lt_ne), q, n, B.fst(B.snd(hpq)), B.app(B.const(d_nat_add_cancel_l), B.nat_lit(2), q, n, h)))), pair_f(fg.reads_w(B.app(B.fst(C), c0), wq), fg.reads_w(B.app(B.fst(C), c0), wn), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(B.fst(C), u), wq)), k2, c0, pr.sym(B.nat(), c0, k2, hck2), B.snd(B.snd(hreads))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(B.fst(C), c0), u)), tw0, wn, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)), B.fst(hreads)))))))),
                                                pair_f(and_f(fg.reads_w(g0, wq), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wq), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wq)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn))))), and_f(hm.is_h2mixed(d, n, f), and_f(hm.is_2mixed(n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f)))), pair_f(fg.reads_w(g0, wq), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wq), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wq)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn)))), inr_f(B.idf(B.nat(), B.fst(B.snd(g0)), wq), B.idf(B.nat(), B.snd(B.snd(g0)), wq), B.snd(B.fst(hg0))), pair_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wq), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wq)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn))), pair_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wq), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), B.nat_lit(1)), B.snd(B.fst(hwcnts)), pr.trans(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wn), fg.wcnt(B.fst(C), B.succ(s1), tw0), B.nat_lit(1), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: fg.wcnt(B.fst(C), B.succ(s1), u)), wn, tw0, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), n, pr.add(n, B.zero()), pr.sym(B.nat(), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)))), B.fst(B.snd(hwcnts)))), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wq)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn)), B.fst(B.snd(B.snd(B.snd(hwcnts)))), B.snd(B.snd(B.snd(B.snd(hwcnts))))))), pair_f(hm.is_h2mixed(d, n, f), and_f(hm.is_2mixed(n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f))), B.fst(hfc), pair_f(hm.is_2mixed(n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f)), B.app(B.const(ut.d_h2mixed_to_2mixed), d, n, f, pair_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n), B.fst(hdn), B.app(B.const(pr.nat_le_succ_r_d), d, n1, B.snd(hdn))), B.fst(hfc)), pair_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(n, B.succ(s1), C, f), B.fst(B.snd(hfc)), B.fst(B.snd(B.snd(hfc))))))),
                                            ),
                                        )
                                    )(B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh))))
                                )(B.succ(n1), pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), q), pr.add(B.nat_lit(2), B.succ(n1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.app(B.fst(C), B.zero()), B.fst(arg), B.snd(arg)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp345_b3b = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            and_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), B.idf(B.nat(), k1, k2)),
                            B.empty(),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "arg", and_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), B.idf(B.nat(), k1, k2)),
                            lambda arg: (
                                lambda n, wp, wq, g0, hh, hk12: (
                                    lambda hpq, hidx, hg0, hwcnts, hreads, hnd, hfc: B.app(
                                        B.const(e3.d_branch3b), n, s1, p, q, k1, f, C,
                                        pair_f(
                                            and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), wp), and_f(B.idf(B.nat(), B.snd(B.snd(g0)), wq), hm.u2_nondeg_ty(B.fst(g0)))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), wq)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), wq), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), wp)))))),
                                            and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wq), B.nat_lit(2))), and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wq))), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)))),
                                            pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), wp), and_f(B.idf(B.nat(), B.snd(B.snd(g0)), wq), hm.u2_nondeg_ty(B.fst(g0)))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), wq)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), wq), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), wp))))), hpq, pair_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), wp), and_f(B.idf(B.nat(), B.snd(B.snd(g0)), wq), hm.u2_nondeg_ty(B.fst(g0)))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), wq)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), wq), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), wp)))), B.fst(B.snd(hidx)), pair_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), wp), and_f(B.idf(B.nat(), B.snd(B.snd(g0)), wq), hm.u2_nondeg_ty(B.fst(g0)))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), wq)), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), wq), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), k1))), wp))), pair_f(B.idf(B.nat(), B.fst(B.snd(g0)), wp), and_f(B.idf(B.nat(), B.snd(B.snd(g0)), wq), hm.u2_nondeg_ty(B.fst(g0))), B.fst(B.fst(hg0)), pair_f(B.idf(B.nat(), B.snd(B.snd(g0)), wq), hm.u2_nondeg_ty(B.fst(g0)), B.snd(B.fst(hg0)), B.snd(B.snd(B.app(hnd, B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1)))))))), B.app(B.const(d_two_reads_eq_pair), B.app(B.fst(C), k1), wp, wq, pair_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), B.snd(B.snd(B.app(B.fst(C), k1))))), not_f(B.idf(B.nat(), wp, wq))), and_f(fg.reads_w(B.app(B.fst(C), k1), wp), fg.reads_w(B.app(B.fst(C), k1), wq)), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), k1))), B.snd(B.snd(B.app(B.fst(C), k1))))), not_f(B.idf(B.nat(), wp, wq)), B.fst(B.snd(B.app(hnd, k1, B.snd(B.fst(B.snd(hidx)))))), B.lam("h", B.idf(B.nat(), wp, wq), lambda h: B.app(B.snd(B.snd(hpq)), B.app(B.const(d_nat_add_cancel_l), B.nat_lit(2), p, q, h)))), pair_f(fg.reads_w(B.app(B.fst(C), k1), wp), fg.reads_w(B.app(B.fst(C), k1), wq), B.fst(B.snd(hreads)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(B.fst(C), u), wq)), k2, k1, pr.sym(B.nat(), k1, k2, hk12), B.snd(B.snd(hreads))))))))),
                                            pair_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), wq), B.nat_lit(2))), and_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wq))), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))), B.fst(hwcnts), pair_f(and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wq))), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), wp)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wq)), B.fst(B.snd(B.snd(hwcnts))), B.fst(B.snd(B.snd(B.snd(hwcnts))))), pair_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f), B.app(B.const(ut.d_h2mixed_to_2mixed), d, n, f, pair_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n), B.fst(hdn), B.app(B.const(pr.nat_le_succ_r_d), d, n1, B.snd(hdn))), B.fst(hfc)), B.fst(B.snd(B.snd(hfc)))))),
                                        ),
                                    )
                                )(B.fst(B.fst(B.fst(hh))), B.snd(B.fst(B.fst(hh))), B.fst(B.snd(B.fst(hh))), B.snd(B.snd(B.fst(hh))), B.fst(B.snd(hh)), B.fst(B.snd(B.snd(hh))), B.snd(B.snd(B.snd(hh))))
                            )(B.succ(n1), pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), q), B.app(B.fst(C), B.zero()), B.fst(arg), B.snd(arg)),
                        ),
                    ),
                ),
            ),
        )
        d_disp345_s3_pack = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0, k1, k2, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.pi(
                    "Cs", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda Cs: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                disp345_hh(d, n1, B.succ(B.succ(s3)), p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, Cs),
                                B.arrow(
                                    and_f(
                                        and_f(B.idf(B.nat(), B.succ(c0_1), c0), and_f(B.idf(B.nat(), B.succ(k1_1), k1), B.idf(B.nat(), B.succ(k2_1), k2))),
                                        and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1))))),
                                    ),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(s3)))), fg.fge2(B.succ(n1), B.succ(B.succ(B.succ(s3))), B.fst(Cs))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s3", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s3, p, q, c0, k1, k2, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.lam(
                    "Cs", cc.circuit_ty(B.succ(n1), B.succ(B.succ(B.succ(s3)))),
                    lambda Cs: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hhs", disp345_hh(d, n1, B.succ(B.succ(s3)), p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, Cs),
                                lambda hhs: B.lam(
                                    "heq", and_f(and_f(B.idf(B.nat(), B.succ(c0_1), c0), and_f(B.idf(B.nat(), B.succ(k1_1), k1), B.idf(B.nat(), B.succ(k2_1), k2))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1)))))),
                                    lambda heq: (
                                        lambda n, wp, wq, wn, tw0, hc0_eq, hk1_eq, hk2_eq: B.app(
                                            B.const(d_disp_b45_s3), d, n1, A, D, s3, p, q, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, Cs, hdn, ihn,
                                            pair_f(
                                                and_f(and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1)))))), and_f(and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cs), B.zero()))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cs), B.zero()))), wq)), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(Cs), x, B.nat_lit(1), tw0), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(Cs), x, B.nat_lit(1), tw0), dh0))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), wq), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), tw0), B.nat_lit(1)), not_f(B.idf(B.nat(), B.fst(B.snd(Cs)), tw0)))))),
                                                and_f(and_f(fg.reads_w(B.app(B.fst(Cs), B.succ(c0_1)), tw0), and_f(fg.reads_w(B.app(B.fst(Cs), B.succ(k1_1)), wp), fg.reads_w(B.app(B.fst(Cs), B.succ(k2_1)), wq))), and_f(e3.all_nondeg(n, B.succ(B.succ(B.succ(s3))), Cs), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), Cs), and_f(cc.computes(n, B.succ(B.succ(B.succ(s3))), Cs, f), ut.all_live_from(B.zero(), n, B.succ(B.succ(B.succ(s3))), Cs)))))),
                                                pair_f(
                                                    and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1)))))),
                                                    and_f(and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cs), B.zero()))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cs), B.zero()))), wq)), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(Cs), x, B.nat_lit(1), tw0), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(Cs), x, B.nat_lit(1), tw0), dh0))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), wq), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), tw0), B.nat_lit(1)), not_f(B.idf(B.nat(), B.fst(B.snd(Cs)), tw0))))),
                                                    pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1))))), B.fst(B.fst(B.fst(hhs))), B.snd(heq)),
                                                    pair_f(and_f(and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(Cs), B.zero()))), wp), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(Cs), B.zero()))), wq)), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(Cs), x, B.nat_lit(1), tw0), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(Cs), x, B.nat_lit(1), tw0), dh0))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), wq), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), tw0), B.nat_lit(1)), not_f(B.idf(B.nat(), B.fst(B.snd(Cs)), tw0)))), B.fst(B.snd(B.fst(hhs))), pair_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), wp), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), wq), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), tw0), B.nat_lit(1)), not_f(B.idf(B.nat(), B.fst(B.snd(Cs)), tw0))), B.fst(B.snd(B.snd(B.fst(hhs)))), pair_f(B.idf(B.nat(), fg.wcnt(B.fst(Cs), B.succ(B.succ(B.succ(s3))), tw0), B.nat_lit(1)), not_f(B.idf(B.nat(), B.fst(B.snd(Cs)), tw0)), B.fst(B.snd(B.snd(B.snd(B.fst(hhs))))), B.lam("heq2", B.idf(B.nat(), B.fst(B.snd(Cs)), tw0), lambda heq2: B.app(B.snd(B.snd(B.snd(B.snd(B.snd(B.snd(B.fst(hhs))))))), pr.trans(B.nat(), B.fst(B.snd(Cs)), tw0, wn, heq2, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)))))))),
                                                ),
                                                pair_f(and_f(fg.reads_w(B.app(B.fst(Cs), B.succ(c0_1)), tw0), and_f(fg.reads_w(B.app(B.fst(Cs), B.succ(k1_1)), wp), fg.reads_w(B.app(B.fst(Cs), B.succ(k2_1)), wq))), and_f(e3.all_nondeg(n, B.succ(B.succ(B.succ(s3))), Cs), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), Cs), and_f(cc.computes(n, B.succ(B.succ(B.succ(s3))), Cs, f), ut.all_live_from(B.zero(), n, B.succ(B.succ(B.succ(s3))), Cs))))), pair_f(fg.reads_w(B.app(B.fst(Cs), B.succ(c0_1)), tw0), and_f(fg.reads_w(B.app(B.fst(Cs), B.succ(k1_1)), wp), fg.reads_w(B.app(B.fst(Cs), B.succ(k2_1)), wq)), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(B.fst(Cs), u), tw0)), c0, B.succ(c0_1), pr.sym(B.nat(), B.succ(c0_1), c0, hc0_eq), B.fst(B.fst(B.snd(hhs)))), pair_f(fg.reads_w(B.app(B.fst(Cs), B.succ(k1_1)), wp), fg.reads_w(B.app(B.fst(Cs), B.succ(k2_1)), wq), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(B.fst(Cs), u), wp)), k1, B.succ(k1_1), pr.sym(B.nat(), B.succ(k1_1), k1, hk1_eq), B.fst(B.snd(B.fst(B.snd(hhs))))), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: fg.reads_w(B.app(B.fst(Cs), u), wq)), k2, B.succ(k2_1), pr.sym(B.nat(), B.succ(k2_1), k2, hk2_eq), B.snd(B.snd(B.fst(B.snd(hhs))))))), B.snd(B.snd(hhs))),
                                            ),
                                        )
                                    )(B.succ(n1), pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), q), pr.add(B.nat_lit(2), B.succ(n1)), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.fst(B.fst(heq)), B.fst(B.snd(B.fst(heq))), B.snd(B.snd(B.fst(heq)))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp345_to_b45 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C),
                                B.arrow(
                                    B.sigma("s3", B.nat(), lambda s3: B.idf(B.nat(), s1, B.succ(B.succ(s3)))),
                                    B.arrow(
                                        and_f(
                                            and_f(B.idf(B.nat(), B.succ(c0_1), c0), and_f(B.idf(B.nat(), B.succ(k1_1), k1), B.idf(B.nat(), B.succ(k2_1), k2))),
                                            and_f(and_f(pr.nat_lt(c0_1, s1), and_f(pr.nat_lt(k1_1, s1), pr.nat_lt(k2_1, s1))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1))))),
                                        ),
                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C),
                                lambda hh: B.lam(
                                    "ps3", B.sigma("s3", B.nat(), lambda s3: B.idf(B.nat(), s1, B.succ(B.succ(s3)))),
                                    lambda ps3: B.lam(
                                        "heq", and_f(and_f(B.idf(B.nat(), B.succ(c0_1), c0), and_f(B.idf(B.nat(), B.succ(k1_1), k1), B.idf(B.nat(), B.succ(k2_1), k2))), and_f(and_f(pr.nat_lt(c0_1, s1), and_f(pr.nat_lt(k1_1, s1), pr.nat_lt(k2_1, s1))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1)))))),
                                        lambda heq: (
                                            lambda n, s3, hs1_eq, hc0_lt, hk1_lt, hk2_lt, hnes: B.app(
                                                pr.transport(
                                                    B.nat(),
                                                    B.lam("u", B.nat(), lambda u: B.pi("Cu", cc.circuit_ty(n, B.succ(u)), lambda Cu: B.arrow(disp345_hh(d, n1, u, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, Cu), pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(u)), fg.fge2(n, B.succ(u), B.fst(Cu))), D))))),
                                                    B.succ(B.succ(s3)), s1, pr.sym(B.nat(), s1, B.succ(B.succ(s3)), hs1_eq),
                                                    B.lam(
                                                        "Cs", cc.circuit_ty(n, B.succ(B.succ(B.succ(s3)))),
                                                        lambda Cs: B.lam(
                                                            "hhs", disp345_hh(d, n1, B.succ(B.succ(s3)), p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, Cs),
                                                            lambda hhs: B.app(
                                                                B.const(d_disp345_s3_pack), d, n1, A, D, s3, p, q, c0, k1, k2, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, Cs, hdn, ihn, hhs,
                                                                pair_f(
                                                                    and_f(B.idf(B.nat(), B.succ(c0_1), c0), and_f(B.idf(B.nat(), B.succ(k1_1), k1), B.idf(B.nat(), B.succ(k2_1), k2))),
                                                                    and_f(and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1))))),
                                                                    B.fst(heq),
                                                                    pair_f(and_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1)))), pair_f(pr.nat_le(c0_1, B.succ(s3)), and_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3))), B.app(B.const(pr.nat_le_pred_both_d), c0_1, B.succ(s3), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(c0_1, u)), s1, B.succ(B.succ(s3)), hs1_eq, hc0_lt)), pair_f(pr.nat_le(k1_1, B.succ(s3)), pr.nat_le(k2_1, B.succ(s3)), B.app(B.const(pr.nat_le_pred_both_d), k1_1, B.succ(s3), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(k1_1, u)), s1, B.succ(B.succ(s3)), hs1_eq, hk1_lt)), B.app(B.const(pr.nat_le_pred_both_d), k2_1, B.succ(s3), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(k2_1, u)), s1, B.succ(B.succ(s3)), hs1_eq, hk2_lt)))), hnes),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                                C, hh,
                                            )
                                        )(B.succ(n1), B.fst(ps3), B.snd(ps3), B.fst(B.fst(B.snd(heq))), B.fst(B.snd(B.fst(B.snd(heq)))), B.snd(B.snd(B.fst(B.snd(heq)))), B.snd(B.snd(heq))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp345_unpack_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C),
                                B.arrow(
                                    and_f(not_f(B.idf(B.nat(), c0, k1)), and_f(not_f(B.idf(B.nat(), c0, k2)), not_f(B.idf(B.nat(), k1, k2)))),
                                    B.arrow(
                                        and_f(B.idf(B.nat(), B.succ(c0_1), c0), and_f(B.idf(B.nat(), B.succ(k1_1), k1), B.idf(B.nat(), B.succ(k2_1), k2))),
                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("c0_1", B.nat()), ("k1_1", B.nat()), ("k2_1", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C),
                                lambda hh: B.lam(
                                    "hnes", and_f(not_f(B.idf(B.nat(), c0, k1)), and_f(not_f(B.idf(B.nat(), c0, k2)), not_f(B.idf(B.nat(), k1, k2)))),
                                    lambda hnes: B.lam(
                                        "heqs", and_f(B.idf(B.nat(), B.succ(c0_1), c0), and_f(B.idf(B.nat(), B.succ(k1_1), k1), B.idf(B.nat(), B.succ(k2_1), k2))),
                                        lambda heqs: (
                                            lambda hcnek1, hcnek2, hk1ne2, hc0_eq, hk1_eq, hk2_eq, hidx: (
                                                lambda hc0_lt, hk1_lt, hk2_lt, hc0_ne_k1: B.app(
                                                    B.const(d_disp345_to_b45), d, n1, A, D, s1, p, q, c0, k1, k2, c0_1, k1_1, k2_1, bi0, cg0, bj0, dh0, f, C, hdn, ihn, hh,
                                                    B.app(B.const(e3.d_ge2_of_ne_lt), s1, c0_1, k1_1, pair_f(pr.nat_lt(c0_1, s1), and_f(pr.nat_lt(k1_1, s1), not_f(B.idf(B.nat(), c0_1, k1_1))), hc0_lt, pair_f(pr.nat_lt(k1_1, s1), not_f(B.idf(B.nat(), c0_1, k1_1)), hk1_lt, hc0_ne_k1))),
                                                    pair_f(
                                                        and_f(B.idf(B.nat(), B.succ(c0_1), c0), and_f(B.idf(B.nat(), B.succ(k1_1), k1), B.idf(B.nat(), B.succ(k2_1), k2))),
                                                        and_f(and_f(pr.nat_lt(c0_1, s1), and_f(pr.nat_lt(k1_1, s1), pr.nat_lt(k2_1, s1))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1))))),
                                                        heqs,
                                                        pair_f(and_f(pr.nat_lt(c0_1, s1), and_f(pr.nat_lt(k1_1, s1), pr.nat_lt(k2_1, s1))), and_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1)))), pair_f(pr.nat_lt(c0_1, s1), and_f(pr.nat_lt(k1_1, s1), pr.nat_lt(k2_1, s1)), hc0_lt, pair_f(pr.nat_lt(k1_1, s1), pr.nat_lt(k2_1, s1), hk1_lt, hk2_lt)), pair_f(not_f(B.idf(B.nat(), c0_1, k1_1)), and_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1))), hc0_ne_k1, pair_f(not_f(B.idf(B.nat(), c0_1, k2_1)), not_f(B.idf(B.nat(), k1_1, k2_1)), B.lam("h", B.idf(B.nat(), c0_1, k2_1), lambda h: B.app(hcnek2, pr.trans(B.nat(), c0, B.succ(c0_1), k2, pr.sym(B.nat(), B.succ(c0_1), c0, hc0_eq), pr.trans(B.nat(), B.succ(c0_1), B.succ(k2_1), k2, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), c0_1, k2_1, h), hk2_eq)))), B.lam("h", B.idf(B.nat(), k1_1, k2_1), lambda h: B.app(hk1ne2, pr.trans(B.nat(), k1, B.succ(k1_1), k2, pr.sym(B.nat(), B.succ(k1_1), k1, hk1_eq), pr.trans(B.nat(), B.succ(k1_1), B.succ(k2_1), k2, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), k1_1, k2_1, h), hk2_eq))))))),
                                                    ),
                                                )
                                            )(
                                                B.app(B.const(pr.nat_le_pred_both_d), B.succ(c0_1), s1, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(s1))), c0, B.succ(c0_1), pr.sym(B.nat(), B.succ(c0_1), c0, hc0_eq), B.snd(B.fst(hidx)))),
                                                B.app(B.const(pr.nat_le_pred_both_d), B.succ(k1_1), s1, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(s1))), k1, B.succ(k1_1), pr.sym(B.nat(), B.succ(k1_1), k1, hk1_eq), B.snd(B.fst(B.snd(hidx))))),
                                                B.app(B.const(pr.nat_le_pred_both_d), B.succ(k2_1), s1, pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, B.succ(s1))), k2, B.succ(k2_1), pr.sym(B.nat(), B.succ(k2_1), k2, hk2_eq), B.snd(B.snd(B.snd(hidx))))),
                                                B.lam("h", B.idf(B.nat(), c0_1, k1_1), lambda h: B.app(hcnek1, pr.trans(B.nat(), c0, B.succ(c0_1), k1, pr.sym(B.nat(), B.succ(c0_1), c0, hc0_eq), pr.trans(B.nat(), B.succ(c0_1), B.succ(k1_1), k1, pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), c0_1, k1_1, h), hk1_eq)))),
                                            )
                                        )(B.fst(hnes), B.fst(B.snd(hnes)), B.snd(B.snd(hnes)), B.fst(heqs), B.fst(B.snd(heqs)), B.snd(B.snd(heqs)), B.snd(B.fst(B.fst(hh)))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp345_unpack_s3 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                and_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), and_f(not_f(B.idf(B.nat(), c0, k1)), and_f(not_f(B.idf(B.nat(), c0, k2)), not_f(B.idf(B.nat(), k1, k2))))),
                                pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "arg", and_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), and_f(not_f(B.idf(B.nat(), c0, k1)), and_f(not_f(B.idf(B.nat(), c0, k2)), not_f(B.idf(B.nat(), k1, k2))))),
                                lambda arg: (
                                    lambda hh, hidx: B.app(
                                        B.const(d_disp345_unpack_go), d, n1, A, D, s1, p, q, c0, k1, k2, pr.pred(c0), pr.pred(k1), pr.pred(k2), bi0, cg0, bj0, dh0, f, C, hdn, ihn, hh, B.snd(arg),
                                        pair_f(B.idf(B.nat(), B.succ(pr.pred(c0)), c0), and_f(B.idf(B.nat(), B.succ(pr.pred(k1)), k1), B.idf(B.nat(), B.succ(pr.pred(k2)), k2)), B.app(B.const(rw.d_succ_pred_of_pos), c0, B.fst(B.fst(hidx))), pair_f(B.idf(B.nat(), B.succ(pr.pred(k1)), k1), B.idf(B.nat(), B.succ(pr.pred(k2)), k2), B.app(B.const(rw.d_succ_pred_of_pos), k1, B.fst(B.fst(B.snd(hidx)))), B.app(B.const(rw.d_succ_pred_of_pos), k2, B.fst(B.snd(B.snd(hidx)))))),
                                    )
                                )(B.fst(arg), B.snd(B.fst(B.fst(B.fst(arg))))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_disp_b345 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            B.arrow(
                                ut.p_u2_gen(d, n1, A, D),
                                B.arrow(
                                    disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "ihn", ut.p_u2_gen(d, n1, A, D),
                                lambda ihn: B.lam(
                                    "hh", disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C),
                                    lambda hh: (
                                        lambda goal_ty: pr.or_elim(
                                            B.idf(B.nat(), c0, k1), not_f(B.idf(B.nat(), c0, k1)), goal_ty,
                                            B.lam("hck1", B.idf(B.nat(), c0, k1), lambda hck1: B.app(B.const(d_disp345_b3a1), d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C, hdn, ihs, pair_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), B.idf(B.nat(), c0, k1), hh, hck1))),
                                            B.lam(
                                                "hcnek1", not_f(B.idf(B.nat(), c0, k1)),
                                                lambda hcnek1: pr.or_elim(
                                                    B.idf(B.nat(), c0, k2), not_f(B.idf(B.nat(), c0, k2)), goal_ty,
                                                    B.lam("hck2", B.idf(B.nat(), c0, k2), lambda hck2: B.app(B.const(d_disp345_b3a2), d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C, hdn, ihs, pair_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), B.idf(B.nat(), c0, k2), hh, hck2))),
                                                    B.lam(
                                                        "hcnek2", not_f(B.idf(B.nat(), c0, k2)),
                                                        lambda hcnek2: pr.or_elim(
                                                            B.idf(B.nat(), k1, k2), not_f(B.idf(B.nat(), k1, k2)), goal_ty,
                                                            B.lam("hk12", B.idf(B.nat(), k1, k2), lambda hk12: exfalso_f(goal_ty, B.app(B.const(d_disp345_b3b), d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C, hdn, pair_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), B.idf(B.nat(), k1, k2), hh, hk12)))),
                                                            B.lam("hk1ne2", not_f(B.idf(B.nat(), k1, k2)), lambda hk1ne2: B.app(B.const(d_disp345_unpack_s3), d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C, hdn, ihn, pair_f(disp345_hh(d, n1, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C), and_f(not_f(B.idf(B.nat(), c0, k1)), and_f(not_f(B.idf(B.nat(), c0, k2)), not_f(B.idf(B.nat(), k1, k2)))), hh, pair_f(not_f(B.idf(B.nat(), c0, k1)), and_f(not_f(B.idf(B.nat(), c0, k2)), not_f(B.idf(B.nat(), k1, k2))), hcnek1, pair_f(not_f(B.idf(B.nat(), c0, k2)), not_f(B.idf(B.nat(), k1, k2)), hcnek2, hk1ne2))))),
                                                            B.app(B.const(pr.nat_eq_dec_d), k1, k2),
                                                        ),
                                                    ),
                                                    B.app(B.const(pr.nat_eq_dec_d), c0, k2),
                                                ),
                                            ),
                                            B.app(B.const(pr.nat_eq_dec_d), c0, k1),
                                        )
                                    )(pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        # Worker 4: `d_active_dispatch`: flattened into `d_find_c0`, `d_active_go_k`, `d_active_go_fix`, `d_active_go_pq`, `d_active_dispatch`!
        d_find_c0 = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s1", B.nat())],
                lambda n, s1: B.pi(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(ut.all_live_from(B.zero(), n, B.succ(s1), C), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)))),
                        B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), pr.add(B.nat_lit(2), pr.add(n, B.zero()))))),
                    ),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("s1", B.nat())],
                lambda n, s1: B.lam(
                    "C", cc.circuit_ty(n, B.succ(s1)),
                    lambda C: B.lam(
                        "hh", and_f(ut.all_live_from(B.zero(), n, B.succ(s1), C), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), n)))),
                        lambda hh: (
                            lambda tw0, wn, h0_lt, c0_ty: pr.or_elim(
                                c0_ty,
                                B.pi("r", B.nat(), lambda r: B.arrow(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), r))), tw0)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), r))), tw0))))),
                                c0_ty,
                                B.lam("hex", c0_ty, lambda hex: hex),
                                B.lam(
                                    "hnone", B.pi("r", B.nat(), lambda r: B.arrow(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), r))), tw0)), not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), r))), tw0))))),
                                    lambda hnone: exfalso_f(
                                        c0_ty,
                                        B.app(
                                            B.const(pr.nat_not_succ_le_zero_d), B.zero(),
                                            pr.transport(
                                                B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(B.nat_lit(1), u)),
                                                fg.wcnt(B.fst(C), B.succ(s1), tw0), B.zero(),
                                                B.app(B.const(ut.d_wcnt_zero_of_all_nr), B.fst(C), B.succ(s1), tw0, B.lam("j", B.nat(), lambda j: B.lam("hj", pr.nat_lt(j, B.succ(s1)), lambda hj: pr.or_elim(B.idf(B.nat(), j, B.zero()), not_f(B.idf(B.nat(), j, B.zero())), B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), j), tw0), F), B.lam("hj0", B.idf(B.nat(), j, B.zero()), lambda hj0: pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: B.idf(B.bool_t(), fg.reads_b(B.app(B.fst(C), u), tw0), F)), B.zero(), j, pr.sym(B.nat(), j, B.zero(), hj0), B.app(B.const(ut.d_reads_b_false_of_lt), B.app(B.fst(C), B.zero()), tw0, B.app(B.fst(B.snd(B.snd(C))), B.zero(), h0_lt)))), B.lam("hjpos", not_f(B.idf(B.nat(), j, B.zero())), lambda hjpos: B.app(B.const(ut.d_reads_b_false_of_nr), B.app(B.fst(C), j), tw0, B.app(hnone, j, pair_f(pr.nat_le(B.nat_lit(1), j), pr.nat_lt(j, B.succ(s1)), B.app(B.const(e3.d_lt_of_le_ne), B.zero(), j, B.pair(pr.nat_le(B.zero(), j), j, B.refl_f(B.nat(), j)), B.lam("h", B.idf(B.nat(), B.zero(), j), lambda h: B.app(hjpos, pr.sym(B.nat(), B.zero(), j, h)))), hj)))), B.app(B.const(pr.nat_eq_dec_d), j, B.zero()))))),
                                                B.app(B.fst(hh), B.zero(), pair_f(pr.nat_le(B.zero(), B.zero()), and_f(pr.nat_lt(B.zero(), B.succ(s1)), not_f(B.idf(B.nat(), tw0, B.fst(B.snd(C))))), pr.nat_le_const(0, 0), pair_f(pr.nat_lt(B.zero(), B.succ(s1)), not_f(B.idf(B.nat(), tw0, B.fst(B.snd(C)))), h0_lt, B.lam("h", B.idf(B.nat(), tw0, B.fst(B.snd(C))), lambda h: B.app(B.snd(hh), pr.trans(B.nat(), B.fst(B.snd(C)), tw0, wn, pr.sym(B.nat(), tw0, B.fst(B.snd(C)), h), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n)))))))),
                                            ),
                                        ),
                                    ),
                                ),
                                B.app(B.const(gt.d_find_reader), B.fst(C), B.nat_lit(1), B.succ(s1), tw0),
                            )
                        )(pr.add(B.nat_lit(2), pr.add(n, B.zero())), pr.add(B.nat_lit(2), n), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1))), B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), pr.add(B.nat_lit(2), pr.add(n, B.zero())))))),
                    ),
                ),
            ),
        )
        d_active_hh_ty = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, f: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(s1)), B.sort_f(0)),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: and_f(e3.all_nondeg(B.succ(n1), B.succ(s1), C), and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(s1), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(s1), C))))),
                ),
            ),
        )
        active_hh_ty = lambda d, n1, s1, f, C: B.app(B.const(d_active_hh_ty), d, n1, s1, f, C)
        d_active_hpq_all_ty = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t())],
                lambda n1, s1, p, q, bi0, cg0, bj0, dh0: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(s1)), B.sort_f(0)),
            ),
            B.lams(
                [("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t())],
                lambda n1, s1, p, q, bi0, cg0, bj0, dh0: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: and_f(
                        and_f(and_f(pr.nat_lt(p, B.succ(n1)), and_f(pr.nat_lt(q, B.succ(n1)), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))),
                        and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), dh0)))),
                    ),
                ),
            ),
        )
        active_hpq_all_ty = lambda n1, s1, p, q, bi0, cg0, bj0, dh0, C: B.app(B.const(d_active_hpq_all_ty), n1, s1, p, q, bi0, cg0, bj0, dh0, C)
        d_active_hks_ty = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat())],
                lambda n1, s1, p, q: B.arrow(cc.circuit_ty(B.succ(n1), B.succ(s1)), B.sort_f(0)),
            ),
            B.lams(
                [("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat())],
                lambda n1, s1, p, q: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: and_f(
                        and_f(B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), pr.add(B.nat_lit(2), p)))), B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), pr.add(B.nat_lit(2), q))))),
                        and_f(B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), B.succ(n1))))),
                    ),
                ),
            ),
        )
        active_hks_ty = lambda n1, s1, p, q, C: B.app(B.const(d_active_hks_ty), n1, s1, p, q, C)
        d_active_call_b345_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            B.arrow(
                                ut.p_u2_gen(d, n1, A, D),
                                B.arrow(
                                    active_hh_ty(d, n1, s1, f, C),
                                    B.arrow(
                                        active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                        B.arrow(
                                            and_f(
                                                and_f(and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p))), and_f(and_f(pr.nat_le(B.nat_lit(1), k2), pr.nat_lt(k2, B.succ(s1))), fg.reads_w(B.app(B.fst(C), k2), pr.add(B.nat_lit(2), q)))),
                                                and_f(and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), B.succ(n1))))),
                                            ),
                                            B.arrow(
                                                and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1)))),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("c0", B.nat()), ("k1", B.nat()), ("k2", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "ihn", ut.p_u2_gen(d, n1, A, D),
                                lambda ihn: B.lam(
                                    "hh", active_hh_ty(d, n1, s1, f, C),
                                    lambda hh: B.lam(
                                        "hpq_all", active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                        lambda hpq_all: B.lam(
                                            "hkc", and_f(and_f(and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p))), and_f(and_f(pr.nat_le(B.nat_lit(1), k2), pr.nat_lt(k2, B.succ(s1))), fg.reads_w(B.app(B.fst(C), k2), pr.add(B.nat_lit(2), q)))), and_f(and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), B.succ(n1)))))),
                                            lambda hkc: B.lam(
                                                "hw221", and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1)))),
                                                lambda hw221: (
                                                    lambda n, g0, tw0, wn, hfc, hpq, hk1, hk2, hc0, hout_ne_g0: (
                                                        lambda hp_lt, hq_lt, h2le_n, h2m: B.app(
                                                            B.const(d_disp_b345), d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C, hdn, ihs, ihn,
                                                            pair_f(
                                                                and_f(and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(pr.nat_le(B.nat_lit(1), k2), pr.nat_lt(k2, B.succ(s1)))))), and_f(and_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), tw0), B.nat_lit(1)), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn)))))))),
                                                                and_f(and_f(fg.reads_w(B.app(B.fst(C), c0), tw0), and_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k2), pr.add(B.nat_lit(2), q)))), active_hh_ty(d, n1, s1, f, C)),
                                                                pair_f(
                                                                    and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(pr.nat_le(B.nat_lit(1), k2), pr.nat_lt(k2, B.succ(s1)))))),
                                                                    and_f(and_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), tw0), B.nat_lit(1)), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn))))))),
                                                                    pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(pr.nat_le(B.nat_lit(1), k2), pr.nat_lt(k2, B.succ(s1))))), hpq, pair_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(pr.nat_le(B.nat_lit(1), k2), pr.nat_lt(k2, B.succ(s1)))), B.fst(hc0), pair_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), and_f(pr.nat_le(B.nat_lit(1), k2), pr.nat_lt(k2, B.succ(s1))), B.fst(hk1), B.fst(hk2)))),
                                                                    pair_f(and_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0))))), and_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), tw0), B.nat_lit(1)), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn)))))), pair_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0)))), B.snd(B.fst(hpq_all)), B.snd(hpq_all)), pair_f(and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2))), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), tw0), B.nat_lit(1)), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn))))), pair_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), B.fst(hw221), B.fst(B.snd(hw221))), pair_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), tw0), B.nat_lit(1)), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn)))), B.snd(B.snd(hw221)), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), p))), and_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn))), B.app(B.const(e3.d_out_ne_var), n, B.succ(s1), f, p, C, pair_f(and_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(p, n)), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)), pair_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(p, n), h2le_n, hp_lt), pair_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f), h2m, B.fst(B.snd(B.snd(hfc)))))), pair_f(not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), q))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn)), B.app(B.const(e3.d_out_ne_var), n, B.succ(s1), f, q, C, pair_f(and_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(q, n)), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)), pair_f(pr.nat_le(B.nat_lit(2), n), pr.nat_lt(q, n), h2le_n, hq_lt), pair_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f), h2m, B.fst(B.snd(B.snd(hfc)))))), hout_ne_g0))))),
                                                                ),
                                                                pair_f(and_f(fg.reads_w(B.app(B.fst(C), c0), tw0), and_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k2), pr.add(B.nat_lit(2), q)))), active_hh_ty(d, n1, s1, f, C), pair_f(fg.reads_w(B.app(B.fst(C), c0), tw0), and_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k2), pr.add(B.nat_lit(2), q))), B.snd(hc0), pair_f(fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), k2), pr.add(B.nat_lit(2), q)), B.snd(hk1), B.snd(hk2))), hh),
                                                            ),
                                                        )
                                                    )(
                                                        B.fst(hpq), B.fst(B.snd(hpq)),
                                                        B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), d, n, B.fst(hdn), B.app(B.const(pr.nat_le_succ_r_d), d, n1, B.snd(hdn))),
                                                        B.app(B.const(ut.d_h2mixed_to_2mixed), d, n, f, pair_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n), B.fst(hdn), B.app(B.const(pr.nat_le_succ_r_d), d, n1, B.snd(hdn))), B.fst(hfc)),
                                                    )
                                                )(B.succ(n1), B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), B.succ(n1)), B.snd(hh), B.fst(B.fst(hpq_all)), B.fst(B.fst(hkc)), B.snd(B.fst(hkc)), B.fst(B.snd(hkc)), B.snd(B.snd(hkc))),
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
        d_active_call_b345 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            B.arrow(
                                ut.p_u2_gen(d, n1, A, D),
                                B.arrow(
                                    active_hh_ty(d, n1, s1, f, C),
                                    B.arrow(
                                        active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                        B.arrow(
                                            active_hks_ty(n1, s1, p, q, C),
                                            B.arrow(
                                                and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1)))),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "ihn", ut.p_u2_gen(d, n1, A, D),
                                lambda ihn: B.lam(
                                    "hh", active_hh_ty(d, n1, s1, f, C),
                                    lambda hh: B.lam(
                                        "hpq_all", active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                        lambda hpq_all: B.lam(
                                            "hks", active_hks_ty(n1, s1, p, q, C),
                                            lambda hks: B.lam(
                                                "hw221", and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)), and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), B.nat_lit(1)))),
                                                lambda hw221: (
                                                    lambda pk1, pk2, pc0_ex, hout_ne_g0: (
                                                        lambda k1, k2, c0: B.app(
                                                            B.const(d_active_call_b345_go), d, n1, A, D, s1, p, q, c0, k1, k2, bi0, cg0, bj0, dh0, f, C, hdn, ihs, ihn, hh, hpq_all,
                                                            pair_f(
                                                                and_f(and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p))), and_f(and_f(pr.nat_le(B.nat_lit(1), k2), pr.nat_lt(k2, B.succ(s1))), fg.reads_w(B.app(B.fst(C), k2), pr.add(B.nat_lit(2), q)))),
                                                                and_f(and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), B.succ(n1))))),
                                                                pair_f(and_f(and_f(pr.nat_le(B.nat_lit(1), k1), pr.nat_lt(k1, B.succ(s1))), fg.reads_w(B.app(B.fst(C), k1), pr.add(B.nat_lit(2), p))), and_f(and_f(pr.nat_le(B.nat_lit(1), k2), pr.nat_lt(k2, B.succ(s1))), fg.reads_w(B.app(B.fst(C), k2), pr.add(B.nat_lit(2), q))), B.snd(pk1), B.snd(pk2)),
                                                                pair_f(and_f(and_f(pr.nat_le(B.nat_lit(1), c0), pr.nat_lt(c0, B.succ(s1))), fg.reads_w(B.app(B.fst(C), c0), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), pr.add(B.nat_lit(2), B.succ(n1)))), B.snd(pc0_ex), hout_ne_g0),
                                                            ),
                                                            hw221,
                                                        )
                                                    )(B.fst(pk1), B.fst(pk2), B.fst(pc0_ex))
                                                )(B.fst(B.fst(hks)), B.snd(B.fst(hks)), B.fst(B.snd(hks)), B.snd(B.snd(hks))),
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
        d_active_call_b12_p = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                active_hh_ty(d, n1, s1, f, C),
                                B.arrow(
                                    active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                    B.arrow(
                                        and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p))), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))))),
                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", active_hh_ty(d, n1, s1, f, C),
                                lambda hh: B.lam(
                                    "hpq_all", active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                    lambda hpq_all: B.lam(
                                        "hw", and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p))), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))))),
                                        lambda hw: (
                                            lambda n, g0, tw0: B.app(
                                                B.const(e3.d_branch12), d, n1, A, D, s1, p, q, bi0, cg0, f, C, hdn, ihn,
                                                pair_f(
                                                    and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), p))))),
                                                    and_f(and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), T), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), tw0))))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), ut.all_live_from(B.zero(), n, B.succ(s1), C))))),
                                                    pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), p)))), B.fst(B.fst(hpq_all)), inl_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), p))), B.snd(B.fst(hpq_all)))),
                                                    pair_f(and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), T), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), tw0))))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), ut.all_live_from(B.zero(), n, B.succ(s1), C)))), pair_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), T), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), tw0)))), B.fst(B.snd(hpq_all)), pair_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), T), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), tw0))), B.app(B.const(fg.d_lt_b_true), B.nat_lit(1), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.fst(hw)), B.snd(hw))), B.snd(hh)),
                                                ),
                                            )
                                        )(B.succ(n1), B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_active_call_b12_q = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            ut.p_u2_gen(d, n1, A, D),
                            B.arrow(
                                active_hh_ty(d, n1, s1, f, C),
                                B.arrow(
                                    active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                    B.arrow(
                                        and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q))), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))))),
                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihn", ut.p_u2_gen(d, n1, A, D),
                            lambda ihn: B.lam(
                                "hh", active_hh_ty(d, n1, s1, f, C),
                                lambda hh: B.lam(
                                    "hpq_all", active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                    lambda hpq_all: B.lam(
                                        "hw", and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q))), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))))),
                                        lambda hw: (
                                            lambda n, g0, tw0, hpq: B.app(
                                                B.const(e3.d_branch12), d, n1, A, D, s1, q, p, bj0, dh0, f, C, hdn, ihn,
                                                pair_f(
                                                    and_f(and_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), p))), and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))))),
                                                    and_f(and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), T), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), tw0))))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), ut.all_live_from(B.zero(), n, B.succ(s1), C))))),
                                                    pair_f(and_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)))), or_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), p))), and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q)))), pair_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p))), B.fst(B.snd(hpq)), pair_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)), B.fst(hpq), B.lam("h", B.idf(B.nat(), q, p), lambda h: B.app(B.snd(B.snd(hpq)), pr.sym(B.nat(), q, p, h))))), inr_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), p))), and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), B.snd(B.fst(hpq_all)))),
                                                    pair_f(and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), T), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), tw0))))), and_f(hm.is_h2mixed(d, n, f), and_f(cc.in_basis(n, B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(n, B.succ(s1), C, f), ut.all_live_from(B.zero(), n, B.succ(s1), C)))), pair_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0))), and_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), T), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), tw0)))), B.snd(B.snd(hpq_all)), pair_f(B.idf(B.bool_t(), fg.has_fo2(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), T), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), tw0))), B.app(B.const(fg.d_lt_b_true), B.nat_lit(1), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.fst(hw)), B.snd(hw))), B.snd(hh)),
                                                ),
                                            )
                                        )(B.succ(n1), B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.fst(B.fst(hpq_all))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_active_wcnt_ge = sb.add_import_def(
            B.pis(
                [("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t())],
                lambda n1, s1, p, q, bi0, cg0, bj0, dh0: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                        B.arrow(
                            active_hks_ty(n1, s1, p, q, C),
                            and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p))), and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q))), pr.nat_le(B.nat_lit(1), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))))),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t())],
                lambda n1, s1, p, q, bi0, cg0, bj0, dh0: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hpq_all", active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                        lambda hpq_all: B.lam(
                            "hks", active_hks_ty(n1, s1, p, q, C),
                            lambda hks: (
                                lambda g0, tw0, hu0_eq, hv0_eq, pk1, pk2, pc0_ex: pair_f(
                                    pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p))),
                                    and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q))), pr.nat_le(B.nat_lit(1), fg.wcnt(B.fst(C), B.succ(s1), tw0))),
                                    B.app(B.const(ut.d_wcnt_2readers_ge2), B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p), B.zero(), B.fst(pk1), pair_f(and_f(pr.nat_lt(B.zero(), B.fst(pk1)), pr.nat_lt(B.fst(pk1), B.succ(s1))), and_f(fg.reads_w(g0, pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), B.fst(pk1)), pr.add(B.nat_lit(2), p))), B.fst(B.snd(pk1)), pair_f(fg.reads_w(g0, pr.add(B.nat_lit(2), p)), fg.reads_w(B.app(B.fst(C), B.fst(pk1)), pr.add(B.nat_lit(2), p)), inl_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), p)), hu0_eq), B.snd(B.snd(pk1))))),
                                    pair_f(
                                        pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q))),
                                        pr.nat_le(B.nat_lit(1), fg.wcnt(B.fst(C), B.succ(s1), tw0)),
                                        B.app(B.const(ut.d_wcnt_2readers_ge2), B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q), B.zero(), B.fst(pk2), pair_f(and_f(pr.nat_lt(B.zero(), B.fst(pk2)), pr.nat_lt(B.fst(pk2), B.succ(s1))), and_f(fg.reads_w(g0, pr.add(B.nat_lit(2), q)), fg.reads_w(B.app(B.fst(C), B.fst(pk2)), pr.add(B.nat_lit(2), q))), B.fst(B.snd(pk2)), pair_f(fg.reads_w(g0, pr.add(B.nat_lit(2), q)), fg.reads_w(B.app(B.fst(C), B.fst(pk2)), pr.add(B.nat_lit(2), q)), inr_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q)), hv0_eq), B.snd(B.snd(pk2))))),
                                        B.app(B.const(ut.d_reads_w_le_wcnt), B.fst(C), B.succ(s1), tw0, B.fst(pc0_ex), pair_f(pr.nat_lt(B.fst(pc0_ex), B.succ(s1)), fg.reads_w(B.app(B.fst(C), B.fst(pc0_ex)), tw0), B.snd(B.fst(B.snd(pc0_ex))), B.snd(B.snd(pc0_ex)))),
                                    ),
                                )
                            )(B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.fst(B.snd(B.fst(hpq_all))), B.snd(B.snd(B.fst(hpq_all))), B.fst(B.fst(hks)), B.snd(B.fst(hks)), B.fst(B.snd(hks))),
                        ),
                    ),
                ),
            ),
        )
        d_active_go_k_ge = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            B.arrow(
                                ut.p_u2_gen(d, n1, A, D),
                                B.arrow(
                                    active_hh_ty(d, n1, s1, f, C),
                                    B.arrow(
                                        active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                        B.arrow(
                                            active_hks_ty(n1, s1, p, q, C),
                                            B.arrow(
                                                and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p))), and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q))), pr.nat_le(B.nat_lit(1), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))))),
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
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "ihn", ut.p_u2_gen(d, n1, A, D),
                                lambda ihn: B.lam(
                                    "hh", active_hh_ty(d, n1, s1, f, C),
                                    lambda hh: B.lam(
                                        "hpq_all", active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                        lambda hpq_all: B.lam(
                                            "hks", active_hks_ty(n1, s1, p, q, C),
                                            lambda hks: B.lam(
                                                "hge", and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p))), and_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q))), pr.nat_le(B.nat_lit(1), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())))))),
                                                lambda hge: (
                                                    lambda tw0, hwp_ge2, hwq_ge2, hwn_ge1, goal_ty: pr.bool_cases_eq(
                                                        ge.lt_b(B.nat_lit(3), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), tw0))), goal_ty,
                                                        lambda hp_le3: pr.bool_cases_eq(
                                                            ge.lt_b(B.nat_lit(3), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), tw0))), goal_ty,
                                                            lambda hq_le3: B.app(
                                                                B.const(d_active_call_b345), d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f, C, hdn, ihs, ihn, hh, hpq_all, hks,
                                                                pair_f(
                                                                    B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), B.nat_lit(2)),
                                                                    and_f(B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), B.nat_lit(2)), B.idf(B.nat(), fg.wcnt(B.fst(C), B.succ(s1), tw0), B.nat_lit(1))),
                                                                    B.fst(B.app(B.const(d_eq2_eq1_of_sum_le3), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), tw0), pair_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p))), and_f(pr.nat_le(B.nat_lit(1), fg.wcnt(B.fst(C), B.succ(s1), tw0)), pr.nat_le(pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), tw0)), B.nat_lit(3))), hwp_ge2, pair_f(pr.nat_le(B.nat_lit(1), fg.wcnt(B.fst(C), B.succ(s1), tw0)), pr.nat_le(pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), tw0)), B.nat_lit(3)), hwn_ge1, B.app(B.const(ge.d_lt_b_false_le), B.nat_lit(3), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), tw0)), hp_le3))))),
                                                                    B.app(B.const(d_eq2_eq1_of_sum_le3), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), tw0), pair_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q))), and_f(pr.nat_le(B.nat_lit(1), fg.wcnt(B.fst(C), B.succ(s1), tw0)), pr.nat_le(pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), tw0)), B.nat_lit(3))), hwq_ge2, pair_f(pr.nat_le(B.nat_lit(1), fg.wcnt(B.fst(C), B.succ(s1), tw0)), pr.nat_le(pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), tw0)), B.nat_lit(3)), hwn_ge1, B.app(B.const(ge.d_lt_b_false_le), B.nat_lit(3), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), tw0)), hq_le3)))),
                                                                ),
                                                            ),
                                                            lambda hq_ge4: B.app(B.const(d_active_call_b12_q), d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f, C, hdn, ihn, hh, hpq_all, pair_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q))), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), tw0))), hwq_ge2, B.app(B.const(ge.d_lt_b_sound), B.nat_lit(3), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), q)), fg.wcnt(B.fst(C), B.succ(s1), tw0)), hq_ge4))),
                                                        ),
                                                        lambda hp_ge4: B.app(B.const(d_active_call_b12_p), d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f, C, hdn, ihn, hh, hpq_all, pair_f(pr.nat_le(B.nat_lit(2), fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p))), pr.nat_le(B.nat_lit(4), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), tw0))), hwp_ge2, B.app(B.const(ge.d_lt_b_sound), B.nat_lit(3), pr.add(fg.wcnt(B.fst(C), B.succ(s1), pr.add(B.nat_lit(2), p)), fg.wcnt(B.fst(C), B.succ(s1), tw0)), hp_ge4))),
                                                    )
                                                )(pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.fst(hge), B.fst(B.snd(hge)), B.snd(B.snd(hge)), pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D))),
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
        d_active_go_k = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            B.arrow(
                                ut.p_u2_gen(d, n1, A, D),
                                B.arrow(
                                    active_hh_ty(d, n1, s1, f, C),
                                    B.arrow(
                                        active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                        B.arrow(
                                            active_hks_ty(n1, s1, p, q, C),
                                            pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "ihn", ut.p_u2_gen(d, n1, A, D),
                                lambda ihn: B.lam(
                                    "hh", active_hh_ty(d, n1, s1, f, C),
                                    lambda hh: B.lam(
                                        "hpq_all", active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                        lambda hpq_all: B.lam(
                                            "hks", active_hks_ty(n1, s1, p, q, C),
                                            lambda hks: B.app(
                                                B.const(d_active_go_k_ge), d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f, C, hdn, ihs, ihn, hh, hpq_all, hks,
                                                B.app(B.const(d_active_wcnt_ge), n1, s1, p, q, bi0, cg0, bj0, dh0, C, hpq_all, hks),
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
        d_active_mk_hks = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, p, q, bi0, cg0, bj0, dh0, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            active_hh_ty(d, n1, s1, f, C),
                            B.arrow(
                                active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                active_hks_ty(n1, s1, p, q, C),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("bi0", B.bool_t()), ("cg0", B.bool_t()), ("bj0", B.bool_t()), ("dh0", B.bool_t()), ("f", cc.boolfn_ty)],
                lambda d, n1, s1, p, q, bi0, cg0, bj0, dh0, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "hh", active_hh_ty(d, n1, s1, f, C),
                            lambda hh: B.lam(
                                "hpq_all", active_hpq_all_ty(n1, s1, p, q, bi0, cg0, bj0, dh0, C),
                                lambda hpq_all: (
                                    lambda n, g0, tw0, wn, hnd, hfc, hpq, hfix_p, hfix_q: (
                                        lambda hp_lt, hq_lt, hpneq, h2le_n, h2m: (
                                            lambda hout_ne_g0: pair_f(
                                                and_f(B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), pr.add(B.nat_lit(2), p)))), B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), pr.add(B.nat_lit(2), q))))),
                                                and_f(B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), tw0))), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn))),
                                                pair_f(
                                                    B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), pr.add(B.nat_lit(2), p)))),
                                                    B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), pr.add(B.nat_lit(2), q)))),
                                                    B.app(B.const(e3.d_var_reader_of_g0_const), n, s1, f, p, q, bj0, dh0, C, pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0))), and_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)))), hpq, pair_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0))), and_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))), hfix_q, pair_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)), h2le_n, pair_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f), h2m, B.fst(B.snd(B.snd(hfc)))))))),
                                                    B.app(B.const(e3.d_var_reader_of_g0_const), n, s1, f, q, p, bi0, cg0, C, pair_f(and_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)))), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), and_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)))), pair_f(pr.nat_lt(q, n), and_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p))), hq_lt, pair_f(pr.nat_lt(p, n), not_f(B.idf(B.nat(), q, p)), hp_lt, B.lam("h", B.idf(B.nat(), q, p), lambda h: B.app(hpneq, pr.sym(B.nat(), q, p, h))))), pair_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), and_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))), hfix_p, pair_f(pr.nat_le(B.nat_lit(2), n), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)), h2le_n, pair_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f), h2m, B.fst(B.snd(B.snd(hfc)))))))),
                                                ),
                                                pair_f(
                                                    B.sigma("r", B.nat(), lambda r: and_f(and_f(pr.nat_le(B.nat_lit(1), r), pr.nat_lt(r, B.succ(s1))), fg.reads_w(B.app(B.fst(C), r), tw0))),
                                                    not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn)),
                                                    B.app(B.const(d_find_c0), n, s1, C, pair_f(ut.all_live_from(B.zero(), n, B.succ(s1), C), not_f(B.idf(B.nat(), B.fst(B.snd(C)), wn)), B.snd(B.snd(B.snd(hfc))), hout_ne_g0)),
                                                    hout_ne_g0,
                                                ),
                                            )
                                        )(B.app(B.const(e3.d_out_ne_g0), n, s1, f, p, q, C, pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), and_f(hm.u2_nondeg_ty(B.fst(g0)), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)))), hpq, pair_f(and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), and_f(hm.u2_nondeg_ty(B.fst(g0)), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f))), B.snd(B.fst(hpq_all)), pair_f(hm.u2_nondeg_ty(B.fst(g0)), and_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f)), B.snd(B.snd(B.app(hnd, B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1)))))), pair_f(hm.is_2mixed(n, f), cc.computes(n, B.succ(s1), C, f), h2m, B.fst(B.snd(B.snd(hfc)))))))))
                                    )(
                                        B.fst(hpq), B.fst(B.snd(hpq)), B.snd(B.snd(hpq)),
                                        B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), d, n, B.fst(hdn), B.app(B.const(pr.nat_le_succ_r_d), d, n1, B.snd(hdn))),
                                        B.app(B.const(ut.d_h2mixed_to_2mixed), d, n, f, pair_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n), B.fst(hdn), B.app(B.const(pr.nat_le_succ_r_d), d, n1, B.snd(hdn))), B.fst(hfc)),
                                    )
                                )(B.succ(n1), B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), pr.add(B.nat_lit(2), B.succ(n1)), B.fst(hh), B.snd(hh), B.fst(B.fst(hpq_all)), B.fst(B.snd(hpq_all)), B.snd(B.snd(hpq_all))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_active_go_fix = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            B.arrow(
                                ut.p_u2_gen(d, n1, A, D),
                                B.arrow(
                                    active_hh_ty(d, n1, s1, f, C),
                                    B.arrow(
                                        and_f(and_f(pr.nat_lt(p, B.succ(n1)), and_f(pr.nat_lt(q, B.succ(n1)), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))),
                                        B.arrow(
                                            and_f(
                                                B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), c))))),
                                                B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), c))))),
                                            ),
                                            pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "ihn", ut.p_u2_gen(d, n1, A, D),
                                lambda ihn: B.lam(
                                    "hh", active_hh_ty(d, n1, s1, f, C),
                                    lambda hh: B.lam(
                                        "hpq_uv", and_f(and_f(pr.nat_lt(p, B.succ(n1)), and_f(pr.nat_lt(q, B.succ(n1)), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q)))),
                                        lambda hpq_uv: B.lam(
                                            "pfixes", and_f(B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), c))))), B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), B.succ(n1), B.fst(C), x, B.nat_lit(1), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero()))), c)))))),
                                            lambda pfixes: (
                                                lambda n, g0, tw0, pfix_p, pfix_q: (
                                                    lambda bi0, cg0, hfix_p, bj0, dh0, hfix_q: (
                                                        lambda hpq_all: B.app(
                                                            B.const(d_active_go_k), d, n1, A, D, s1, p, q, bi0, cg0, bj0, dh0, f, C, hdn, ihs, ihn, hh, hpq_all,
                                                            B.app(B.const(d_active_mk_hks), d, n1, s1, p, q, bi0, cg0, bj0, dh0, f, C, hdn, hh, hpq_all),
                                                        )
                                                    )(pair_f(and_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q)))), and_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0)))), hpq_uv, pair_f(B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), bi0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), cg0))), B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), bj0), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), dh0))), hfix_p, hfix_q)))
                                                )(B.fst(pfix_p), B.fst(B.snd(pfix_p)), B.snd(B.snd(pfix_p)), B.fst(pfix_q), B.fst(B.snd(pfix_q)), B.snd(B.snd(pfix_q)))
                                            )(B.succ(n1), B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.fst(pfixes), B.snd(pfixes)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_active_go_pq = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            B.arrow(
                                ut.p_u2_gen(d, n1, A, D),
                                B.arrow(
                                    active_hh_ty(d, n1, s1, f, C),
                                    B.arrow(
                                        and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                        pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("p", B.nat()), ("q", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, p, q, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "ihn", ut.p_u2_gen(d, n1, A, D),
                                lambda ihn: B.lam(
                                    "hh", active_hh_ty(d, n1, s1, f, C),
                                    lambda hh: B.lam(
                                        "huv", and_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), pr.add(B.nat_lit(2), q))),
                                        lambda huv: (
                                            lambda n, g0, tw0, h0_lt, hu0_eq, hv0_eq: (
                                                lambda hnd0, hacyc0: (
                                                    lambda hp_lt, hq_lt, hpneq: B.app(
                                                        B.const(d_active_go_fix), d, n1, A, D, s1, p, q, f, C, hdn, ihs, ihn, hh,
                                                        pair_f(and_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)))), and_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q))), pair_f(pr.nat_lt(p, n), and_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q))), hp_lt, pair_f(pr.nat_lt(q, n), not_f(B.idf(B.nat(), p, q)), hq_lt, hpneq)), huv),
                                                        pair_f(
                                                            B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, p), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), c))))),
                                                            B.sigma("b", B.bool_t(), lambda b: B.sigma("c", B.bool_t(), lambda c: B.pi("x", cc.assign_ty, lambda x: B.arrow(B.idf(B.bool_t(), B.app(x, q), b), B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, B.fst(C), x, B.nat_lit(1), tw0), c))))),
                                                            B.app(B.const(d_u2_gate_fix), n, B.fst(C), B.zero(), p, pair_f(pr.nat_lt(p, n), and_f(hm.u2_nondeg_ty(B.fst(g0)), fg.reads_w(g0, pr.add(B.nat_lit(2), p))), hp_lt, pair_f(hm.u2_nondeg_ty(B.fst(g0)), fg.reads_w(g0, pr.add(B.nat_lit(2), p)), B.snd(B.snd(hnd0)), inl_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), p)), hu0_eq)))),
                                                            B.app(B.const(d_u2_gate_fix), n, B.fst(C), B.zero(), q, pair_f(pr.nat_lt(q, n), and_f(hm.u2_nondeg_ty(B.fst(g0)), fg.reads_w(g0, pr.add(B.nat_lit(2), q))), hq_lt, pair_f(hm.u2_nondeg_ty(B.fst(g0)), fg.reads_w(g0, pr.add(B.nat_lit(2), q)), B.snd(B.snd(hnd0)), inr_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), q)), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q)), hv0_eq)))),
                                                        ),
                                                    )
                                                )(
                                                    B.app(B.const(pr.nat_le_pred_both_d), B.succ(p), n, B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(p)), B.succ(n), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), u))), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, tw0)), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p), hu0_eq, B.fst(hacyc0))))),
                                                    B.app(B.const(pr.nat_le_pred_both_d), B.succ(q), n, B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(q)), B.succ(n), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(pr.add(B.nat_lit(2), q), pr.add(B.nat_lit(2), u))), pr.add(n, B.zero()), n, B.app(B.const(rw.d_add_zero_r), n), pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_lt(u, tw0)), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q), hv0_eq, B.snd(hacyc0))))),
                                                    B.lam("heq", B.idf(B.nat(), p, q), lambda heq: B.app(B.fst(B.snd(hnd0)), pr.trans(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), p), B.snd(B.snd(g0)), hu0_eq, pr.trans(B.nat(), pr.add(B.nat_lit(2), p), pr.add(B.nat_lit(2), q), B.snd(B.snd(g0)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: pr.add(B.nat_lit(2), u)), p, q, heq), pr.sym(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), q), hv0_eq))))),
                                                )
                                            )(B.app(B.fst(hh), B.zero(), h0_lt), B.app(B.fst(B.snd(B.snd(C))), B.zero(), h0_lt))
                                        )(B.succ(n1), B.app(B.fst(C), B.zero()), pr.add(B.nat_lit(2), pr.add(B.succ(n1), B.zero())), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1))), B.fst(huv), B.snd(huv)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_active_dispatch = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            B.arrow(
                                ut.p_u2_gen(d, n1, A, D),
                                B.arrow(
                                    active_hh_ty(d, n1, s1, f, C),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "ihn", ut.p_u2_gen(d, n1, A, D),
                                lambda ihn: B.lam(
                                    "hh", active_hh_ty(d, n1, s1, f, C),
                                    lambda hh: (
                                        lambda g0, hnd0: B.app(
                                            B.const(d_active_go_pq), d, n1, A, D, s1, pr.pred(pr.pred(B.fst(B.snd(g0)))), pr.pred(pr.pred(B.snd(B.snd(g0)))), f, C, hdn, ihs, ihn, hh,
                                            pair_f(B.idf(B.nat(), B.fst(B.snd(g0)), pr.add(B.nat_lit(2), pr.pred(pr.pred(B.fst(B.snd(g0)))))), B.idf(B.nat(), B.snd(B.snd(g0)), pr.add(B.nat_lit(2), pr.pred(pr.pred(B.snd(B.snd(g0)))))), B.app(B.const(d_ge2_to_add2), B.fst(B.snd(g0)), B.fst(B.fst(hnd0))), B.app(B.const(d_ge2_to_add2), B.snd(B.snd(g0)), B.snd(B.fst(hnd0)))),
                                        )
                                    )(B.app(B.fst(C), B.zero()), B.app(B.fst(hh), B.zero(), B.pair(pr.nat_lt(B.zero(), B.succ(s1)), s1, B.refl_f(B.nat(), B.succ(s1))))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # ------------------------------------------------------------------
        # Stage 6 Induction Shell: `d_s_step_u2_zero`, `d_s_step_u2_succ_go`, `d_s_step_u2_succ`, `d_s_step_u2`, `self.d_u2_inv_17n`, `self.d_u2_3p2n_lb`
        # ------------------------------------------------------------------
        d_s_step_u2_zero = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat())],
                lambda d, n1, A, D: B.arrow(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)), e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, B.zero())),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat())],
                lambda d, n1, A, D: B.lam(
                    "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                    lambda hdn: B.lam(
                        "f", cc.boolfn_ty,
                        lambda f: B.lam(
                            "C", cc.circuit_ty(B.succ(n1), B.zero()),
                            lambda C: B.lam(
                                "hf", hm.is_h2mixed(d, B.succ(n1), f),
                                lambda hf: lam_const(
                                    cc.in_basis(B.succ(n1), B.zero(), B.const(cc.basis_u2_d), C),
                                    B.lam(
                                        "hc", cc.computes(B.succ(n1), B.zero(), C, f),
                                        lambda hc: exfalso_f(
                                            pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(B.zero(), fg.fge2(B.succ(n1), B.zero(), B.fst(C))), D)),
                                            B.app(
                                                B.const(e3.d_size0_absurd_2mixed), B.succ(n1), f, C,
                                                pair_f(
                                                    pr.nat_le(B.nat_lit(2), B.succ(n1)),
                                                    and_f(hm.is_2mixed(B.succ(n1), f), cc.computes(B.succ(n1), B.zero(), C, f)),
                                                    B.app(B.const(pr.nat_le_trans_d), B.nat_lit(2), d, B.succ(n1), B.fst(hdn), B.app(B.const(pr.nat_le_succ_r_d), d, n1, B.snd(hdn))),
                                                    pair_f(hm.is_2mixed(B.succ(n1), f), cc.computes(B.succ(n1), B.zero(), C, f), B.app(B.const(ut.d_h2mixed_to_2mixed), d, B.succ(n1), f, pair_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, B.succ(n1)), B.fst(hdn), B.app(B.const(pr.nat_le_succ_r_d), d, n1, B.snd(hdn))), hf), hc),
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
        d_s_step_u2_succ_go = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, f: B.pi(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.arrow(
                        and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            B.arrow(
                                ut.p_u2_gen(d, n1, A, D),
                                B.arrow(
                                    and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(B.succ(n1), B.succ(s1), C, f))),
                                    pr.nat_le(pr.add(A, B.nat_lit(17)), pr.add(pr.add(pr.mul(B.nat_lit(5), B.succ(s1)), fg.fge2(B.succ(n1), B.succ(s1), B.fst(C))), D)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n1, A, D, s1, f: B.lam(
                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                    lambda C: B.lam(
                        "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                        lambda hdn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "ihn", ut.p_u2_gen(d, n1, A, D),
                                lambda ihn: B.lam(
                                    "h3", and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(B.succ(n1), B.succ(s1), C, f))),
                                    lambda h3: B.app(
                                        B.const(e3.d_prepass1), d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1, f, C, ihs, h3,
                                        B.lam(
                                            "hlive", ut.all_live_from(B.zero(), B.succ(n1), B.succ(s1), C),
                                            lambda hlive: B.app(
                                                B.const(e3.d_prepass2), d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1, f, C, ihs, h3,
                                                B.lam(
                                                    "hnd", e3.all_nondeg(B.succ(n1), B.succ(s1), C),
                                                    lambda hnd: B.app(
                                                        B.const(d_active_dispatch), d, n1, A, D, s1, f, C, hdn, ihs, ihn,
                                                        pair_f(e3.all_nondeg(B.succ(n1), B.succ(s1), C), and_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(s1), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(s1), C)))), hnd, pair_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(s1), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(s1), C))), B.fst(h3), pair_f(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), and_f(cc.computes(B.succ(n1), B.succ(s1), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(s1), C)), B.fst(B.snd(h3)), pair_f(cc.computes(B.succ(n1), B.succ(s1), C, f), ut.all_live_from(B.zero(), B.succ(n1), B.succ(s1), C), B.snd(B.snd(h3)), hlive)))),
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
        d_s_step_u2_succ = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat())],
                lambda d, n1, A, D, s1: B.arrow(
                    and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                    B.arrow(
                        ut.p_u2_gen(d, n1, A, D),
                        B.arrow(
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, B.succ(s1)),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat()), ("s1", B.nat())],
                lambda d, n1, A, D, s1: B.lam(
                    "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                    lambda hdn: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "ihs", e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, s1),
                            lambda ihs: B.lam(
                                "f", cc.boolfn_ty,
                                lambda f: B.lam(
                                    "C", cc.circuit_ty(B.succ(n1), B.succ(s1)),
                                    lambda C: B.lam(
                                        "hf", hm.is_h2mixed(d, B.succ(n1), f),
                                        lambda hf: B.lam(
                                            "hu2", cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C),
                                            lambda hu2: B.lam(
                                                "hc", cc.computes(B.succ(n1), B.succ(s1), C, f),
                                                lambda hc: B.app(
                                                    B.const(d_s_step_u2_succ_go), d, n1, A, D, s1, f, C, hdn, ihs, ihn,
                                                    pair_f(hm.is_h2mixed(d, B.succ(n1), f), and_f(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(B.succ(n1), B.succ(s1), C, f)), hf, pair_f(cc.in_basis(B.succ(n1), B.succ(s1), B.const(cc.basis_u2_d), C), cc.computes(B.succ(n1), B.succ(s1), C, f), hu2, hc)),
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
        d_s_step_u2 = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat())],
                lambda d, n1, A, D: B.arrow(and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)), B.arrow(ut.p_u2_gen(d, n1, A, D), ut.p_u2_gen(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D))),
            ),
            B.lams(
                [("d", B.nat()), ("n1", B.nat()), ("A", B.nat()), ("D", B.nat())],
                lambda d, n1, A, D: B.lam(
                    "hdn", and_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1)),
                    lambda hdn: B.lam(
                        "ihn", ut.p_u2_gen(d, n1, A, D),
                        lambda ihn: B.lam(
                            "s", B.nat(),
                            lambda s: B.nat_rec(
                                B.lam("sv", B.nat(), lambda sv: e3.p_u2_at_s(d, B.succ(n1), pr.add(A, B.nat_lit(17)), D, sv)),
                                B.app(B.const(d_s_step_u2_zero), d, n1, A, D, hdn),
                                B.lam("s1", B.nat(), lambda s1: B.app(B.const(d_s_step_u2_succ), d, n1, A, D, s1, hdn, ihn)),
                                s,
                            ),
                        ),
                    ),
                ),
            ),
        )

        # Outer `Nat.rec` on `n`: `∀ d n, 2 <= d -> p_u2_gen d n (17*n) (17*d)`!
        self.d_u2_inv_17n = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat())],
                lambda d, n: B.arrow(pr.nat_le(B.nat_lit(2), d), ut.p_u2_gen(d, n, pr.mul(B.nat_lit(17), n), pr.mul(B.nat_lit(17), d))),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat())],
                lambda d, n: B.lam(
                    "hd2", pr.nat_le(B.nat_lit(2), d),
                    lambda hd2: B.nat_rec(
                        B.lam("nv", B.nat(), lambda nv: ut.p_u2_gen(d, nv, pr.mul(B.nat_lit(17), nv), pr.mul(B.nat_lit(17), d))),
                        # `n = 0`: `0 <= ...`
                        B.lams(
                            [("s", B.nat()), ("f", cc.boolfn_ty)],
                            lambda s, f: B.lam(
                                "C", cc.circuit_ty(B.zero(), s),
                                lambda C: lam_const(
                                    hm.is_h2mixed(d, B.zero(), f),
                                    lam_const(
                                        cc.in_basis(B.zero(), s, B.const(cc.basis_u2_d), C),
                                        lam_const(
                                            cc.computes(B.zero(), s, C, f),
                                            B.pair(pr.nat_le(B.zero(), pr.add(pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(B.zero(), s, B.fst(C))), pr.mul(B.nat_lit(17), d))), pr.add(pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(B.zero(), s, B.fst(C))), pr.mul(B.nat_lit(17), d)), B.refl_f(B.nat(), pr.add(pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(B.zero(), s, B.fst(C))), pr.mul(B.nat_lit(17), d)))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                        # `n = succ n1`: split `n1 < d` (`succ n1 <= d`) vs `d <= n1` (`d_s_step_u2`)!
                        B.lam(
                            "n1", B.nat(),
                            lambda n1: B.lam(
                                "ihn", ut.p_u2_gen(d, n1, pr.mul(B.nat_lit(17), n1), pr.mul(B.nat_lit(17), d)),
                                lambda ihn: pr.bool_cases_eq(
                                    ge.lt_b(n1, d),
                                    ut.p_u2_gen(d, B.succ(n1), pr.mul(B.nat_lit(17), B.succ(n1)), pr.mul(B.nat_lit(17), d)),
                                    # `d <= n1`: `17*(succ n1) = 17*n1 + 17` -> `d_s_step_u2`!
                                    lambda hd_le: pr.transport(
                                        B.nat(), B.lam("u", B.nat(), lambda u: ut.p_u2_gen(d, B.succ(n1), u, pr.mul(B.nat_lit(17), d))),
                                        pr.add(pr.mul(B.nat_lit(17), n1), B.nat_lit(17)), pr.mul(B.nat_lit(17), B.succ(n1)),
                                        pr.sym(B.nat(), pr.mul(B.nat_lit(17), B.succ(n1)), pr.add(pr.mul(B.nat_lit(17), n1), B.nat_lit(17)), B.app(B.const(e3.d_mul_succ_r), B.nat_lit(17), n1)),
                                        B.app(B.const(d_s_step_u2), d, n1, pr.mul(B.nat_lit(17), n1), pr.mul(B.nat_lit(17), d), pair_f(pr.nat_le(B.nat_lit(2), d), pr.nat_le(d, n1), hd2, B.app(B.const(ge.d_lt_b_false_le), n1, d, hd_le)), ihn),
                                    ),
                                    # `succ n1 <= d`: `17*(succ n1) <= 17*d <= 5*s + F_ge2 + 17*d`!
                                    lambda hlt: B.lams(
                                        [("s", B.nat()), ("f", cc.boolfn_ty)],
                                        lambda s, f: B.lam(
                                            "C", cc.circuit_ty(B.succ(n1), s),
                                            lambda C: lam_const(
                                                hm.is_h2mixed(d, B.succ(n1), f),
                                                lam_const(
                                                    cc.in_basis(B.succ(n1), s, B.const(cc.basis_u2_d), C),
                                                    lam_const(
                                                        cc.computes(B.succ(n1), s, C, f),
                                                        B.app(
                                                            B.const(pr.nat_le_trans_d),
                                                            pr.mul(B.nat_lit(17), B.succ(n1)), pr.mul(B.nat_lit(17), d), pr.add(pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(B.succ(n1), s, B.fst(C))), pr.mul(B.nat_lit(17), d)),
                                                            B.app(B.const(d_nat_le_mono_mul_r), B.nat_lit(17), B.succ(n1), d, B.app(B.const(ge.d_lt_b_sound), n1, d, hlt)),
                                                            B.pair(pr.nat_le(pr.mul(B.nat_lit(17), d), pr.add(pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(B.succ(n1), s, B.fst(C))), pr.mul(B.nat_lit(17), d))), pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(B.succ(n1), s, B.fst(C))), B.app(B.const(pr.nat_add_comm), pr.mul(B.nat_lit(17), d), pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(B.succ(n1), s, B.fst(C))))),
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
            ),
        )

        # Final Closed All-`n` Theorem: `∀ d n s f C, 2 <= d -> IsH2Mixed d n f -> InBasis U2 C -> Computes n s C f -> 16*n <= 5*s + 17*d`!
        self.d_u2_3p2n_lb = sb.add_import_def(
            B.pis(
                [("d", B.nat()), ("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, s, f: B.pi(
                    "C", cc.circuit_ty(n, s),
                    lambda C: B.arrow(
                        pr.nat_le(B.nat_lit(2), d),
                        B.arrow(
                            hm.is_h2mixed(d, n, f),
                            B.arrow(
                                cc.in_basis(n, s, B.const(cc.basis_u2_d), C),
                                B.arrow(
                                    cc.computes(n, s, C, f),
                                    pr.nat_le(pr.mul(B.nat_lit(16), n), pr.add(pr.mul(B.nat_lit(5), s), pr.mul(B.nat_lit(17), d))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            B.lams(
                [("d", B.nat()), ("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
                lambda d, n, s, f: B.lam(
                    "C", cc.circuit_ty(n, s),
                    lambda C: B.lam(
                        "hd2", pr.nat_le(B.nat_lit(2), d),
                        lambda hd2: B.lam(
                            "hf", hm.is_h2mixed(d, n, f),
                            lambda hf: B.lam(
                                "hu2", cc.in_basis(n, s, B.const(cc.basis_u2_d), C),
                                lambda hu2: B.lam(
                                    "hc", cc.computes(n, s, C, f),
                                    lambda hc: (
                                        lambda h17, hfn: B.app(
                                            B.const(e3.d_le_cancel_r),
                                            n, pr.mul(B.nat_lit(16), n), pr.add(pr.mul(B.nat_lit(5), s), pr.mul(B.nat_lit(17), d)),
                                            B.app(
                                                B.const(pr.nat_le_trans_d),
                                                pr.add(pr.mul(B.nat_lit(16), n), n),
                                                pr.add(pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(n, s, B.fst(C))), pr.mul(B.nat_lit(17), d)),
                                                pr.add(pr.add(pr.mul(B.nat_lit(5), s), pr.mul(B.nat_lit(17), d)), n),
                                                # `16*n + n = n + 16*n = 17*n` definitionally (`mul 17 n = add n (mul 16 n)`)!
                                                pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(u, pr.add(pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(n, s, B.fst(C))), pr.mul(B.nat_lit(17), d)))), pr.mul(B.nat_lit(17), n), pr.add(pr.mul(B.nat_lit(16), n), n), B.app(B.const(pr.nat_add_comm), n, pr.mul(B.nat_lit(16), n)), h17),
                                                # `(5*s + F_ge2) + 17*d <= (5*s + n) + 17*d = (5*s + 17*d) + n`!
                                                B.app(
                                                    B.const(pr.nat_le_trans_d),
                                                    pr.add(pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(n, s, B.fst(C))), pr.mul(B.nat_lit(17), d)),
                                                    pr.add(pr.add(pr.mul(B.nat_lit(5), s), n), pr.mul(B.nat_lit(17), d)),
                                                    pr.add(pr.add(pr.mul(B.nat_lit(5), s), pr.mul(B.nat_lit(17), d)), n),
                                                    B.app(B.const(pr.nat_le_mono_add_d), pr.add(pr.mul(B.nat_lit(5), s), fg.fge2(n, s, B.fst(C))), pr.add(pr.mul(B.nat_lit(5), s), n), pr.mul(B.nat_lit(17), d), pr.mul(B.nat_lit(17), d), B.app(B.const(pr.nat_le_mono_add_d), pr.mul(B.nat_lit(5), s), pr.mul(B.nat_lit(5), s), fg.fge2(n, s, B.fst(C)), n, B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(5), s)), hfn), B.app(B.const(pr.nat_le_refl_d), pr.mul(B.nat_lit(17), d))),
                                                    pr.transport(B.nat(), B.lam("u", B.nat(), lambda u: pr.nat_le(pr.add(pr.add(pr.mul(B.nat_lit(5), s), n), pr.mul(B.nat_lit(17), d)), u)), pr.add(pr.add(pr.mul(B.nat_lit(5), s), n), pr.mul(B.nat_lit(17), d)), pr.add(pr.add(pr.mul(B.nat_lit(5), s), pr.mul(B.nat_lit(17), d)), n), B.app(B.const(fg.d_add_rswap), pr.mul(B.nat_lit(5), s), n, pr.mul(B.nat_lit(17), d)), B.app(B.const(pr.nat_le_refl_d), pr.add(pr.add(pr.mul(B.nat_lit(5), s), n), pr.mul(B.nat_lit(17), d)))),
                                                ),
                                            ),
                                        )
                                    )(B.app(B.const(self.d_u2_inv_17n), d, n, hd2, s, f, C, hf, hu2, hc), B.app(B.const(fg.d_fge2_le_n), n, s, B.fst(C))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )


# ---------------------------------------------------------------------------
# Part 4: Constructive Anti-Vacuity for `IsH2Mixed 4 4 f_4` (`f_4 = 0xeb60`)
#         & Opposite-CCX Certified `hunt_a_u2_3p2n.slab` Builder
# ---------------------------------------------------------------------------

F4_TRUTH_TABLE: int = 0xEB60
F4_U2_GATES: List[Tuple[int, int, int]] = [
    (13, 2, 3),
    (13, 3, 4),
    (11, 4, 2),
    (11, 5, 6),
    (8, 5, 9),
    (11, 8, 10),
    (2, 11, 7),
    (14, 3, 8),
    (4, 13, 12),
]
F4_OUT_WIRE: int = 14


def build_u2_f4_antivac(hm: H2MixedCore) -> Tuple[ImportHandle, ImportHandle]:
    """Construct `d_f4_fn` (`0xeb60`) and prove `d_antivac_f4 : IsH2Mixed 4 4 d_f4_fn` with ZERO axioms."""
    sb, pr, cc = hm.sb, hm.pr, hm.cc
    F, T = B.false_v(), B.true_v()
    bf = lambda bit: T if bit else F

    # 1. Explicit 4-variable Boolean function `d_f4_fn` (`0xeb60`, bit `idx = x0 + 2*x1 + 4*x2 + 8*x3`)
    def _f4_tree(x: Expr, depth: int, mask: int) -> Expr:
        if depth == 4:
            return bf((F4_TRUTH_TABLE >> mask) & 1)
        return bool_if(
            B.bool_t(),
            _f4_tree(x, depth + 1, mask),
            _f4_tree(x, depth + 1, mask | (1 << depth)),
            B.app(x, B.nat_lit(depth)),
        )

    d_f4_fn = sb.add_import_def(
        cc.boolfn_ty,
        B.lam("x", cc.assign_ty, lambda x: _f4_tree(x, 0, 0)),
    )

    # 2. `d_h2mixed_of_lt : ∀ d n f, n < d -> IsH2Mixed d n f` (trivially vacuous below threshold `d`)
    d_h2mixed_of_lt = sb.add_import_def(
        B.pis(
            [("d", B.nat()), ("n", B.nat())],
            lambda d, n: B.pi("f", cc.boolfn_ty, lambda f: B.arrow(pr.nat_lt(n, d), hm.is_h2mixed(d, n, f))),
        ),
        B.lams(
            [("d", B.nat()), ("n", B.nat())],
            lambda d, n: B.nat_rec(
                B.lam("nv", B.nat(), lambda nv: B.pi("f", cc.boolfn_ty, lambda f: B.arrow(pr.nat_lt(nv, d), hm.is_h2mixed(d, nv, f)))),
                B.lam("f", cc.boolfn_ty, lambda f: lam_const(pr.nat_lt(B.zero(), d), B.tt())),
                B.lam(
                    "n1", B.nat(),
                    lambda n1: B.lam(
                        "ih", B.pi("f", cc.boolfn_ty, lambda f: B.arrow(pr.nat_lt(n1, d), hm.is_h2mixed(d, n1, f))),
                        lambda ih: B.lam(
                            "f", cc.boolfn_ty,
                            lambda f: B.lam(
                                "hlt", pr.nat_lt(B.succ(n1), d),
                                lambda hlt: pair_f(
                                    B.arrow(pr.nat_le(d, B.succ(n1)), hm.is_2mixed(B.succ(n1), f)),
                                    B.pi("p", B.nat(), lambda p: B.arrow(pr.nat_lt(p, B.succ(n1)), B.pi("b", B.bool_t(), lambda b: hm.is_h2mixed(d, n1, hm.restrict_fn(f, p, b))))),
                                    B.lam(
                                        "hle", pr.nat_le(d, B.succ(n1)),
                                        lambda hle: exfalso_f(
                                            hm.is_2mixed(B.succ(n1), f),
                                            B.app(B.const(pr.nat_lt_irrefl_d), B.succ(n1), B.app(B.const(pr.nat_le_trans_d), B.succ(B.succ(n1)), d, B.succ(n1), hlt, hle)),
                                        ),
                                    ),
                                    B.lam(
                                        "p", B.nat(),
                                        lambda p: lam_const(
                                            pr.nat_lt(p, B.succ(n1)),
                                            B.lam(
                                                "b", B.bool_t(),
                                                lambda b: B.app(
                                                    ih, hm.restrict_fn(f, p, b),
                                                    B.app(B.const(pr.nat_le_trans_d), B.succ(n1), B.succ(B.succ(n1)), d, B.app(B.const(pr.nat_le_succ_r_d), B.succ(n1), B.succ(n1), B.app(B.const(pr.nat_le_refl_d), B.succ(n1))), hlt),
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

    # 3. Generic 2-coordinate update witness builder `d_mk_pair_on_2`
    upd2 = lambda z, i, a, j, b: B.lam(
        "k", B.nat(),
        lambda k: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(k, j)), a, pr.eq_b(k, i)),
    )
    d_mk_pair_on_2 = sb.add_import_def(
        B.pis(
            [("i", B.nat()), ("j", B.nat()), ("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t()), ("z", cc.assign_ty), ("f", cc.boolfn_ty)],
            lambda i, j, a1, b1, a2, b2, z, f: B.arrow(
                not_f(B.idf(B.nat(), i, j)),
                B.arrow(
                    not_f(B.idf(B.bool_t(), B.app(f, upd2(z, i, a1, j, b1)), B.app(f, upd2(z, i, a2, j, b2)))),
                    B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(i, j, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y)))))),
                ),
            ),
        ),
        B.lams(
            [("i", B.nat()), ("j", B.nat()), ("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t()), ("z", cc.assign_ty), ("f", cc.boolfn_ty)],
            lambda i, j, a1, b1, a2, b2, z, f: B.lam(
                "hne_ij", not_f(B.idf(B.nat(), i, j)),
                lambda hne_ij: B.lam(
                    "hne_f", not_f(B.idf(B.bool_t(), B.app(f, upd2(z, i, a1, j, b1)), B.app(f, upd2(z, i, a2, j, b2)))),
                    lambda hne_f: (
                        lambda x, y, heq_ji, res_ty: (
                            lambda mk_at_i, mk_at_j, mk_off: B.pair(
                                res_ty, x,
                                B.pair(
                                    B.sigma("y", cc.assign_ty, lambda yv: and_f(hm.diff_on_2(i, j, a1, b1, a2, b2, x, yv), not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, yv))))),
                                    y,
                                    pair_f(
                                        hm.diff_on_2(i, j, a1, b1, a2, b2, x, y),
                                        not_f(B.idf(B.bool_t(), B.app(f, x), B.app(f, y))),
                                        pair_f(
                                            and_f(B.idf(B.bool_t(), B.app(x, i), a1), B.idf(B.bool_t(), B.app(x, j), b1)),
                                            and_f(and_f(B.idf(B.bool_t(), B.app(y, i), a2), B.idf(B.bool_t(), B.app(y, j), b2)), B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, i)), B.arrow(not_f(B.idf(B.nat(), k, j)), B.idf(B.bool_t(), B.app(x, k), B.app(y, k)))))),
                                            pair_f(B.idf(B.bool_t(), B.app(x, i), a1), B.idf(B.bool_t(), B.app(x, j), b1), mk_at_i(a1, b1), mk_at_j(a1, b1)),
                                            pair_f(
                                                and_f(B.idf(B.bool_t(), B.app(y, i), a2), B.idf(B.bool_t(), B.app(y, j), b2)),
                                                B.pi("k", B.nat(), lambda k: B.arrow(not_f(B.idf(B.nat(), k, i)), B.arrow(not_f(B.idf(B.nat(), k, j)), B.idf(B.bool_t(), B.app(x, k), B.app(y, k))))),
                                                pair_f(B.idf(B.bool_t(), B.app(y, i), a2), B.idf(B.bool_t(), B.app(y, j), b2), mk_at_i(a2, b2), mk_at_j(a2, b2)),
                                                B.lam(
                                                    "k", B.nat(),
                                                    lambda k: B.lam(
                                                        "hki", not_f(B.idf(B.nat(), k, i)),
                                                        lambda hki: B.lam(
                                                            "hkj", not_f(B.idf(B.nat(), k, j)),
                                                            lambda hkj: pr.trans(
                                                                B.bool_t(), B.app(x, k), B.app(z, k), B.app(y, k),
                                                                mk_off(a1, b1, k, hki, hkj),
                                                                pr.sym(B.bool_t(), B.app(y, k), B.app(z, k), mk_off(a2, b2, k, hki, hkj)),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        hne_f,
                                    ),
                                ),
                            )
                        )(
                            lambda a, b: pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, i), b, pr.eq_b(i, j)), a, c)), pr.eq_b(i, i), T, B.app(B.const(pr.nat_eq_b_refl_d), i)),
                            lambda a, b: pr.trans(
                                B.bool_t(),
                                bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, j), b, pr.eq_b(j, j)), a, pr.eq_b(j, i)),
                                bool_if(B.bool_t(), B.app(z, j), b, pr.eq_b(j, j)),
                                b,
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, j), b, pr.eq_b(j, j)), a, c)), pr.eq_b(j, i), F, heq_ji),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(z, j), b, c)), pr.eq_b(j, j), T, B.app(B.const(pr.nat_eq_b_refl_d), j)),
                            ),
                            lambda a, b, k, hki, hkj: pr.trans(
                                B.bool_t(),
                                bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(k, j)), a, pr.eq_b(k, i)),
                                bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(k, j)),
                                B.app(z, k),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), bool_if(B.bool_t(), B.app(z, k), b, pr.eq_b(k, j)), a, c)), pr.eq_b(k, i), F, B.app(B.const(pr.nat_eq_b_false_of_ne_d), k, i, hki)),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(z, k), b, c)), pr.eq_b(k, j), F, B.app(B.const(pr.nat_eq_b_false_of_ne_d), k, j, hkj)),
                            ),
                        )
                    )(
                        upd2(z, i, a1, j, b1),
                        upd2(z, i, a2, j, b2),
                        B.app(B.const(pr.nat_eq_b_false_of_ne_d), j, i, B.lam("h", B.idf(B.nat(), j, i), lambda h: B.app(hne_ij, pr.sym(B.nat(), j, i, h)))),
                        B.sigma("x", cc.assign_ty, lambda xv: B.sigma("y", cc.assign_ty, lambda yv: and_f(hm.diff_on_2(i, j, a1, b1, a2, b2, xv, yv), not_f(B.idf(B.bool_t(), B.app(f, xv), B.app(f, yv)))))),
                    ),
                ),
            ),
        ),
    )

    d_tf_ne = sb.add_import_def(not_f(B.idf(B.bool_t(), T, F)), B.lam("h", B.idf(B.bool_t(), T, F), lambda h: pr.true_ne_false(h)))
    d_ft_ne = sb.add_import_def(not_f(B.idf(B.bool_t(), F, T)), B.lam("h", B.idf(B.bool_t(), F, T), lambda h: pr.false_ne_true(h)))

    def _mk_const_assign(z_mask: int) -> Expr:
        bits = [bf((z_mask >> k) & 1) for k in range(4)]

        def _rec(idx: int, iv: Expr) -> Expr:
            if idx >= 4:
                return F
            return B.nat_rec(
                lam_const(B.nat(), B.bool_t()),
                bits[idx],
                B.lam("r", B.nat(), lambda r: lam_const(B.bool_t(), _rec(idx + 1, r))),
                iv,
            )

        return B.lam("k", B.nat(), lambda k: _rec(0, k))

    def _lt4_absurd(k_ge4: Expr, hlt4: Expr, target_ty: Expr) -> Expr:
        # `k_ge4 = succ(succ(succ(succ m))) < 4` -> `succ m <= 0` -> `Empty`!
        h3 = B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(B.succ(B.succ(k_ge4)))), B.nat_lit(3), hlt4)
        h2 = B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(B.succ(k_ge4))), B.nat_lit(2), h3)
        h1 = B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(k_ge4)), B.nat_lit(1), h2)
        h0 = B.app(B.const(pr.nat_le_pred_both_d), B.succ(k_ge4), B.zero(), h1)
        return exfalso_f(target_ty, B.app(B.const(pr.nat_not_succ_le_zero_d), k_ge4, h0))

    # 4. 12 tiny per-`(i, j)` imports (`i != j` in `0..3`), each a 16-leaf `Bool.rec` over `(a1, b1, a2, b2)`
    d_ij: Dict[Tuple[int, int], ImportHandle] = {}
    for i_v in range(4):
        for j_v in range(4):
            if i_v == j_v:
                continue
            i_e, j_e = B.nat_lit(i_v), B.nat_lit(j_v)
            hne_ij_pf = B.lam(
                "heq", B.idf(B.nat(), i_e, j_e),
                lambda heq, ie=i_e, je=j_e: pr.true_ne_false(
                    pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u, ie2=ie: pr.eq_b(ie2, u)), ie, je, heq)
                ),
            )

            def _leaf(a1_v: int, b1_v: int, a2_v: int, b2_v: int, iv: int = i_v, jv: int = j_v, ie: Expr = i_e, je: Expr = j_e, hne_ij_e: Expr = hne_ij_pf) -> Expr:
                a1_e, b1_e, a2_e, b2_e = bf(a1_v), bf(b1_v), bf(a2_v), bf(b2_v)
                g_ty = B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(ie, je, a1_e, b1_e, a2_e, b2_e, x, y), not_f(B.idf(B.bool_t(), B.app(B.const(d_f4_fn), x), B.app(B.const(d_f4_fn), y))))))
                if a1_v == a2_v and b1_v == b2_v:
                    return B.lam(
                        "hne", not_f(and_f(B.idf(B.bool_t(), a1_e, a2_e), B.idf(B.bool_t(), b1_e, b2_e))),
                        lambda hne: exfalso_f(g_ty, B.app(hne, pair_f(B.idf(B.bool_t(), a1_e, a2_e), B.idf(B.bool_t(), b1_e, b2_e), B.refl_f(B.bool_t(), a1_e), B.refl_f(B.bool_t(), b1_e)))),
                    )
                chosen_z = -1
                chosen_fx = -1
                for z_m in range(16):
                    mx = (z_m & ~(1 << iv) & ~(1 << jv)) | (a1_v << iv) | (b1_v << jv)
                    my = (z_m & ~(1 << iv) & ~(1 << jv)) | (a2_v << iv) | (b2_v << jv)
                    fx = (F4_TRUTH_TABLE >> mx) & 1
                    fy = (F4_TRUTH_TABLE >> my) & 1
                    if fx != fy:
                        chosen_z = z_m
                        chosen_fx = fx
                        break
                assert chosen_z >= 0
                return lam_const(
                    not_f(and_f(B.idf(B.bool_t(), a1_e, a2_e), B.idf(B.bool_t(), b1_e, b2_e))),
                    B.app(
                        B.const(d_mk_pair_on_2),
                        ie, je, a1_e, b1_e, a2_e, b2_e,
                        _mk_const_assign(chosen_z), B.const(d_f4_fn),
                        hne_ij_e,
                        B.const(d_tf_ne if chosen_fx == 1 else d_ft_ne),
                    ),
                )

            def _pair_ty(a1: Expr, b1: Expr, a2: Expr, b2: Expr, ie: Expr = i_e, je: Expr = j_e) -> Expr:
                return B.arrow(
                    not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                    B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(ie, je, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(B.const(d_f4_fn), x), B.app(B.const(d_f4_fn), y)))))),
                )

            def _rec_bools(depth: int, chosen_vs: List[int], chosen_es: List[Expr], pt=_pair_ty) -> Expr:
                if depth == 4:
                    return _leaf(chosen_vs[0], chosen_vs[1], chosen_vs[2], chosen_vs[3])

                def _mot(bv: Expr) -> Expr:
                    rem_names = [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())][depth + 1 :]
                    return B.pis(rem_names, lambda *rest: pt(*(chosen_es + [bv] + list(rest))))

                return B.lam(
                    f"v{depth}", B.bool_t(),
                    lambda vd: B.bool_rec(
                        B.lam(f"m{depth}", B.bool_t(), _mot),
                        _rec_bools(depth + 1, chosen_vs + [0], chosen_es + [F], pt),
                        _rec_bools(depth + 1, chosen_vs + [1], chosen_es + [T], pt),
                        vd,
                    ),
                )

            ij_ty = B.pis([("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())], _pair_ty)
            d_ij[(i_v, j_v)] = sb.add_import_def(ij_ty, _rec_bools(0, [], []))

    # 5. 4 per-`i` dispatchers `d_i[0..3]` splitting `j < 4`, then `d_2mixed_f4 : Is2Mixed 4 d_f4_fn`
    def _j_body_ty(ie: Expr, jv: Expr) -> Expr:
        return B.arrow(
            and_f(pr.nat_lt(jv, B.nat_lit(4)), not_f(B.idf(B.nat(), ie, jv))),
            B.pis(
                [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                lambda a1, b1, a2, b2: B.arrow(
                    not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                    B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(ie, jv, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(B.const(d_f4_fn), x), B.app(B.const(d_f4_fn), y)))))),
                ),
            ),
        )

    def _nat_split_4(motive_fn, c0_pf, c1_pf, c2_pf, c3_pf, ge4_fn, x: Expr) -> Expr:
        return B.nat_rec(
            B.lam("k0", B.nat(), motive_fn),
            c0_pf,
            B.lam(
                "r0", B.nat(),
                lambda r0: lam_const(
                    motive_fn(r0),
                    B.nat_rec(
                        B.lam("k1", B.nat(), lambda k1: motive_fn(B.succ(k1))),
                        c1_pf,
                        B.lam(
                            "r1", B.nat(),
                            lambda r1: lam_const(
                                motive_fn(B.succ(r1)),
                                B.nat_rec(
                                    B.lam("k2", B.nat(), lambda k2: motive_fn(B.succ(B.succ(k2)))),
                                    c2_pf,
                                    B.lam(
                                        "r2", B.nat(),
                                        lambda r2: lam_const(
                                            motive_fn(B.succ(B.succ(r2))),
                                            B.nat_rec(
                                                B.lam("k3", B.nat(), lambda k3: motive_fn(B.succ(B.succ(B.succ(k3))))),
                                                c3_pf,
                                                B.lam("r3", B.nat(), lambda r3: lam_const(motive_fn(B.succ(B.succ(B.succ(r3)))), ge4_fn(r3))),
                                                r2,
                                            ),
                                        ),
                                    ),
                                    r1,
                                ),
                            ),
                        ),
                        r0,
                    ),
                ),
            ),
            x,
        )

    d_i: List[ImportHandle] = []
    for i_v in range(4):
        i_e = B.nat_lit(i_v)

        def _mk_j_case(j_v: int, iv: int = i_v, ie: Expr = i_e) -> Expr:
            je = B.nat_lit(j_v)
            if j_v == iv:
                ret_ty = B.pis(
                    [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                    lambda a1, b1, a2, b2: B.arrow(
                        not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                        B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(ie, je, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(B.const(d_f4_fn), x), B.app(B.const(d_f4_fn), y)))))),
                    ),
                )
                return B.lam(
                    "hj", and_f(pr.nat_lt(je, B.nat_lit(4)), not_f(B.idf(B.nat(), ie, je))),
                    lambda hj: exfalso_f(ret_ty, B.app(B.snd(hj), B.refl_f(B.nat(), ie))),
                )
            return lam_const(and_f(pr.nat_lt(je, B.nat_lit(4)), not_f(B.idf(B.nat(), ie, je))), B.const(d_ij[(iv, j_v)]))

        def _mk_j_ge4(r3: Expr, ie: Expr = i_e) -> Expr:
            je = B.succ(B.succ(B.succ(B.succ(r3))))
            ret_ty = B.pis(
                [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                lambda a1, b1, a2, b2: B.arrow(
                    not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                    B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(ie, je, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(B.const(d_f4_fn), x), B.app(B.const(d_f4_fn), y)))))),
                ),
            )
            return B.lam(
                "hj", and_f(pr.nat_lt(je, B.nat_lit(4)), not_f(B.idf(B.nat(), ie, je))),
                lambda hj: _lt4_absurd(r3, B.fst(hj), ret_ty),
            )

        di_ty = B.pi("j", B.nat(), lambda j, ie=i_e: _j_body_ty(ie, j))
        di_pf = B.lam(
            "j", B.nat(),
            lambda j, ie=i_e, c0=_mk_j_case(0), c1=_mk_j_case(1), c2=_mk_j_case(2), c3=_mk_j_case(3), g4=_mk_j_ge4: _nat_split_4(
                lambda jv: _j_body_ty(ie, jv), c0, c1, c2, c3, g4, j
            ),
        )
        d_i.append(sb.add_import_def(di_ty, di_pf))

    def _i_body_ty(iv: Expr) -> Expr:
        return B.pi(
            "j", B.nat(),
            lambda j: B.arrow(
                and_f(pr.nat_lt(iv, B.nat_lit(4)), and_f(pr.nat_lt(j, B.nat_lit(4)), not_f(B.idf(B.nat(), iv, j)))),
                B.pis(
                    [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                    lambda a1, b1, a2, b2: B.arrow(
                        not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                        B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(iv, j, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(B.const(d_f4_fn), x), B.app(B.const(d_f4_fn), y)))))),
                    ),
                ),
            ),
        )

    def _mk_i_case(i_v: int) -> Expr:
        ie = B.nat_lit(i_v)
        return B.lam(
            "j", B.nat(),
            lambda j: B.lam(
                "hij", and_f(pr.nat_lt(ie, B.nat_lit(4)), and_f(pr.nat_lt(j, B.nat_lit(4)), not_f(B.idf(B.nat(), ie, j)))),
                lambda hij: B.app(B.const(d_i[i_v]), j, B.snd(hij)),
            ),
        )

    def _mk_i_ge4(r3: Expr) -> Expr:
        ie = B.succ(B.succ(B.succ(B.succ(r3))))
        return B.lam(
            "j", B.nat(),
            lambda j: B.lam(
                "hij", and_f(pr.nat_lt(ie, B.nat_lit(4)), and_f(pr.nat_lt(j, B.nat_lit(4)), not_f(B.idf(B.nat(), ie, j)))),
                lambda hij: _lt4_absurd(
                    r3, B.fst(hij),
                    B.pis(
                        [("a1", B.bool_t()), ("b1", B.bool_t()), ("a2", B.bool_t()), ("b2", B.bool_t())],
                        lambda a1, b1, a2, b2: B.arrow(
                            not_f(and_f(B.idf(B.bool_t(), a1, a2), B.idf(B.bool_t(), b1, b2))),
                            B.sigma("x", cc.assign_ty, lambda x: B.sigma("y", cc.assign_ty, lambda y: and_f(hm.diff_on_2(ie, j, a1, b1, a2, b2, x, y), not_f(B.idf(B.bool_t(), B.app(B.const(d_f4_fn), x), B.app(B.const(d_f4_fn), y)))))),
                        ),
                    ),
                ),
            ),
        )

    d_2mixed_f4 = sb.add_import_def(
        hm.is_2mixed(B.nat_lit(4), B.const(d_f4_fn)),
        B.lam(
            "i", B.nat(),
            lambda i: _nat_split_4(_i_body_ty, _mk_i_case(0), _mk_i_case(1), _mk_i_case(2), _mk_i_case(3), _mk_i_ge4, i),
        ),
    )

    # 6. `d_antivac_f4 : IsH2Mixed 4 4 d_f4_fn`
    d_antivac_f4 = sb.add_import_def(
        hm.is_h2mixed(B.nat_lit(4), B.nat_lit(4), B.const(d_f4_fn)),
        pair_f(
            B.arrow(pr.nat_le(B.nat_lit(4), B.nat_lit(4)), hm.is_2mixed(B.nat_lit(4), B.const(d_f4_fn))),
            B.pi("p", B.nat(), lambda p: B.arrow(pr.nat_lt(p, B.nat_lit(4)), B.pi("b", B.bool_t(), lambda b: hm.is_h2mixed(B.nat_lit(4), B.nat_lit(3), hm.restrict_fn(B.const(d_f4_fn), p, b))))),
            lam_const(pr.nat_le(B.nat_lit(4), B.nat_lit(4)), B.const(d_2mixed_f4)),
            B.lam(
                "p", B.nat(),
                lambda p: lam_const(
                    pr.nat_lt(p, B.nat_lit(4)),
                    B.lam(
                        "b", B.bool_t(),
                        lambda b: B.app(B.const(d_h2mixed_of_lt), B.nat_lit(4), B.nat_lit(3), hm.restrict_fn(B.const(d_f4_fn), p, b), pr.nat_le_const(4, 4)),
                    ),
                ),
            ),
        ),
    )
    return d_f4_fn, d_antivac_f4


def build_hunt_a_u2_3p2n_slab(out_dir: Path = HUNT_A_OUT_DIR) -> Dict[str, Any]:
    """Build and Ring-2 opposite-CCX certify the 100% CLOSED `U2 >= 16/5 n - 17/5 d` (`3276 q10`) slab."""
    out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter_ns()

    sb = B.SlabBuilder()
    pr = CompPrelude(sb)
    cc = CircuitCore(sb, pr)
    ge = GateElimPrelude(sb, pr, cc)
    gk = GateElimKernel(sb, pr, cc, ge)
    rw = CircuitRewire(sb, pr, cc, ge, gk)
    gt = GateElimTools(rw)
    hm = H2MixedCore(sb, pr, cc, ge, rw)
    fg = Fge2Core(hm)
    ut = U2ElimTools(fg, gt)
    e3 = U2Elim3p2n(ut)
    fin = U2Elim3p2nFinal(e3)
    d_f4_fn, d_antivac_f4 = build_u2_f4_antivac(hm)

    # Zone-A WordSlice 1: `PVSNPGEL` certificate pinned LIVE into `u2_h2mixed_all_n_lb_3p2n`
    # Amortized potential `Phi = 5*s + F_ge2`: every 1-variable step drops `Phi` by `>= 17` (`17*n <= 5*s + F_ge2 + 17*d -> 16*n <= 5*s + 17*d`).
    u2_3p2n_branches: List[Tuple[int, int, int, int]] = [
        (0, 0, 5, 0),   # Prepass 1 & 2: dead or degenerate gate deletion (`ds=1, dF>=0 -> dPhi>=5`)
        (1, 1, 17, 1),  # Branch 1+2: `wcnt(p)+wcnt(g0)>=4` (`ds>=3, dF>=2 -> dPhi>=17` or `ds>=4, dF>=0 -> dPhi>=20`)
        (2, 0, 5, 2),   # Branch 3a: diamond `c0=k1` or `c0=k2` collapses via `U2` gate replacement (`ds=1, dF>=0 -> dPhi>=5`); Branch 3b absurd by `2-mixed`
        (3, 1, 17, 3),  # Branch 4: `wcnt(k1)>=2` or `wcnt(k2)>=2` -> `ds>=3, dF>=2 -> dPhi>=17` or `ds>=4`
        (4, 1, 17, 4),  # Branch 5 (5a-i, 5a-ii, 5b-i, 5b-ii): `wcnt(k1)<=1 /\ wcnt(k2)<=1` -> `ds=3, dF>=2` or `ds=4, dF>=-2` -> `dPhi>=17`
    ]
    gel_u2_3p2n = pack_gate_elim_slice(
        basis_id=BASIS_U2,
        family_id=TARGET_FN_H2MIXED_F4,
        slope_num=16,
        slope_den=5,
        offset_c=17,
        base_n0=4,
        base_size_lb=9,
        branches=u2_3p2n_branches,
    )
    ws_gel = sb.add_import_def(B.word_slice(), B.word_slice_lit(gel_u2_3p2n))

    # Zone-A WordSlice 2: tight 9-gate `U2` witness for `2-mixed` `f_4 = 0xeb60`
    wit_f4 = pack_circuit_slice(
        n_vars=4,
        basis_id=BASIS_U2,
        out_wire=F4_OUT_WIRE,
        target_fn_id=TARGET_FN_H2MIXED_F4,
        expected_tt=F4_TRUTH_TABLE,
        gates=F4_U2_GATES,
    )
    ws_f4 = sb.add_import_def(B.word_slice(), B.word_slice_lit(wit_f4))

    # Item 1 (100% CLOSED ALL-`n`, LIVE-pinned `ws_gel`): `∀ d n s f C, 2 <= d -> IsH2Mixed d n f -> InBasis U2 C -> Computes n s C f -> 16*n <= 5*s + 17*d`
    a_gel = cc.ws_nat_field(ws_gel, 4)
    b_gel = cc.ws_nat_field(ws_gel, 5)
    c_gel = cc.ws_nat_field(ws_gel, 6)
    u2_3p2n_closed_ty = B.pis(
        [("d", B.nat()), ("n", B.nat()), ("s", B.nat()), ("f", cc.boolfn_ty)],
        lambda d, n, s, f: B.pi(
            "C", cc.circuit_ty(n, s),
            lambda C: B.arrow(
                pr.nat_le(B.nat_lit(2), d),
                B.arrow(
                    hm.is_h2mixed(d, n, f),
                    B.arrow(
                        cc.in_basis(n, s, B.const(cc.basis_u2_d), C),
                        B.arrow(
                            cc.computes(n, s, C, f),
                            pr.nat_le(pr.mul(a_gel, n), pr.add(pr.mul(b_gel, s), pr.mul(c_gel, d))),
                        ),
                    ),
                ),
            ),
        ),
    )
    u2_3p2n_closed_pf = cc.bind_ws_pin(ws_gel, gel_u2_3p2n, B.const(fin.d_u2_3p2n_lb))
    sb.add_thm(u2_3p2n_closed_ty, u2_3p2n_closed_pf, name="u2_h2mixed_all_n_lb_3p2n")

    # Item 2 (100% CLOSED Constructive Anti-Vacuity): `∃ f, IsH2Mixed 4 4 f ∧ (∀ x, f x = d_f4_fn x)`
    antivac_ty = B.sigma(
        "f", cc.boolfn_ty,
        lambda f: and_f(
            hm.is_h2mixed(B.nat_lit(4), B.nat_lit(4), f),
            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(B.const(d_f4_fn), x))),
        ),
    )
    antivac_pf = B.pair(
        antivac_ty,
        B.const(d_f4_fn),
        pair_f(
            hm.is_h2mixed(B.nat_lit(4), B.nat_lit(4), B.const(d_f4_fn)),
            B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(d_f4_fn), x), B.app(B.const(d_f4_fn), x))),
            B.const(d_antivac_f4),
            B.lam("x", cc.assign_ty, lambda x: B.refl_f(B.bool_t(), B.app(B.const(d_f4_fn), x))),
        ),
    )
    sb.add_thm(antivac_ty, antivac_pf, name="antivac_h2mixed_f4_d4_n4")

    # Item 3 (100% CLOSED LIVE-bound 9-gate `U2` witness for `f_4 = 0xeb60` decoded from `ws_f4`)
    f4_ckt = cc.mk_circuit_from_ws(ws_f4, 4, F4_U2_GATES, F4_OUT_WIRE)
    f4_wit_ty = B.sigma(
        "C", cc.circuit_ty(cc.ws_nat_field(ws_f4, 2), cc.ws_nat_field(ws_f4, 3)),
        lambda C: and_f(
            cc.in_basis(cc.ws_nat_field(ws_f4, 2), cc.ws_nat_field(ws_f4, 3), B.const(cc.basis_u2_d), C),
            cc.computes(cc.ws_nat_field(ws_f4, 2), cc.ws_nat_field(ws_f4, 3), C, B.const(d_f4_fn)),
        ),
    )
    f4_wit_pf = cc.bind_ws_pin(
        ws_f4,
        wit_f4,
        B.pair(
            f4_wit_ty,
            f4_ckt,
            pair_f(
                cc.in_basis(B.nat_lit(4), B.nat_lit(9), B.const(cc.basis_u2_d), f4_ckt),
                cc.computes(B.nat_lit(4), B.nat_lit(9), f4_ckt, B.const(d_f4_fn)),
                cc.prove_concrete_in_basis(4, BASIS_U2, F4_U2_GATES, f4_ckt),
                cc.prove_concrete_computes_linear(4, F4_U2_GATES, F4_OUT_WIRE, f4_ckt, B.const(d_f4_fn)),
            ),
        ),
    )
    sb.add_thm(f4_wit_ty, f4_wit_pf, name="u2_h2mixed_f4_witness_ub")

    built = sb.build()
    build_wall_ns = time.perf_counter_ns() - t0
    slab_path = out_dir.joinpath("hunt_a_u2_3p2n.slab")
    slab_path.write_bytes(built.slab_bytes)

    par = verify_opposite_ccx_parity(slab_path)
    assert par["ok"], f"hunt_a_u2_3p2n Ring-2 opposite-CCX parity failed: {par}"

    sidecar: Dict[str, Any] = {
        "id": "HUNT-A-U2-H2MIXED-3P2N",
        "kind": "PVSNPGEL",
        "basis_id": BASIS_U2,
        "family_id": TARGET_FN_H2MIXED_F4,
        "slope_num": 16,
        "slope_den": 5,
        "slope_q10": 3276,
        "offset_num_per_d": 17,
        "offset_den_per_d": 5,
        "base_n0": 4,
        "base_size_lb": 9,
        "branches": [[b[0], b[1], b[2], b[3]] for b in u2_3p2n_branches],
        "tight_witness_f4": {
            "kind": "PVSNPCKT",
            "n_vars": 4,
            "n_gates": 9,
            "basis_id": BASIS_U2,
            "out_wire": F4_OUT_WIRE,
            "target_fn_id": TARGET_FN_H2MIXED_F4,
            "expected_tt": F4_TRUTH_TABLE,
            "gates": [[op, i1, i2] for (op, i1, i2) in F4_U2_GATES],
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
    sidecar_path = out_dir.joinpath("hunt_a_u2_3p2n.json")
    sidecar_path.write_text(json.dumps(sidecar, indent=2) + "\n", encoding="utf-8")
    return sidecar


if __name__ == "__main__":
    res = build_hunt_a_u2_3p2n_slab()
    print(
        f"{res['id']}: PASS ok={res['parity']['ok']} r_n={res['parity']['r_n']} "
        f"items={res['item_count']} slab_bytes={res['slab_bytes']} wall_ns={res['parity']['wall_ns']}"
    )
    for nm, cid, nc in zip(res["item_names"], res["claim_cids"], res["node_counts"]):
        print(f"  item {nm}: cid={cid} nodes={nc}")
