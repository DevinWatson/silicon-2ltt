"""Verified `2LTT-SILICON-A` Module-A Proof Combinators & Generic `SilVM-0` Hoare Lifter.

Clean-Sheet Master Plan v3.3 (`Bench-v3-Alpha`, Phase 2A).
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`).

Key `2LTT-SILICON-A` Engineering Law:
  - Every core combinator (`transport_f`, `idf_sym`, `idf_trans`, `idf_cong`, `bool_cases_eq`,
    `or_elim_f`, `true_ne_false`, `false_ne_true`) and every per-PC Hoare transition proof
    (`step_pc_k`) is emitted as a checked `KIND_DEF` `ImportSig` whose type is a pure `OP_PI`.
  - That guarantees O(1) type lookup via `R-CONST` (avoiding `R-LAM` `ClosLamCod` exponential
    re-inference on nested applications) and gives every `ImportSig` its own fresh budget.
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Callable, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from units import slir_v3 as M  # noqa: E402
from units import silvm_asm as S  # noqa: E402

Expr = B.Expr
ImportHandle = B.ImportHandle


def lam_const(dom: Expr, body: Expr) -> Expr:
    """Safe constant lambda (never triggers Expr.__call__ in builder_v3.lam!)."""
    return B.lam("_", dom, lambda _: body)


def bool_if(res_ty: Expr, on_false: Expr, on_true: Expr, b: Expr) -> Expr:
    return B.bool_rec(lam_const(B.bool_t(), res_ty), on_false, on_true, b)


def lazy_if_ty(on_false: Expr, on_true: Expr, b: Expr) -> Expr:
    """Thunked `Sort(F, 0)` branch: prevents CBV `OP_BOOL_REC` from evaluating untaken PC invariants!"""
    return B.app(
        B.bool_rec(
            lam_const(B.bool_t(), B.arrow(B.unit(), B.sort_f(0))),
            lam_const(B.unit(), on_false),
            lam_const(B.unit(), on_true),
            b,
        ),
        B.tt(),
    )


def not_f(a: Expr) -> Expr:
    return B.arrow(a, B.empty())


def and_f(a: Expr, b: Expr) -> Expr:
    return B.prod(a, b)


def pair_f(a: Expr, b: Expr, x: Expr, y: Expr) -> Expr:
    return B.pair(B.prod(a, b), x, y)


def or_f(a: Expr, b: Expr) -> Expr:
    return B.sigma(
        "tag",
        B.bool_t(),
        lambda tag: bool_if(B.sort_f(0), a, b, tag),
    )


def inl_f(a: Expr, b: Expr, x: Expr) -> Expr:
    return B.pair(or_f(a, b), B.false_v(), x)


def inr_f(a: Expr, b: Expr, y: Expr) -> Expr:
    return B.pair(or_f(a, b), B.true_v(), y)


def bool_not(b: Expr) -> Expr:
    return bool_if(B.bool_t(), B.true_v(), B.false_v(), b)


def bool_and(a: Expr, b: Expr) -> Expr:
    return bool_if(B.bool_t(), B.false_v(), b, a)


def bool_or(a: Expr, b: Expr) -> Expr:
    return bool_if(B.bool_t(), b, B.true_v(), a)


def bool_xor(a: Expr, b: Expr) -> Expr:
    return bool_if(B.bool_t(), b, bool_not(b), a)


def bool_eq(a: Expr, b: Expr) -> Expr:
    return bool_if(B.bool_t(), bool_not(b), b, a)


def bool_to_w64(b: Expr) -> Expr:
    return bool_if(B.w64(), B.w64_lit(0), B.w64_lit(1), b)


def exfalso_f(target_ty: Expr, e: Expr) -> Expr:
    return B.empty_rec(lam_const(B.empty(), target_ty), e)


# ---------------------------------------------------------------------------
# Shared Module-A Prelude (All `KIND_DEF` Imports — Zero Unproven `THM`s!)
# ---------------------------------------------------------------------------

class ModAPrelude:
    """Verified `DEF`-backed equality, logic, Nat, IntZ, and VMState prelude."""

    def __init__(self, sb: B.SlabBuilder, *, include_intz: bool = True) -> None:
        self.sb = sb
        self.include_intz = include_intz

        # 0. Core equality & Bool DEF combinators (Sort(F, 0) -> pure OP_PI types!)
        self.d_transport = sb.add_import_def(
            B.pi(
                "A",
                B.sort_f(0),
                lambda a: B.pi(
                    "P",
                    B.arrow(a, B.sort_f(0)),
                    lambda p: B.pis(
                        [("x", a), ("y", a)],
                        lambda x, y: B.arrow(B.idf(a, x, y), B.arrow(B.app(p, x), B.app(p, y))),
                    ),
                ),
            ),
            B.lam(
                "A",
                B.sort_f(0),
                lambda a: B.lam(
                    "P",
                    B.arrow(a, B.sort_f(0)),
                    lambda p: B.lams(
                        [("x", a), ("y", a)],
                        lambda x, y: B.lam(
                            "eq",
                            B.idf(a, x, y),
                            lambda eq: B.lam(
                                "px",
                                B.app(p, x),
                                lambda px: B.j_f(
                                    a,
                                    x,
                                    B.lam("yv", a, lambda yv: lam_const(B.idf(a, x, yv), B.app(p, yv))),
                                    px,
                                    y,
                                    eq,
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        self.d_sym = sb.add_import_def(
            B.pi(
                "A",
                B.sort_f(0),
                lambda a: B.pis(
                    [("x", a), ("y", a)],
                    lambda x, y: B.arrow(B.idf(a, x, y), B.idf(a, y, x)),
                ),
            ),
            B.lam(
                "A",
                B.sort_f(0),
                lambda a: B.lams(
                    [("x", a), ("y", a)],
                    lambda x, y: B.lam(
                        "eq",
                        B.idf(a, x, y),
                        lambda eq: B.j_f(
                            a,
                            x,
                            B.lam("yv", a, lambda yv: lam_const(B.idf(a, x, yv), B.idf(a, yv, x))),
                            B.refl_f(a, x),
                            y,
                            eq,
                        ),
                    ),
                ),
            ),
        )

        self.d_trans = sb.add_import_def(
            B.pi(
                "A",
                B.sort_f(0),
                lambda a: B.pis(
                    [("x", a), ("y", a), ("z", a)],
                    lambda x, y, z: B.arrow(B.idf(a, x, y), B.arrow(B.idf(a, y, z), B.idf(a, x, z))),
                ),
            ),
            B.lam(
                "A",
                B.sort_f(0),
                lambda a: B.lams(
                    [("x", a), ("y", a), ("z", a)],
                    lambda x, y, z: B.lam(
                        "p",
                        B.idf(a, x, y),
                        lambda p: B.lam(
                            "q",
                            B.idf(a, y, z),
                            lambda q: B.j_f(
                                a,
                                y,
                                B.lam("zv", a, lambda zv: lam_const(B.idf(a, y, zv), B.idf(a, x, zv))),
                                p,
                                z,
                                q,
                            ),
                        ),
                    ),
                ),
            ),
        )

        self.d_cong = sb.add_import_def(
            B.pis(
                [("A", B.sort_f(0)), ("B", B.sort_f(0))],
                lambda a, b: B.pi(
                    "f",
                    B.arrow(a, b),
                    lambda f: B.pis(
                        [("x", a), ("y", a)],
                        lambda x, y: B.arrow(B.idf(a, x, y), B.idf(b, B.app(f, x), B.app(f, y))),
                    ),
                ),
            ),
            B.lams(
                [("A", B.sort_f(0)), ("B", B.sort_f(0))],
                lambda a, b: B.lam(
                    "f",
                    B.arrow(a, b),
                    lambda f: B.lams(
                        [("x", a), ("y", a)],
                        lambda x, y: B.lam(
                            "p",
                            B.idf(a, x, y),
                            lambda p: B.j_f(
                                a,
                                x,
                                B.lam("yv", a, lambda yv: lam_const(B.idf(a, x, yv), B.idf(b, B.app(f, x), B.app(f, yv)))),
                                B.refl_f(b, B.app(f, x)),
                                y,
                                p,
                            ),
                        ),
                    ),
                ),
            ),
        )

        self.d_true_ne_false = sb.add_import_def(
            B.arrow(B.idf(B.bool_t(), B.true_v(), B.false_v()), B.empty()),
            B.lam(
                "h",
                B.idf(B.bool_t(), B.true_v(), B.false_v()),
                lambda h: self.transport(
                    B.bool_t(),
                    B.lam("b", B.bool_t(), lambda b: bool_if(B.sort_f(0), B.empty(), B.unit(), b)),
                    B.true_v(),
                    B.false_v(),
                    h,
                    B.tt(),
                ),
            ),
        )

        self.d_false_ne_true = sb.add_import_def(
            B.arrow(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.empty()),
            B.lam(
                "h",
                B.idf(B.bool_t(), B.false_v(), B.true_v()),
                lambda h: self.transport(
                    B.bool_t(),
                    B.lam("b", B.bool_t(), lambda b: bool_if(B.sort_f(0), B.unit(), B.empty(), b)),
                    B.false_v(),
                    B.true_v(),
                    h,
                    B.tt(),
                ),
            ),
        )

        # d_bool_cases_eq : Π (b : Bool) (R : Sort(F, 0)), (IdF Bool b false -> R) -> (IdF Bool b true -> R) -> R
        self.d_bool_cases_eq = sb.add_import_def(
            B.pis(
                [("b", B.bool_t()), ("R", B.sort_f(0))],
                lambda b, r: B.arrow(
                    B.arrow(B.idf(B.bool_t(), b, B.false_v()), r),
                    B.arrow(B.arrow(B.idf(B.bool_t(), b, B.true_v()), r), r),
                ),
            ),
            B.lams(
                [("b", B.bool_t()), ("R", B.sort_f(0))],
                lambda b, r: B.lam(
                    "ff",
                    B.arrow(B.idf(B.bool_t(), b, B.false_v()), r),
                    lambda ff: B.lam(
                        "ft",
                        B.arrow(B.idf(B.bool_t(), b, B.true_v()), r),
                        lambda ft: B.app(
                            B.bool_rec(
                                B.lam("x", B.bool_t(), lambda x: B.arrow(B.idf(B.bool_t(), b, x), r)),
                                ff,
                                ft,
                                b,
                            ),
                            B.refl_f(B.bool_t(), b),
                        ),
                    ),
                ),
            ),
        )

        # d_or_elim : Π (A B C : Sort(F,0)), (A -> C) -> (B -> C) -> or_f A B -> C
        self.d_or_elim = sb.add_import_def(
            B.pis(
                [("A", B.sort_f(0)), ("B", B.sort_f(0)), ("C", B.sort_f(0))],
                lambda a, b, c: B.arrow(B.arrow(a, c), B.arrow(B.arrow(b, c), B.arrow(or_f(a, b), c))),
            ),
            B.lams(
                [("A", B.sort_f(0)), ("B", B.sort_f(0)), ("C", B.sort_f(0))],
                lambda a, b, c: B.lam(
                    "fl",
                    B.arrow(a, c),
                    lambda fl: B.lam(
                        "fr",
                        B.arrow(b, c),
                        lambda fr: B.lam(
                            "e",
                            or_f(a, b),
                            lambda e: B.app(
                                B.bool_rec(
                                    B.lam("tag", B.bool_t(), lambda tag: B.arrow(bool_if(B.sort_f(0), a, b, tag), c)),
                                    fl,
                                    fr,
                                    B.fst(e),
                                ),
                                B.snd(e),
                            ),
                        ),
                    ),
                ),
            ),
        )

        self.d_sigma_elim = sb.add_import_def(
            B.pis(
                [("A", B.sort_f(0))],
                lambda a: B.pi(
                    "B",
                    B.arrow(a, B.sort_f(0)),
                    lambda bf: B.pi(
                        "R",
                        B.sort_f(0),
                        lambda r: B.arrow(
                            B.pi("x", a, lambda x: B.arrow(B.app(bf, x), r)),
                            B.arrow(B.sigma("x", a, lambda x: B.app(bf, x)), r),
                        ),
                    ),
                ),
            ),
            B.lam(
                "A",
                B.sort_f(0),
                lambda a: B.lam(
                    "B",
                    B.arrow(a, B.sort_f(0)),
                    lambda bf: B.lam(
                        "R",
                        B.sort_f(0),
                        lambda r: B.lam(
                            "f",
                            B.pi("x", a, lambda x: B.arrow(B.app(bf, x), r)),
                            lambda f: B.lam(
                                "p",
                                B.sigma("x", a, lambda x: B.app(bf, x)),
                                lambda p: B.app(f, B.fst(p), B.snd(p)),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # 1. Nat arithmetic DEFs
        self.nat_add = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.nat())),
            B.lam(
                "a",
                B.nat(),
                lambda a: B.lam(
                    "b",
                    B.nat(),
                    lambda b: B.nat_rec(
                        lam_const(B.nat(), B.nat()),
                        b,
                        B.lam("_", B.nat(), lambda _: B.lam("acc", B.nat(), lambda acc: B.succ(acc))),
                        a,
                    ),
                ),
            ),
        )
        self.nat_mul = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.nat())),
            B.lam(
                "a",
                B.nat(),
                lambda a: B.lam(
                    "b",
                    B.nat(),
                    lambda b: B.nat_rec(
                        lam_const(B.nat(), B.nat()),
                        B.zero(),
                        B.lam("_", B.nat(), lambda _: B.lam("acc", B.nat(), lambda acc: self.add(b, acc))),
                        a,
                    ),
                ),
            ),
        )
        self.nat_pred = sb.add_import_def(
            B.arrow(B.nat(), B.nat()),
            B.lam(
                "n",
                B.nat(),
                lambda n: B.nat_rec(
                    lam_const(B.nat(), B.nat()),
                    B.zero(),
                    B.lam("k", B.nat(), lambda k: lam_const(B.nat(), k)),
                    n,
                ),
            ),
        )
        self.nat_is_zero = sb.add_import_def(
            B.arrow(B.nat(), B.bool_t()),
            B.lam(
                "n",
                B.nat(),
                lambda n: B.nat_rec(
                    lam_const(B.nat(), B.bool_t()),
                    B.true_v(),
                    lam_const(B.nat(), lam_const(B.bool_t(), B.false_v())),
                    n,
                ),
            ),
        )

        # 2. w64_of_nat : Nat -> Word64
        self.w64_of_nat = sb.add_import_def(
            B.arrow(B.nat(), B.w64()),
            B.lam(
                "n",
                B.nat(),
                lambda n: B.nat_rec(
                    lam_const(B.nat(), B.w64()),
                    B.w64_lit(0),
                    B.lam(
                        "_",
                        B.nat(),
                        lambda _: B.lam("acc", B.w64(), lambda acc: B.w64_add_lo(acc, B.w64_lit(1), B.w64_lit(0))),
                    ),
                    n,
                ),
            ),
        )

        # 3. Core Nat proofs needed everywhere (lightweight: < 3 MB arena total!)
        self.nat_add_zero_r = self._def_nat_add_zero_r()
        self.nat_add_succ_r = self._def_nat_add_succ_r()
        self.nat_add_assoc = self._def_nat_add_assoc()
        self.nat_add_comm = self._def_nat_add_comm()
        self.nat_succ_inj = self._def_nat_succ_inj()
        self.nat_zero_ne_succ = self._def_nat_zero_ne_succ()
        self.le_trans = self._def_le_trans()
        self.nat_le_total = self._def_nat_le_total()
        self.pi_lt_zero = self._def_pi_lt_zero()
        self.pi_lt_snoc = self._def_pi_lt_snoc()
        self.pi_lt_drop = self._def_pi_lt_drop()

        # 3b. Word64 bit/XOR/OR equality helpers (used by compact SilVM-0 checkers!)
        self.w64_bit_zero_false = self._def_w64_bit_zero_false()
        self.w64_xor_zero_eq = self._def_w64_xor_zero_eq()
        self.w64_or_zero = self._def_w64_or_zero()

        # 4. Optional Exact Signed Integers `IntZ` as 1-constructor non-eta `IW_F` (so `conv` hits `V_DEF_LAZY` O(1) without eta-unfolding!)
        if include_intz:
            iz_a_ty = B.prod(B.nat(), B.nat())
            u0_f = B.unit_at(M.STAGE_F, 0)
            tt0_f = B.tt_at(M.STAGE_F, 0)
            self.intz_ty = sb.add_import_def(
                B.sort_f(0),
                B.iw_f(
                    B.unit(),
                    lam_const(B.unit(), iz_a_ty),
                    lam_const(B.unit(), lam_const(iz_a_ty, B.zero())),
                    lam_const(B.unit(), lam_const(iz_a_ty, lam_const(B.nat(), B.tt()))),
                    lam_const(B.unit(), lam_const(iz_a_ty, B.false_v())),
                    lam_const(B.unit(), lam_const(iz_a_ty, B.unit())),
                    lam_const(B.unit(), lam_const(iz_a_ty, lam_const(B.unit(), B.tt()))),
                    B.tt(),
                ),
            )
            iz = lambda: B.const(self.intz_ty)
            self.z_mk = sb.add_import_def(
                B.arrow(B.nat(), B.arrow(B.nat(), iz())),
                B.lam("p", B.nat(), lambda p: B.lam("n", B.nat(), lambda n: B.sup(iz(), pair_f(B.nat(), B.nat(), p, n), tt0_f, tt0_f))),
            )
            self.z_p = sb.add_import_def(
                B.arrow(iz(), B.nat()),
                B.lam(
                    "x",
                    iz(),
                    lambda x: B.iw_rec(
                        lam_const(B.unit(), lam_const(iz(), B.nat())),
                        B.lams(
                            [("_i", B.unit()), ("a", iz_a_ty), ("_cf", u0_f), ("_ci", u0_f), ("_ihf", u0_f), ("_ihi", u0_f)],
                            lambda _i, a, _cf, _ci, _ihf, _ihi: B.fst(a),
                        ),
                        x,
                    ),
                ),
            )
            self.z_n = sb.add_import_def(
                B.arrow(iz(), B.nat()),
                B.lam(
                    "x",
                    iz(),
                    lambda x: B.iw_rec(
                        lam_const(B.unit(), lam_const(iz(), B.nat())),
                        B.lams(
                            [("_i", B.unit()), ("a", iz_a_ty), ("_cf", u0_f), ("_ci", u0_f), ("_ihf", u0_f), ("_ihi", u0_f)],
                            lambda _i, a, _cf, _ci, _ihf, _ihi: B.snd(a),
                        ),
                        x,
                    ),
                ),
            )

            self.z_zero = sb.add_import_def(iz(), self.zmk(B.zero(), B.zero()))
            self.z_pos = sb.add_import_def(
                B.arrow(B.nat(), iz()),
                B.lam("n", B.nat(), lambda n: self.zmk(n, B.zero())),
            )
            self.z_neg_nat = sb.add_import_def(
                B.arrow(B.nat(), iz()),
                B.lam("n", B.nat(), lambda n: self.zmk(B.zero(), n)),
            )
            self.z_neg = sb.add_import_def(
                B.arrow(iz(), iz()),
                B.lam("x", iz(), lambda x: self.zmk(self.zn(x), self.zp(x))),
            )
            self.z_add = sb.add_import_def(
                B.arrow(iz(), B.arrow(iz(), iz())),
                B.lam(
                    "x",
                    iz(),
                    lambda x: B.lam(
                        "y",
                        iz(),
                        lambda y: self.zmk(self.add(self.zp(x), self.zp(y)), self.add(self.zn(x), self.zn(y))),
                    ),
                ),
            )
            self.z_mul = sb.add_import_def(
                B.arrow(iz(), B.arrow(iz(), iz())),
                B.lam(
                    "x",
                    iz(),
                    lambda x: B.lam(
                        "y",
                        iz(),
                        lambda y: self.zmk(
                            self.add(self.mul(self.zp(x), self.zp(y)), self.mul(self.zn(x), self.zn(y))),
                            self.add(self.mul(self.zp(x), self.zn(y)), self.mul(self.zn(x), self.zp(y))),
                        ),
                    ),
                ),
            )
            self.z_eq = sb.add_import_def(
                B.arrow(iz(), B.arrow(iz(), B.sort_f(0))),
                B.lam(
                    "x",
                    iz(),
                    lambda x: B.lam(
                        "y",
                        iz(),
                        lambda y: B.idf(B.nat(), self.add(self.zp(x), self.zn(y)), self.add(self.zp(y), self.zn(x))),
                    ),
                ),
            )
            self.z_nonneg = sb.add_import_def(
                B.arrow(iz(), B.sort_f(0)),
                B.lam(
                    "x",
                    iz(),
                    lambda x: B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), self.add(self.zn(x), d), self.zp(x))),
                ),
            )

            self.nat_add_cancel_l = self._def_nat_add_cancel_l()
            self.nat_mul_zero_r = self._def_nat_mul_zero_r()
            self.nat_mul_succ_r = self._def_nat_mul_succ_r()
            self.nat_mul_comm = self._def_nat_mul_comm()
            self.nat_mul_distrib_r = self._def_nat_mul_distrib_r()
            self.nat_mul_distrib_l = self._def_nat_mul_distrib_l()
            self.nat_mul_assoc = self._def_nat_mul_assoc()
            self.nat_add_4_shuffle_def = self._def_nat_add_4_shuffle()

            self.z_nonneg_zero = self._def_z_nonneg_zero()
            self.z_nonneg_add = self._def_z_nonneg_add()
            self.z_nonneg_of_eq = self._def_z_nonneg_of_eq()
            self.z_nonneg_mul_nonneg = self._def_z_nonneg_mul_nonneg()
            self.z_mul_self_nonneg = self._def_z_mul_self_nonneg()

        # 5. VMState helpers
        self.vm_with_pc_st = sb.add_import_def(
            B.arrow(B.vm_state(), B.arrow(B.w64(), B.arrow(B.w64(), B.vm_state()))),
            B.lam(
                "s",
                B.vm_state(),
                lambda s: B.lam(
                    "pc",
                    B.w64(),
                    lambda pc: B.lam(
                        "st",
                        B.w64(),
                        lambda st: B.mk_vm_state(
                            pc,
                            st,
                            [B.vm_reg(k, s) for k in range(16)],
                            B.vm_mem(s),
                        ),
                    ),
                ),
            ),
        )
        self.vm_rewrite_pc_st = self._def_vm_rewrite_pc_st()

    # --- DEF-Backed Shorthands (Zero Exponential ClosLamCod!) ---

    def transport(self, ty: Expr, pred_expr: Expr, x: Expr, y: Expr, eq_xy: Expr, px: Expr) -> Expr:
        return B.app(B.const(self.d_transport), ty, pred_expr, x, y, eq_xy, px)

    def sym(self, ty: Expr, x: Expr, y: Expr, p: Expr) -> Expr:
        return B.app(B.const(self.d_sym), ty, x, y, p)

    def trans(self, ty: Expr, x: Expr, y: Expr, z: Expr, p: Expr, q: Expr) -> Expr:
        return B.app(B.const(self.d_trans), ty, x, y, z, p, q)

    def cong(self, ty_a: Expr, ty_b: Expr, fn: Expr, x: Expr, y: Expr, p: Expr) -> Expr:
        return B.app(B.const(self.d_cong), ty_a, ty_b, fn, x, y, p)

    def true_ne_false(self, h: Expr) -> Expr:
        return B.app(B.const(self.d_true_ne_false), h)

    def false_ne_true(self, h: Expr) -> Expr:
        return B.app(B.const(self.d_false_ne_true), h)

    def bool_cases_eq(
        self,
        b: Expr,
        res_ty: Expr,
        on_false: Callable[[Expr], Expr],
        on_true: Callable[[Expr], Expr],
    ) -> Expr:
        return B.app(
            B.const(self.d_bool_cases_eq),
            b,
            res_ty,
            B.lam("hf", B.idf(B.bool_t(), b, B.false_v()), on_false),
            B.lam("ht", B.idf(B.bool_t(), b, B.true_v()), on_true),
        )

    def or_elim(self, a: Expr, b: Expr, c: Expr, fl: Expr, fr: Expr, e: Expr) -> Expr:
        return B.app(B.const(self.d_or_elim), a, b, c, fl, fr, e)

    def sigma_elim(
        self,
        a: Expr,
        b_fn: Callable[[Expr], Expr],
        r: Expr,
        body_fn: Callable[[Expr, Expr], Expr],
        pair_val: Expr,
    ) -> Expr:
        return B.app(
            B.const(self.d_sigma_elim),
            a,
            B.lam("x", a, b_fn),
            r,
            B.lam("x", a, lambda x: B.lam("hx", b_fn(x), lambda hx: body_fn(x, hx))),
            pair_val,
        )

    def w64_lit_ne(self, a_int: int, b_int: int, h_eq: Expr) -> Expr:
        assert (a_int & ((1 << 64) - 1)) != (b_int & ((1 << 64) - 1))
        h_bool = self.cong(
            B.w64(),
            B.bool_t(),
            B.lam("x", B.w64(), lambda x: B.w64_eq(x, B.w64_lit(a_int))),
            B.w64_lit(a_int),
            B.w64_lit(b_int),
            h_eq,
        )
        return self.true_ne_false(h_bool)

    def add(self, a: Expr, b: Expr) -> Expr:
        return B.app(B.const(self.nat_add), a, b)

    def mul(self, a: Expr, b: Expr) -> Expr:
        return B.app(B.const(self.nat_mul), a, b)

    def w64_nat(self, n: Expr) -> Expr:
        return B.app(B.const(self.w64_of_nat), n)

    def intz(self) -> Expr:
        return B.const(self.intz_ty)

    def zmk(self, p: Expr, n: Expr) -> Expr:
        return B.app(B.const(self.z_mk), p, n)

    def zp(self, x: Expr) -> Expr:
        return B.app(B.const(self.z_p), x)

    def zn(self, x: Expr) -> Expr:
        return B.app(B.const(self.z_n), x)

    def zadd(self, x: Expr, y: Expr) -> Expr:
        return B.app(B.const(self.z_add), x, y)

    def zmul(self, x: Expr, y: Expr) -> Expr:
        return B.app(B.const(self.z_mul), x, y)

    def zeq(self, x: Expr, y: Expr) -> Expr:
        return B.app(B.const(self.z_eq), x, y)

    def znonneg(self, x: Expr) -> Expr:
        return B.app(B.const(self.z_nonneg), x)

    def zpos(self, n: Expr) -> Expr:
        return B.app(B.const(self.z_pos), n)

    def zneg_nat(self, n: Expr) -> Expr:
        return B.app(B.const(self.z_neg_nat), n)

    def z_lit(self, v: int) -> Expr:
        if v >= 0:
            return self.zpos(B.nat_lit(v))
        return self.zneg_nat(B.nat_lit(-v))

    # --- Internal Verified Nat & IntZ Lemmas ---

    def _def_nat_add_zero_r(self) -> ImportHandle:
        ty = B.pi("a", B.nat(), lambda a: B.idf(B.nat(), self.add(a, B.zero()), a))
        body = B.lam(
            "a",
            B.nat(),
            lambda a: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.add(k, B.zero()), k)),
                B.refl_f(B.nat(), B.zero()),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.idf(B.nat(), self.add(k, B.zero()), k),
                        lambda ih: self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(k, B.zero()), k, ih),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_add_succ_r(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.idf(B.nat(), self.add(a, B.succ(b)), B.succ(self.add(a, b))))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.add(k, B.succ(b)), B.succ(self.add(k, b)))),
                B.refl_f(B.nat(), B.succ(b)),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.idf(B.nat(), self.add(k, B.succ(b)), B.succ(self.add(k, b))),
                        lambda ih: self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(k, B.succ(b)), B.succ(self.add(k, b)), ih),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_add_assoc(self) -> ImportHandle:
        ty = B.pis(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat())],
            lambda a, b, c: B.idf(B.nat(), self.add(self.add(a, b), c), self.add(a, self.add(b, c))),
        )
        body = B.lams(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat())],
            lambda a, b, c: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.add(self.add(k, b), c), self.add(k, self.add(b, c)))),
                B.refl_f(B.nat(), self.add(b, c)),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.idf(B.nat(), self.add(self.add(k, b), c), self.add(k, self.add(b, c))),
                        lambda ih: self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(self.add(k, b), c), self.add(k, self.add(b, c)), ih),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_add_comm(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.idf(B.nat(), self.add(a, b), self.add(b, a)))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.add(k, b), self.add(b, k))),
                self.sym(B.nat(), self.add(b, B.zero()), b, B.app(B.const(self.nat_add_zero_r), b)),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.idf(B.nat(), self.add(k, b), self.add(b, k)),
                        lambda ih: self.trans(
                            B.nat(),
                            B.succ(self.add(k, b)),
                            B.succ(self.add(b, k)),
                            self.add(b, B.succ(k)),
                            self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(k, b), self.add(b, k), ih),
                            self.sym(B.nat(), self.add(b, B.succ(k)), B.succ(self.add(b, k)), B.app(B.const(self.nat_add_succ_r), b, k)),
                        ),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_succ_inj(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(B.idf(B.nat(), B.succ(a), B.succ(b)), B.idf(B.nat(), a, b)))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.lam("h", B.idf(B.nat(), B.succ(a), B.succ(b)), lambda h: self.cong(B.nat(), B.nat(), B.const(self.nat_pred), B.succ(a), B.succ(b), h)),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_zero_ne_succ(self) -> ImportHandle:
        ty = B.pi("n", B.nat(), lambda n: B.arrow(B.idf(B.nat(), B.zero(), B.succ(n)), B.empty()))
        body = B.lam(
            "n",
            B.nat(),
            lambda n: B.lam("h", B.idf(B.nat(), B.zero(), B.succ(n)), lambda h: self.true_ne_false(self.cong(B.nat(), B.bool_t(), B.const(self.nat_is_zero), B.zero(), B.succ(n), h))),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_add_cancel_l(self) -> ImportHandle:
        ty = B.pis(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat())],
            lambda a, b, c: B.arrow(B.idf(B.nat(), self.add(a, b), self.add(a, c)), B.idf(B.nat(), b, c)),
        )
        body = B.lams(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat())],
            lambda a, b, c: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.arrow(B.idf(B.nat(), self.add(k, b), self.add(k, c)), B.idf(B.nat(), b, c))),
                B.lam("h", B.idf(B.nat(), b, c), lambda h: h),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.arrow(B.idf(B.nat(), self.add(k, b), self.add(k, c)), B.idf(B.nat(), b, c)),
                        lambda ih: B.lam(
                            "h",
                            B.idf(B.nat(), B.succ(self.add(k, b)), B.succ(self.add(k, c))),
                            lambda h: B.app(ih, B.app(B.const(self.nat_succ_inj), self.add(k, b), self.add(k, c), h)),
                        ),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_le_total(self) -> ImportHandle:
        le = lambda x, y: B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), self.add(x, d), y))
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: or_f(le(a, b), le(b, a)))
        body = B.lam(
            "a",
            B.nat(),
            lambda a: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.pi("b", B.nat(), lambda b: or_f(le(k, b), le(b, k)))),
                B.lam("b", B.nat(), lambda b: inl_f(le(B.zero(), b), le(b, B.zero()), B.pair(le(B.zero(), b), b, B.refl_f(B.nat(), b)))),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.pi("b", B.nat(), lambda b: or_f(le(k, b), le(b, k))),
                        lambda ih: B.lam(
                            "b",
                            B.nat(),
                            lambda b: B.nat_rec(
                                B.lam("m", B.nat(), lambda m: or_f(le(B.succ(k), m), le(m, B.succ(k)))),
                                inr_f(le(B.succ(k), B.zero()), le(B.zero(), B.succ(k)), B.pair(le(B.zero(), B.succ(k)), B.succ(k), B.refl_f(B.nat(), B.succ(k)))),
                                B.lam(
                                    "m",
                                    B.nat(),
                                    lambda m: B.lam(
                                        "_ihm",
                                        or_f(le(B.succ(k), m), le(m, B.succ(k))),
                                        lambda _: self.or_elim(
                                            le(k, m),
                                            le(m, k),
                                            or_f(le(B.succ(k), B.succ(m)), le(B.succ(m), B.succ(k))),
                                            B.lam(
                                                "p",
                                                le(k, m),
                                                lambda p: inl_f(
                                                    le(B.succ(k), B.succ(m)),
                                                    le(B.succ(m), B.succ(k)),
                                                    B.pair(le(B.succ(k), B.succ(m)), B.fst(p), self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(k, B.fst(p)), m, B.snd(p))),
                                                ),
                                            ),
                                            B.lam(
                                                "q",
                                                le(m, k),
                                                lambda q: inr_f(
                                                    le(B.succ(k), B.succ(m)),
                                                    le(B.succ(m), B.succ(k)),
                                                    B.pair(le(B.succ(m), B.succ(k)), B.fst(q), self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(m, B.fst(q)), k, B.snd(q))),
                                                ),
                                            ),
                                            B.app(ih, m),
                                        ),
                                    ),
                                ),
                                b,
                            ),
                        ),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_mul_zero_r(self) -> ImportHandle:
        ty = B.pi("a", B.nat(), lambda a: B.idf(B.nat(), self.mul(a, B.zero()), B.zero()))
        body = B.lam(
            "a",
            B.nat(),
            lambda a: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.mul(k, B.zero()), B.zero())),
                B.refl_f(B.nat(), B.zero()),
                B.lam("k", B.nat(), lambda k: B.lam("ih", B.idf(B.nat(), self.mul(k, B.zero()), B.zero()), lambda ih: ih)),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_mul_succ_r(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.idf(B.nat(), self.mul(a, B.succ(b)), self.add(a, self.mul(a, b))))

        def step_fn(k: Expr, b: Expr, ih: Expr) -> Expr:
            kb = self.mul(k, b)
            p1 = self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(b, x)), self.mul(k, B.succ(b)), self.add(k, kb), ih)
            p2 = self.sym(B.nat(), self.add(self.add(b, k), kb), self.add(b, self.add(k, kb)), B.app(B.const(self.nat_add_assoc), b, k, kb))
            p3 = self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(x, kb)), self.add(b, k), self.add(k, b), B.app(B.const(self.nat_add_comm), b, k))
            p4 = B.app(B.const(self.nat_add_assoc), k, b, kb)
            t12 = self.trans(B.nat(), self.add(b, self.mul(k, B.succ(b))), self.add(b, self.add(k, kb)), self.add(self.add(b, k), kb), p1, p2)
            t34 = self.trans(B.nat(), self.add(self.add(b, k), kb), self.add(self.add(k, b), kb), self.add(k, self.add(b, kb)), p3, p4)
            inner = self.trans(B.nat(), self.add(b, self.mul(k, B.succ(b))), self.add(self.add(b, k), kb), self.add(k, self.add(b, kb)), t12, t34)
            return self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(b, self.mul(k, B.succ(b))), self.add(k, self.add(b, kb)), inner)

        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.mul(k, B.succ(b)), self.add(k, self.mul(k, b)))),
                B.refl_f(B.nat(), B.zero()),
                B.lam("k", B.nat(), lambda k: B.lam("ih", B.idf(B.nat(), self.mul(k, B.succ(b)), self.add(k, self.mul(k, b))), lambda ih: step_fn(k, b, ih))),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_mul_comm(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.idf(B.nat(), self.mul(a, b), self.mul(b, a)))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.mul(k, b), self.mul(b, k))),
                self.sym(B.nat(), self.mul(b, B.zero()), B.zero(), B.app(B.const(self.nat_mul_zero_r), b)),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.idf(B.nat(), self.mul(k, b), self.mul(b, k)),
                        lambda ih: self.trans(
                            B.nat(),
                            self.add(b, self.mul(k, b)),
                            self.add(b, self.mul(b, k)),
                            self.mul(b, B.succ(k)),
                            self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(b, x)), self.mul(k, b), self.mul(b, k), ih),
                            self.sym(B.nat(), self.mul(b, B.succ(k)), self.add(b, self.mul(b, k)), B.app(B.const(self.nat_mul_succ_r), b, k)),
                        ),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_mul_distrib_r(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat()), ("c", B.nat())], lambda a, b, c: B.idf(B.nat(), self.mul(self.add(a, b), c), self.add(self.mul(a, c), self.mul(b, c))))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat())],
            lambda a, b, c: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.mul(self.add(k, b), c), self.add(self.mul(k, c), self.mul(b, c)))),
                B.refl_f(B.nat(), self.mul(b, c)),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.idf(B.nat(), self.mul(self.add(k, b), c), self.add(self.mul(k, c), self.mul(b, c))),
                        lambda ih: self.trans(
                            B.nat(),
                            self.add(c, self.mul(self.add(k, b), c)),
                            self.add(c, self.add(self.mul(k, c), self.mul(b, c))),
                            self.add(self.add(c, self.mul(k, c)), self.mul(b, c)),
                            self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(c, x)), self.mul(self.add(k, b), c), self.add(self.mul(k, c), self.mul(b, c)), ih),
                            self.sym(B.nat(), self.add(self.add(c, self.mul(k, c)), self.mul(b, c)), self.add(c, self.add(self.mul(k, c), self.mul(b, c))), B.app(B.const(self.nat_add_assoc), c, self.mul(k, c), self.mul(b, c))),
                        ),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_mul_distrib_l(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat()), ("c", B.nat())], lambda a, b, c: B.idf(B.nat(), self.mul(a, self.add(b, c)), self.add(self.mul(a, b), self.mul(a, c))))

        def mk(a: Expr, b: Expr, c: Expr) -> Expr:
            p1 = B.app(B.const(self.nat_mul_comm), a, self.add(b, c))
            p2 = B.app(B.const(self.nat_mul_distrib_r), b, c, a)
            p3 = self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(x, self.mul(c, a))), self.mul(b, a), self.mul(a, b), B.app(B.const(self.nat_mul_comm), b, a))
            p4 = self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(self.mul(a, b), x)), self.mul(c, a), self.mul(a, c), B.app(B.const(self.nat_mul_comm), c, a))
            t12 = self.trans(B.nat(), self.mul(a, self.add(b, c)), self.mul(self.add(b, c), a), self.add(self.mul(b, a), self.mul(c, a)), p1, p2)
            t34 = self.trans(B.nat(), self.add(self.mul(b, a), self.mul(c, a)), self.add(self.mul(a, b), self.mul(c, a)), self.add(self.mul(a, b), self.mul(a, c)), p3, p4)
            return self.trans(B.nat(), self.mul(a, self.add(b, c)), self.add(self.mul(b, a), self.mul(c, a)), self.add(self.mul(a, b), self.mul(a, c)), t12, t34)

        return self.sb.add_import_def(ty, B.lams([("a", B.nat()), ("b", B.nat()), ("c", B.nat())], mk))

    def _def_nat_mul_assoc(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat()), ("c", B.nat())], lambda a, b, c: B.idf(B.nat(), self.mul(self.mul(a, b), c), self.mul(a, self.mul(b, c))))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat())],
            lambda a, b, c: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.mul(self.mul(k, b), c), self.mul(k, self.mul(b, c)))),
                B.refl_f(B.nat(), B.zero()),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.idf(B.nat(), self.mul(self.mul(k, b), c), self.mul(k, self.mul(b, c))),
                        lambda ih: self.trans(
                            B.nat(),
                            self.mul(self.add(b, self.mul(k, b)), c),
                            self.add(self.mul(b, c), self.mul(self.mul(k, b), c)),
                            self.add(self.mul(b, c), self.mul(k, self.mul(b, c))),
                            B.app(B.const(self.nat_mul_distrib_r), b, self.mul(k, b), c),
                            self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(self.mul(b, c), x)), self.mul(self.mul(k, b), c), self.mul(k, self.mul(b, c)), ih),
                        ),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_w64_bit_zero_false(self) -> ImportHandle:
        ty = B.pi("k", B.w64(), lambda k: B.idf(B.bool_t(), B.w64_bit(B.w64_lit(0), k), B.false_v()))

        def mk(k: Expr) -> Expr:
            b0 = B.w64_bit(B.w64_lit(0), k)
            # ax_w64_xor_bit(0, 0, k) : IdF Bool (w64_bit (0 ^ 0) k) (bool_if Bool b0 (bool_not b0) b0)
            hx = B.ax_w64_xor_bit(B.w64_lit(0), B.w64_lit(0), k)
            return self.bool_cases_eq(
                b0,
                B.idf(B.bool_t(), b0, B.false_v()),
                lambda hf: hf,
                lambda ht: exfalso_f(
                    B.idf(B.bool_t(), b0, B.false_v()),
                    self.true_ne_false(
                        self.trans(
                            B.bool_t(),
                            B.true_v(),
                            b0,
                            B.false_v(),
                            self.sym(B.bool_t(), b0, B.true_v(), ht),
                            self.trans(
                                B.bool_t(),
                                b0,
                                bool_if(B.bool_t(), b0, bool_not(b0), b0),
                                B.false_v(),
                                hx,
                                self.cong(
                                    B.bool_t(),
                                    B.bool_t(),
                                    B.lam("u", B.bool_t(), lambda u: bool_if(B.bool_t(), u, bool_not(u), u)),
                                    b0,
                                    B.true_v(),
                                    ht,
                                ),
                            ),
                        )
                    ),
                ),
            )

        return self.sb.add_import_def(ty, B.lam("k", B.w64(), mk))

    def _def_w64_xor_zero_eq(self) -> ImportHandle:
        # Factor `bool_xor_false_eq : Π x y : Bool, IdF Bool (bool_xor x y) false -> IdF Bool x y`
        # using direct `bool_rec` (NO nested bool_cases_eq closures -> < 100 KB arena!).
        b_xor_eq = self.sb.add_import_def(
            B.pis(
                [("x", B.bool_t()), ("y", B.bool_t())],
                lambda x, y: B.arrow(
                    B.idf(B.bool_t(), bool_if(B.bool_t(), y, bool_not(y), x), B.false_v()),
                    B.idf(B.bool_t(), x, y),
                ),
            ),
            B.lams(
                [("x", B.bool_t()), ("y", B.bool_t())],
                lambda x, y: B.bool_rec(
                    B.lam("xv", B.bool_t(), lambda xv: B.arrow(B.idf(B.bool_t(), bool_if(B.bool_t(), y, bool_not(y), xv), B.false_v()), B.idf(B.bool_t(), xv, y))),
                    B.lam("hf", B.idf(B.bool_t(), y, B.false_v()), lambda hf: self.sym(B.bool_t(), y, B.false_v(), hf)),
                    B.bool_rec(
                        B.lam("yv", B.bool_t(), lambda yv: B.arrow(B.idf(B.bool_t(), bool_not(yv), B.false_v()), B.idf(B.bool_t(), B.true_v(), yv))),
                        B.lam("htf", B.idf(B.bool_t(), B.true_v(), B.false_v()), lambda htf: exfalso_f(B.idf(B.bool_t(), B.true_v(), B.false_v()), self.true_ne_false(htf))),
                        B.lam("_hff", B.idf(B.bool_t(), B.false_v(), B.false_v()), lambda _: B.refl_f(B.bool_t(), B.true_v())),
                        y,
                    ),
                    x,
                ),
            ),
        )

        ty = B.pis(
            [("a", B.w64()), ("b", B.w64())],
            lambda a, b: B.arrow(B.idf(B.w64(), B.w64_xor(a, b), B.w64_lit(0)), B.idf(B.w64(), a, b)),
        )

        def mk_bit(a: Expr, b: Expr, hxor: Expr, k: Expr) -> Expr:
            ba, bb = B.w64_bit(a, k), B.w64_bit(b, k)
            h_lhs = self.sym(B.bool_t(), B.w64_bit(B.w64_xor(a, b), k), bool_if(B.bool_t(), bb, bool_not(bb), ba), B.ax_w64_xor_bit(a, b, k))
            h_rhs = self.trans(
                B.bool_t(),
                B.w64_bit(B.w64_xor(a, b), k),
                B.w64_bit(B.w64_lit(0), k),
                B.false_v(),
                self.cong(B.w64(), B.bool_t(), B.lam("x", B.w64(), lambda x: B.w64_bit(x, k)), B.w64_xor(a, b), B.w64_lit(0), hxor),
                B.app(B.const(self.w64_bit_zero_false), k),
            )
            return B.app(B.const(b_xor_eq), ba, bb, self.trans(B.bool_t(), bool_if(B.bool_t(), bb, bool_not(bb), ba), B.w64_bit(B.w64_xor(a, b), k), B.false_v(), h_lhs, h_rhs))

        body = B.lams(
            [("a", B.w64()), ("b", B.w64())],
            lambda a, b: B.lam(
                "hxor",
                B.idf(B.w64(), B.w64_xor(a, b), B.w64_lit(0)),
                lambda hxor: B.ax_w64_ext(
                    a,
                    b,
                    B.lam("k", B.w64(), lambda k: B.lam("_hk", B.idf(B.bool_t(), B.w64_lt(k, B.w64_lit(64)), B.true_v()), lambda _: mk_bit(a, b, hxor, k))),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_w64_or_zero(self) -> ImportHandle:
        b_or_l = self.sb.add_import_def(
            B.pis(
                [("x", B.bool_t()), ("y", B.bool_t())],
                lambda x, y: B.arrow(
                    B.idf(B.bool_t(), bool_if(B.bool_t(), y, B.true_v(), x), B.false_v()),
                    B.idf(B.bool_t(), x, B.false_v()),
                ),
            ),
            B.lams(
                [("x", B.bool_t()), ("y", B.bool_t())],
                lambda x, y: B.bool_rec(
                    B.lam("xv", B.bool_t(), lambda xv: B.arrow(B.idf(B.bool_t(), bool_if(B.bool_t(), y, B.true_v(), xv), B.false_v()), B.idf(B.bool_t(), xv, B.false_v()))),
                    B.lam("_hf", B.idf(B.bool_t(), y, B.false_v()), lambda _: B.refl_f(B.bool_t(), B.false_v())),
                    B.lam("htf", B.idf(B.bool_t(), B.true_v(), B.false_v()), lambda htf: exfalso_f(B.idf(B.bool_t(), B.true_v(), B.false_v()), self.true_ne_false(htf))),
                    x,
                ),
            ),
        )
        b_or_r = self.sb.add_import_def(
            B.pis(
                [("x", B.bool_t()), ("y", B.bool_t())],
                lambda x, y: B.arrow(
                    B.idf(B.bool_t(), bool_if(B.bool_t(), y, B.true_v(), x), B.false_v()),
                    B.idf(B.bool_t(), y, B.false_v()),
                ),
            ),
            B.lams(
                [("x", B.bool_t()), ("y", B.bool_t())],
                lambda x, y: B.bool_rec(
                    B.lam("xv", B.bool_t(), lambda xv: B.arrow(B.idf(B.bool_t(), bool_if(B.bool_t(), y, B.true_v(), xv), B.false_v()), B.idf(B.bool_t(), y, B.false_v()))),
                    B.lam("hf", B.idf(B.bool_t(), y, B.false_v()), lambda hf: hf),
                    B.lam("htf", B.idf(B.bool_t(), B.true_v(), B.false_v()), lambda htf: exfalso_f(B.idf(B.bool_t(), y, B.false_v()), self.true_ne_false(htf))),
                    x,
                ),
            ),
        )
        ty = B.pis(
            [("a", B.w64()), ("b", B.w64())],
            lambda a, b: B.arrow(
                B.idf(B.w64(), B.w64_or(a, b), B.w64_lit(0)),
                and_f(B.idf(B.w64(), a, B.w64_lit(0)), B.idf(B.w64(), b, B.w64_lit(0))),
            ),
        )

        def mk_or_false(a: Expr, b: Expr, hor: Expr, k: Expr) -> Expr:
            ba, bb = B.w64_bit(a, k), B.w64_bit(b, k)
            h_lhs = self.sym(B.bool_t(), B.w64_bit(B.w64_or(a, b), k), bool_if(B.bool_t(), bb, B.true_v(), ba), B.ax_w64_or_bit(a, b, k))
            h_rhs = self.trans(
                B.bool_t(),
                B.w64_bit(B.w64_or(a, b), k),
                B.w64_bit(B.w64_lit(0), k),
                B.false_v(),
                self.cong(B.w64(), B.bool_t(), B.lam("x", B.w64(), lambda x: B.w64_bit(x, k)), B.w64_or(a, b), B.w64_lit(0), hor),
                B.app(B.const(self.w64_bit_zero_false), k),
            )
            return self.trans(B.bool_t(), bool_if(B.bool_t(), bb, B.true_v(), ba), B.w64_bit(B.w64_or(a, b), k), B.false_v(), h_lhs, h_rhs)

        def mk_body(a: Expr, b: Expr, hor: Expr) -> Expr:
            ha0 = B.ax_w64_ext(
                a,
                B.w64_lit(0),
                B.lam(
                    "k",
                    B.w64(),
                    lambda k: B.lam(
                        "_hk",
                        B.idf(B.bool_t(), B.w64_lt(k, B.w64_lit(64)), B.true_v()),
                        lambda _: self.trans(
                            B.bool_t(),
                            B.w64_bit(a, k),
                            B.false_v(),
                            B.w64_bit(B.w64_lit(0), k),
                            B.app(B.const(b_or_l), B.w64_bit(a, k), B.w64_bit(b, k), mk_or_false(a, b, hor, k)),
                            self.sym(B.bool_t(), B.w64_bit(B.w64_lit(0), k), B.false_v(), B.app(B.const(self.w64_bit_zero_false), k)),
                        ),
                    ),
                ),
            )
            hb0 = B.ax_w64_ext(
                b,
                B.w64_lit(0),
                B.lam(
                    "k",
                    B.w64(),
                    lambda k: B.lam(
                        "_hk",
                        B.idf(B.bool_t(), B.w64_lt(k, B.w64_lit(64)), B.true_v()),
                        lambda _: self.trans(
                            B.bool_t(),
                            B.w64_bit(b, k),
                            B.false_v(),
                            B.w64_bit(B.w64_lit(0), k),
                            B.app(B.const(b_or_r), B.w64_bit(a, k), B.w64_bit(b, k), mk_or_false(a, b, hor, k)),
                            self.sym(B.bool_t(), B.w64_bit(B.w64_lit(0), k), B.false_v(), B.app(B.const(self.w64_bit_zero_false), k)),
                        ),
                    ),
                ),
            )
            return pair_f(B.idf(B.w64(), a, B.w64_lit(0)), B.idf(B.w64(), b, B.w64_lit(0)), ha0, hb0)

        body = B.lams(
            [("a", B.w64()), ("b", B.w64())],
            lambda a, b: B.lam("hor", B.idf(B.w64(), B.w64_or(a, b), B.w64_lit(0)), lambda hor: mk_body(a, b, hor)),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_add_4_shuffle(self) -> ImportHandle:
        ty = B.pis(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat()), ("d", B.nat())],
            lambda a, b, c, d: B.idf(B.nat(), self.add(self.add(a, b), self.add(c, d)), self.add(self.add(a, c), self.add(b, d))),
        )

        def mk(a: Expr, b: Expr, c: Expr, d: Expr) -> Expr:
            p1 = B.app(B.const(self.nat_add_assoc), a, b, self.add(c, d))
            q1 = self.sym(B.nat(), self.add(self.add(b, c), d), self.add(b, self.add(c, d)), B.app(B.const(self.nat_add_assoc), b, c, d))
            q2 = self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(x, d)), self.add(b, c), self.add(c, b), B.app(B.const(self.nat_add_comm), b, c))
            q3 = B.app(B.const(self.nat_add_assoc), c, b, d)
            q12 = self.trans(B.nat(), self.add(b, self.add(c, d)), self.add(self.add(b, c), d), self.add(self.add(c, b), d), q1, q2)
            q123 = self.trans(B.nat(), self.add(b, self.add(c, d)), self.add(self.add(c, b), d), self.add(c, self.add(b, d)), q12, q3)
            p2 = self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(a, x)), self.add(b, self.add(c, d)), self.add(c, self.add(b, d)), q123)
            p3 = self.sym(B.nat(), self.add(self.add(a, c), self.add(b, d)), self.add(a, self.add(c, self.add(b, d))), B.app(B.const(self.nat_add_assoc), a, c, self.add(b, d)))
            t12 = self.trans(B.nat(), self.add(self.add(a, b), self.add(c, d)), self.add(a, self.add(b, self.add(c, d))), self.add(a, self.add(c, self.add(b, d))), p1, p2)
            return self.trans(B.nat(), self.add(self.add(a, b), self.add(c, d)), self.add(a, self.add(c, self.add(b, d))), self.add(self.add(a, c), self.add(b, d)), t12, p3)

        return self.sb.add_import_def(ty, B.lams([("a", B.nat()), ("b", B.nat()), ("c", B.nat()), ("d", B.nat())], mk))

    def _nat_add_4_shuffle(self, a: Expr, b: Expr, c: Expr, d: Expr) -> Expr:
        return B.app(B.const(self.nat_add_4_shuffle_def), a, b, c, d)

    def _def_z_nonneg_zero(self) -> ImportHandle:
        ty = self.znonneg(B.const(self.z_zero))
        return self.sb.add_import_def(ty, B.pair(ty, B.zero(), B.refl_f(B.nat(), B.zero())))

    def _def_z_nonneg_add(self) -> ImportHandle:
        iz = self.intz()
        ty = B.pis([("x", iz), ("y", iz)], lambda x, y: B.arrow(self.znonneg(x), B.arrow(self.znonneg(y), self.znonneg(self.zadd(x, y)))))

        def mk(x: Expr, y: Expr, hx: Expr, hy: Expr) -> Expr:
            dx, dy = B.fst(hx), B.fst(hy)
            sx, px, sy, py = self.zn(x), self.zp(x), self.zn(y), self.zp(y)
            shuf = self._nat_add_4_shuffle(sx, sy, dx, dy)
            e1 = self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(u, self.add(sy, dy))), self.add(sx, dx), px, B.snd(hx))
            e2 = self.cong(B.nat(), B.nat(), B.lam("v", B.nat(), lambda v: self.add(px, v)), self.add(sy, dy), py, B.snd(hy))
            e12 = self.trans(B.nat(), self.add(self.add(sx, dx), self.add(sy, dy)), self.add(px, self.add(sy, dy)), self.add(px, py), e1, e2)
            eq_full = self.trans(B.nat(), self.add(self.add(sx, sy), self.add(dx, dy)), self.add(self.add(sx, dx), self.add(sy, dy)), self.add(px, py), shuf, e12)
            return B.pair(self.znonneg(self.zadd(x, y)), self.add(dx, dy), eq_full)

        body = B.lams([("x", iz), ("y", iz)], lambda x, y: B.lam("hx", self.znonneg(x), lambda hx: B.lam("hy", self.znonneg(y), lambda hy: mk(x, y, hx, hy))))
        return self.sb.add_import_def(ty, body)

    def _def_z_nonneg_of_eq(self) -> ImportHandle:
        iz = self.intz()
        ty = B.pis([("x", iz), ("y", iz)], lambda x, y: B.arrow(self.zeq(x, y), B.arrow(self.znonneg(x), self.znonneg(y))))

        def mk(x: Expr, y: Expr, hxy: Expr, hx: Expr) -> Expr:
            d = B.fst(hx)
            px, nx, py, ny = self.zp(x), self.zn(x), self.zp(y), self.zn(y)
            s1 = self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(nx, u)), self.add(ny, d), self.add(d, ny), B.app(B.const(self.nat_add_comm), ny, d))
            s2 = self.sym(B.nat(), self.add(self.add(nx, d), ny), self.add(nx, self.add(d, ny)), B.app(B.const(self.nat_add_assoc), nx, d, ny))
            p1 = self.trans(B.nat(), self.add(nx, self.add(ny, d)), self.add(nx, self.add(d, ny)), self.add(self.add(nx, d), ny), s1, s2)
            p2 = self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(u, ny)), self.add(nx, d), px, B.snd(hx))
            p4 = B.app(B.const(self.nat_add_comm), py, nx)
            t12 = self.trans(B.nat(), self.add(nx, self.add(ny, d)), self.add(self.add(nx, d), ny), self.add(px, ny), p1, p2)
            t34 = self.trans(B.nat(), self.add(px, ny), self.add(py, nx), self.add(nx, py), hxy, p4)
            full = self.trans(B.nat(), self.add(nx, self.add(ny, d)), self.add(px, ny), self.add(nx, py), t12, t34)
            return B.pair(self.znonneg(y), d, B.app(B.const(self.nat_add_cancel_l), nx, self.add(ny, d), py, full))

        body = B.lams([("x", iz), ("y", iz)], lambda x, y: B.lam("hxy", self.zeq(x, y), lambda hxy: B.lam("hx", self.znonneg(x), lambda hx: mk(x, y, hxy, hx))))
        return self.sb.add_import_def(ty, body)

    def _def_z_nonneg_mul_nonneg(self) -> ImportHandle:
        # Factored into 3 tiny helper DEFs to keep arena footprint < 2 MB!
        d_rearr = self.sb.add_import_def(
            B.pis(
                [("a", B.nat()), ("b", B.nat()), ("c", B.nat()), ("d", B.nat())],
                lambda a, b, c, d: B.idf(
                    B.nat(),
                    self.add(self.add(self.add(a, b), self.add(a, c)), d),
                    self.add(self.add(self.add(a, c), self.add(b, d)), a),
                ),
            ),
            B.lams(
                [("a", B.nat()), ("b", B.nat()), ("c", B.nat()), ("d", B.nat())],
                lambda a, b, c, d: (
                    lambda lhs_c, s1, s2, bc_d, s4, s5: (
                        lambda s3, mid1: (
                            lambda mid2: self.trans(B.nat(), lhs_c, self.add(self.add(a, c), self.add(a, self.add(b, d))), self.add(self.add(self.add(a, c), self.add(b, d)), a), self.trans(B.nat(), lhs_c, self.add(self.add(a, a), self.add(self.add(b, c), d)), self.add(self.add(a, c), self.add(a, self.add(b, d))), mid1, mid2), s5)
                        )(self.trans(B.nat(), self.add(self.add(a, a), self.add(self.add(b, c), d)), self.add(self.add(a, a), self.add(c, self.add(b, d))), self.add(self.add(a, c), self.add(a, self.add(b, d))), s3, s4))
                    )(
                        self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(self.add(a, a), u)), self.add(self.add(b, c), d), self.add(c, self.add(b, d)), bc_d),
                        self.trans(B.nat(), lhs_c, self.add(self.add(self.add(a, a), self.add(b, c)), d), self.add(self.add(a, a), self.add(self.add(b, c), d)), s1, s2),
                    )
                )(
                    self.add(self.add(self.add(a, b), self.add(a, c)), d),
                    self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(u, d)), self.add(self.add(a, b), self.add(a, c)), self.add(self.add(a, a), self.add(b, c)), self._nat_add_4_shuffle(a, b, a, c)),
                    B.app(B.const(self.nat_add_assoc), self.add(a, a), self.add(b, c), d),
                    self.trans(
                        B.nat(),
                        self.add(self.add(b, c), d),
                        self.add(self.add(c, b), d),
                        self.add(c, self.add(b, d)),
                        self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(u, d)), self.add(b, c), self.add(c, b), B.app(B.const(self.nat_add_comm), b, c)),
                        B.app(B.const(self.nat_add_assoc), c, b, d),
                    ),
                    self._nat_add_4_shuffle(a, a, c, self.add(b, d)),
                    self.trans(
                        B.nat(),
                        self.add(self.add(a, c), self.add(a, self.add(b, d))),
                        self.add(self.add(a, c), self.add(self.add(b, d), a)),
                        self.add(self.add(self.add(a, c), self.add(b, d)), a),
                        self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(self.add(a, c), u)), self.add(a, self.add(b, d)), self.add(self.add(b, d), a), B.app(B.const(self.nat_add_comm), a, self.add(b, d))),
                        self.sym(B.nat(), self.add(self.add(self.add(a, c), self.add(b, d)), a), self.add(self.add(a, c), self.add(self.add(b, d), a)), B.app(B.const(self.nat_add_assoc), self.add(a, c), self.add(b, d), a)),
                    ),
                ),
            ),
        )

        d_core = self.sb.add_import_def(
            B.pis(
                [("nx", B.nat()), ("dx", B.nat()), ("ny", B.nat()), ("dy", B.nat())],
                lambda nx, dx, ny, dy: B.idf(
                    B.nat(),
                    self.add(self.add(self.mul(self.add(nx, dx), ny), self.mul(nx, self.add(ny, dy))), self.mul(dx, dy)),
                    self.add(self.mul(self.add(nx, dx), self.add(ny, dy)), self.mul(nx, ny)),
                ),
            ),
            B.lams(
                [("nx", B.nat()), ("dx", B.nat()), ("ny", B.nat()), ("dy", B.nat())],
                lambda nx, dx, ny, dy: (
                    lambda a, b, c, d: (
                        lambda lhs_a, lhs_b, lhs_c: (
                            lambda p_lhs, mid_all, r_all: self.trans(
                                B.nat(),
                                lhs_a,
                                self.add(self.add(self.add(a, c), self.add(b, d)), a),
                                self.add(self.mul(self.add(nx, dx), self.add(ny, dy)), a),
                                self.trans(B.nat(), lhs_a, lhs_c, self.add(self.add(self.add(a, c), self.add(b, d)), a), p_lhs, mid_all),
                                self.sym(B.nat(), self.add(self.mul(self.add(nx, dx), self.add(ny, dy)), a), self.add(self.add(self.add(a, c), self.add(b, d)), a), self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(u, a)), self.mul(self.add(nx, dx), self.add(ny, dy)), self.add(self.add(a, c), self.add(b, d)), r_all)),
                            )
                        )(
                            self.trans(
                                B.nat(),
                                lhs_a,
                                lhs_b,
                                lhs_c,
                                self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(self.add(u, self.mul(nx, self.add(ny, dy))), d)), self.mul(self.add(nx, dx), ny), self.add(a, b), B.app(B.const(self.nat_mul_distrib_r), nx, dx, ny)),
                                self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(self.add(self.add(a, b), u), d)), self.mul(nx, self.add(ny, dy)), self.add(a, c), B.app(B.const(self.nat_mul_distrib_l), nx, ny, dy)),
                            ),
                            B.app(B.const(d_rearr), a, b, c, d),
                            self.trans(
                                B.nat(),
                                self.mul(self.add(nx, dx), self.add(ny, dy)),
                                self.add(self.add(a, c), self.mul(dx, self.add(ny, dy))),
                                self.add(self.add(a, c), self.add(b, d)),
                                self.trans(
                                    B.nat(),
                                    self.mul(self.add(nx, dx), self.add(ny, dy)),
                                    self.add(self.mul(nx, self.add(ny, dy)), self.mul(dx, self.add(ny, dy))),
                                    self.add(self.add(a, c), self.mul(dx, self.add(ny, dy))),
                                    B.app(B.const(self.nat_mul_distrib_r), nx, dx, self.add(ny, dy)),
                                    self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(u, self.mul(dx, self.add(ny, dy)))), self.mul(nx, self.add(ny, dy)), self.add(a, c), B.app(B.const(self.nat_mul_distrib_l), nx, ny, dy)),
                                ),
                                self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(self.add(a, c), u)), self.mul(dx, self.add(ny, dy)), self.add(b, d), B.app(B.const(self.nat_mul_distrib_l), dx, ny, dy)),
                            ),
                        )
                    )(
                        self.add(self.add(self.mul(self.add(nx, dx), ny), self.mul(nx, self.add(ny, dy))), d),
                        self.add(self.add(self.add(a, b), self.mul(nx, self.add(ny, dy))), d),
                        self.add(self.add(self.add(a, b), self.add(a, c)), d),
                    )
                )(self.mul(nx, ny), self.mul(dx, ny), self.mul(nx, dy), self.mul(dx, dy)),
            ),
        )

        iz = self.intz()
        ty = B.pis([("x", iz), ("y", iz)], lambda x, y: B.arrow(self.znonneg(x), B.arrow(self.znonneg(y), self.znonneg(self.zmul(x, y)))))

        def mk(x: Expr, y: Expr, hx: Expr, hy: Expr) -> Expr:
            nx, ny, px, py = self.zn(x), self.zn(y), self.zp(x), self.zp(y)
            dx, dy = B.fst(hx), B.fst(hy)
            core_eq = B.app(B.const(d_core), nx, dx, ny, dy)
            step1 = self.transport(B.nat(), B.lam("u", B.nat(), lambda u: B.idf(B.nat(), self.add(self.add(self.mul(u, ny), self.mul(nx, self.add(ny, dy))), self.mul(dx, dy)), self.add(self.mul(u, self.add(ny, dy)), self.mul(nx, ny)))), self.add(nx, dx), px, B.snd(hx), core_eq)
            step2 = self.transport(B.nat(), B.lam("v", B.nat(), lambda v: B.idf(B.nat(), self.add(self.add(self.mul(px, ny), self.mul(nx, v)), self.mul(dx, dy)), self.add(self.mul(px, v), self.mul(nx, ny)))), self.add(ny, dy), py, B.snd(hy), step1)
            return B.pair(self.znonneg(self.zmul(x, y)), self.mul(dx, dy), step2)

        body = B.lams([("x", iz), ("y", iz)], lambda x, y: B.lam("hx", self.znonneg(x), lambda hx: B.lam("hy", self.znonneg(y), lambda hy: mk(x, y, hx, hy))))
        return self.sb.add_import_def(ty, body)

    def _def_z_mul_self_nonneg(self) -> ImportHandle:
        iz = self.intz()
        ty = B.pi("x", iz, lambda x: self.znonneg(self.zmul(x, x)))
        le = lambda a, b: B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), self.add(a, d), b))

        def mk(x: Expr) -> Expr:
            p, n = self.zp(x), self.zn(x)
            neg_x = B.app(B.const(self.z_neg), x)

            def on_p_le_n(hp: Expr) -> Expr:
                hsq = B.app(B.const(self.z_nonneg_mul_nonneg), neg_x, neg_x, hp, hp)
                e_fst = B.app(B.const(self.nat_add_comm), self.mul(n, n), self.mul(p, p))
                e_snd = B.app(B.const(self.nat_add_comm), self.mul(p, n), self.mul(n, p))
                t1 = self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(u, self.add(self.mul(p, n), self.mul(n, p)))), self.add(self.mul(n, n), self.mul(p, p)), self.add(self.mul(p, p), self.mul(n, n)), e_fst)
                t2 = self.cong(B.nat(), B.nat(), B.lam("v", B.nat(), lambda v: self.add(self.add(self.mul(p, p), self.mul(n, n)), v)), self.add(self.mul(p, n), self.mul(n, p)), self.add(self.mul(n, p), self.mul(p, n)), e_snd)
                h_zeq = self.trans(B.nat(), self.add(self.add(self.mul(n, n), self.mul(p, p)), self.add(self.mul(p, n), self.mul(n, p))), self.add(self.add(self.mul(p, p), self.mul(n, n)), self.add(self.mul(p, n), self.mul(n, p))), self.add(self.add(self.mul(p, p), self.mul(n, n)), self.add(self.mul(n, p), self.mul(p, n))), t1, t2)
                return B.app(B.const(self.z_nonneg_of_eq), self.zmul(neg_x, neg_x), self.zmul(x, x), h_zeq, hsq)

            return self.or_elim(
                le(p, n),
                le(n, p),
                self.znonneg(self.zmul(x, x)),
                B.lam("hp", le(p, n), on_p_le_n),
                B.lam("hn", le(n, p), lambda hn: B.app(B.const(self.z_nonneg_mul_nonneg), x, x, hn, hn)),
                B.app(B.const(self.nat_le_total), p, n),
            )

        return self.sb.add_import_def(ty, B.lam("x", iz, mk))

    def _def_le_trans(self) -> ImportHandle:
        le = lambda a, b: B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), self.add(a, d), b))
        ty = B.pis([("a", B.nat()), ("b", B.nat()), ("c", B.nat())], lambda a, b, c: B.arrow(le(a, b), B.arrow(le(b, c), le(a, c))))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat())],
            lambda a, b, c: B.lam(
                "p",
                le(a, b),
                lambda p: B.lam(
                    "q",
                    le(b, c),
                    lambda q: B.pair(
                        le(a, c),
                        self.add(B.fst(p), B.fst(q)),
                        self.trans(
                            B.nat(),
                            self.add(a, self.add(B.fst(p), B.fst(q))),
                            self.add(self.add(a, B.fst(p)), B.fst(q)),
                            c,
                            self.sym(B.nat(), self.add(self.add(a, B.fst(p)), B.fst(q)), self.add(a, self.add(B.fst(p), B.fst(q))), B.app(B.const(self.nat_add_assoc), a, B.fst(p), B.fst(q))),
                            self.trans(
                                B.nat(),
                                self.add(self.add(a, B.fst(p)), B.fst(q)),
                                self.add(b, B.fst(q)),
                                c,
                                self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: self.add(u, B.fst(q))), self.add(a, B.fst(p)), b, B.snd(p)),
                                B.snd(q),
                            ),
                        ),
                    ),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_pi_lt_zero(self) -> ImportHandle:
        le = lambda a, b: B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), self.add(a, d), b))
        ty = B.pi("P", B.arrow(B.nat(), B.sort_f(0)), lambda P: B.pi("j", B.nat(), lambda j: B.arrow(le(B.succ(j), B.zero()), B.app(P, j))))
        body = B.lam(
            "P",
            B.arrow(B.nat(), B.sort_f(0)),
            lambda P: B.lam(
                "j",
                B.nat(),
                lambda j: B.lam(
                    "hlt",
                    le(B.succ(j), B.zero()),
                    lambda hlt: exfalso_f(
                        B.app(P, j),
                        B.app(B.const(self.nat_zero_ne_succ), self.add(j, B.fst(hlt)), self.sym(B.nat(), B.succ(self.add(j, B.fst(hlt))), B.zero(), B.snd(hlt))),
                    ),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_pi_lt_snoc(self) -> ImportHandle:
        le = lambda a, b: B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), self.add(a, d), b))
        all_lt = lambda P, k: B.pi("j", B.nat(), lambda j: B.arrow(le(B.succ(j), k), B.app(P, j)))
        dom = B.sigma(
            "P",
            B.arrow(B.nat(), B.sort_f(0)),
            lambda P: B.sigma(
                "k",
                B.nat(),
                lambda k: and_f(
                    all_lt(P, k),
                    and_f(
                        B.app(P, k),
                        B.sigma("j", B.nat(), lambda j: le(B.succ(j), B.succ(k))),
                    ),
                ),
            ),
        )

        def _core_ret(p: Expr) -> Expr:
            P = B.fst(p)
            j = B.fst(B.snd(B.snd(B.snd(B.snd(p)))))
            return B.app(P, j)

        def _core_body(p: Expr) -> Expr:
            P = B.fst(p)
            r1 = B.snd(p)
            k, r2 = B.fst(r1), B.snd(r1)
            hprev, r3 = B.fst(r2), B.snd(r2)
            hk, j_sig = B.fst(r3), B.snd(r3)
            j, hlt = B.fst(j_sig), B.snd(j_sig)
            d, heq = B.fst(hlt), B.snd(hlt)
            return B.app(
                B.nat_rec(
                    B.lam("dv", B.nat(), lambda dv: B.arrow(B.idf(B.nat(), self.add(B.succ(j), dv), B.succ(k)), B.app(P, j))),
                    B.lam(
                        "h0",
                        B.idf(B.nat(), self.add(B.succ(j), B.zero()), B.succ(k)),
                        lambda h0: self.transport(
                            B.nat(),
                            P,
                            k,
                            j,
                            self.sym(
                                B.nat(),
                                j,
                                k,
                                B.app(
                                    B.const(self.nat_succ_inj),
                                    j,
                                    k,
                                    self.trans(
                                        B.nat(),
                                        B.succ(j),
                                        self.add(B.succ(j), B.zero()),
                                        B.succ(k),
                                        self.sym(B.nat(), self.add(B.succ(j), B.zero()), B.succ(j), B.app(B.const(self.nat_add_zero_r), B.succ(j))),
                                        h0,
                                    ),
                                ),
                            ),
                            hk,
                        ),
                    ),
                    B.lam(
                        "dv",
                        B.nat(),
                        lambda dv: B.lam(
                            "_ih",
                            B.arrow(B.idf(B.nat(), self.add(B.succ(j), dv), B.succ(k)), B.app(P, j)),
                            lambda _: B.lam(
                                "hs",
                                B.idf(B.nat(), self.add(B.succ(j), B.succ(dv)), B.succ(k)),
                                lambda hs: B.app(
                                    hprev,
                                    j,
                                    B.pair(
                                        le(B.succ(j), k),
                                        dv,
                                        B.app(
                                            B.const(self.nat_succ_inj),
                                            self.add(B.succ(j), dv),
                                            k,
                                            self.trans(
                                                B.nat(),
                                                B.succ(self.add(B.succ(j), dv)),
                                                self.add(B.succ(j), B.succ(dv)),
                                                B.succ(k),
                                                self.sym(B.nat(), self.add(B.succ(j), B.succ(dv)), B.succ(self.add(B.succ(j), dv)), B.app(B.const(self.nat_add_succ_r), B.succ(j), dv)),
                                                hs,
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    d,
                ),
                heq,
            )

        core_def = self.sb.add_import_def(B.pi("p", dom, _core_ret), B.lam("p", dom, _core_body))
        ty = B.pi("P", B.arrow(B.nat(), B.sort_f(0)), lambda P: B.pi("k", B.nat(), lambda k: B.arrow(all_lt(P, k), B.arrow(B.app(P, k), all_lt(P, B.succ(k))))))
        body = B.lam(
            "P",
            B.arrow(B.nat(), B.sort_f(0)),
            lambda P: B.lam(
                "k",
                B.nat(),
                lambda k: B.lam(
                    "hprev",
                    all_lt(P, k),
                    lambda hprev: B.lam(
                        "hk",
                        B.app(P, k),
                        lambda hk: B.lam(
                            "j",
                            B.nat(),
                            lambda j: B.lam(
                                "hlt",
                                le(B.succ(j), B.succ(k)),
                                lambda hlt: (
                                    lambda jsig_ty, r1_ty: B.app(
                                        B.const(core_def),
                                        B.pair(
                                            dom,
                                            P,
                                            B.pair(
                                                r1_ty,
                                                k,
                                                pair_f(
                                                    all_lt(P, k),
                                                    and_f(B.app(P, k), jsig_ty),
                                                    hprev,
                                                    pair_f(B.app(P, k), jsig_ty, hk, B.pair(jsig_ty, j, hlt)),
                                                ),
                                            ),
                                        ),
                                    )
                                )(
                                    B.sigma("jv", B.nat(), lambda jv: le(B.succ(jv), B.succ(k))),
                                    B.sigma("kv", B.nat(), lambda kv: and_f(all_lt(P, kv), and_f(B.app(P, kv), B.sigma("jv", B.nat(), lambda jv: le(B.succ(jv), B.succ(kv)))))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_pi_lt_drop(self) -> ImportHandle:
        le = lambda a, b: B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), self.add(a, d), b))
        all_lt = lambda P, k: B.pi("j", B.nat(), lambda j: B.arrow(le(B.succ(j), k), B.app(P, j)))
        ty = B.pi("P", B.arrow(B.nat(), B.sort_f(0)), lambda P: B.pis([("k", B.nat()), ("d", B.nat())], lambda k, d: B.arrow(all_lt(P, self.add(k, d)), all_lt(P, k))))
        body = B.lam(
            "P",
            B.arrow(B.nat(), B.sort_f(0)),
            lambda P: B.lams(
                [("k", B.nat()), ("d", B.nat())],
                lambda k, d: B.lam(
                    "h",
                    all_lt(P, self.add(k, d)),
                    lambda h: B.lam(
                        "j",
                        B.nat(),
                        lambda j: B.lam(
                            "hlt",
                            le(B.succ(j), k),
                            lambda hlt: B.app(h, j, B.app(B.const(self.le_trans), B.succ(j), k, self.add(k, d), hlt, B.pair(le(k, self.add(k, d)), d, B.refl_f(B.nat(), self.add(k, d))))),
                        ),
                    ),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_vm_rewrite_pc_st(self) -> ImportHandle:
        ty = B.pis(
            [("s", B.vm_state()), ("pc", B.w64()), ("st", B.w64())],
            lambda s, pc, st: B.arrow(
                B.idf(B.w64(), B.vm_pc(s), pc),
                B.arrow(
                    B.idf(B.w64(), B.vm_status(s), st),
                    B.idf(B.vm_state(), B.app(B.const(self.vm_with_pc_st), s, pc, st), s),
                ),
            ),
        )

        def mk(s: Expr, pc: Expr, st: Expr, h_pc: Expr, h_st: Expr) -> Expr:
            p1 = self.cong(B.w64(), B.vm_state(), B.lam("x", B.w64(), lambda x: B.app(B.const(self.vm_with_pc_st), s, x, st)), pc, B.vm_pc(s), self.sym(B.w64(), B.vm_pc(s), pc, h_pc))
            p2 = self.cong(B.w64(), B.vm_state(), B.lam("y", B.w64(), lambda y: B.app(B.const(self.vm_with_pc_st), s, B.vm_pc(s), y)), st, B.vm_status(s), self.sym(B.w64(), B.vm_status(s), st, h_st))
            p12 = self.trans(B.vm_state(), B.app(B.const(self.vm_with_pc_st), s, pc, st), B.app(B.const(self.vm_with_pc_st), s, B.vm_pc(s), st), B.app(B.const(self.vm_with_pc_st), s, B.vm_pc(s), B.vm_status(s)), p1, p2)
            return self.trans(B.vm_state(), B.app(B.const(self.vm_with_pc_st), s, pc, st), B.app(B.const(self.vm_with_pc_st), s, B.vm_pc(s), B.vm_status(s)), s, p12, B.ax_vm_state_eta(s))

        body = B.lams(
            [("s", B.vm_state()), ("pc", B.w64()), ("st", B.w64())],
            lambda s, pc, st: B.lam("hpc", B.idf(B.w64(), B.vm_pc(s), pc), lambda hpc: B.lam("hst", B.idf(B.w64(), B.vm_status(s), st), lambda hst: mk(s, pc, st, hpc, hst))),
        )
        return self.sb.add_import_def(ty, body)

    def contradict_z_nonneg(self, pos_int: int, neg_int: int, h_nn: Expr) -> Expr:
        assert pos_int < neg_int
        d = B.fst(h_nn)
        eq_cur = B.snd(h_nn)
        lhs_rem, rhs_rem = neg_int, pos_int
        while rhs_rem > 0:
            lhs_rem -= 1
            rhs_rem -= 1
            eq_cur = B.app(B.const(self.nat_succ_inj), self.add(B.nat_lit(lhs_rem), d), B.nat_lit(rhs_rem), eq_cur)
        eq_sym = self.sym(B.nat(), B.succ(self.add(B.nat_lit(lhs_rem - 1), d)), B.zero(), eq_cur)
        return B.app(B.const(self.nat_zero_ne_succ), self.add(B.nat_lit(lhs_rem - 1), d), eq_sym)

    def build_k_ge_bound_lemma(self, bound: int) -> ImportHandle:
        """Build `k_ge_bound : Π k, IdF Word64 (w64_of_nat k) bound -> Sigma d, bound + d == k`
        using flat per-index `KIND_DEF`s (O(bound) total arena slots, zero nesting blowup!)."""
        assert 1 <= bound <= 128
        ge_ty = lambda k: B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), self.add(B.nat_lit(bound), d), k))

        def wrap_succ(val: Expr, times: int) -> Expr:
            cur = val
            for _ in range(times):
                cur = B.succ(cur)
            return cur

        def step_ty(idx: int) -> Expr:
            return B.pi("r", B.nat(), lambda r: B.arrow(B.idf(B.w64(), self.w64_nat(wrap_succ(r, idx)), B.w64_lit(bound)), ge_ty(wrap_succ(r, idx))))

        # Base DEF at idx == bound:
        cur_def = self.sb.add_import_def(
            step_ty(bound),
            B.lam(
                "r",
                B.nat(),
                lambda r: B.lam(
                    "_h",
                    B.idf(B.w64(), self.w64_nat(wrap_succ(r, bound)), B.w64_lit(bound)),
                    lambda _: B.pair(ge_ty(wrap_succ(r, bound)), r, B.refl_f(B.nat(), wrap_succ(r, bound))),
                ),
            ),
        )
        # Step DEFs idx = bound-1 down to 0 (each has nat_rec depth 1 -> O(1) arena slots!)
        for idx in range(bound - 1, -1, -1):
            nxt_def = cur_def
            cur_def = self.sb.add_import_def(
                step_ty(idx),
                B.lam(
                    "r",
                    B.nat(),
                    lambda r, i=idx, nd=nxt_def: B.nat_rec(
                        B.lam("m", B.nat(), lambda m: B.arrow(B.idf(B.w64(), self.w64_nat(wrap_succ(m, i)), B.w64_lit(bound)), ge_ty(wrap_succ(m, i)))),
                        B.lam("h0", B.idf(B.w64(), self.w64_nat(B.nat_lit(i)), B.w64_lit(bound)), lambda h0: exfalso_f(ge_ty(B.nat_lit(i)), self.w64_lit_ne(i, bound, h0))),
                        B.lam("m", B.nat(), lambda m: B.lam("_ih", B.arrow(B.idf(B.w64(), self.w64_nat(wrap_succ(m, i)), B.w64_lit(bound)), ge_ty(wrap_succ(m, i))), lambda _: B.app(B.const(nd), m))),
                        r,
                    ),
                ),
            )
        return cur_def


# ---------------------------------------------------------------------------
# Generic DEF-Backed `SilVM-0` Hoare Soundness Builder (O(M) Linear!)
# ---------------------------------------------------------------------------

def build_pc_dispatch_type(
    pc_expr: Expr,
    st_expr: Expr,
    pc_invs: Sequence[Callable[[Expr], Expr]],
) -> Expr:
    m = len(pc_invs)

    def _rec(lo: int, hi: int) -> Expr:
        if lo + 1 == hi:
            return bool_if(B.sort_f(0), B.empty(), pc_invs[lo](st_expr), B.w64_eq(pc_expr, B.w64_lit(lo)))
        mid = (lo + hi) // 2
        return bool_if(B.sort_f(0), _rec(mid, hi), _rec(lo, mid), B.w64_lt(pc_expr, B.w64_lit(mid)))

    return _rec(0, m)


def _pack_tys(tys: Sequence[Expr]) -> Expr:
    cur = tys[-1]
    for t in reversed(tys[:-1]):
        cur = and_f(t, cur)
    return cur


def _pack_vals(tys: Sequence[Expr], vals: Sequence[Expr]) -> Expr:
    cur_t, cur_v = tys[-1], vals[-1]
    for t, v in zip(reversed(tys[:-1]), reversed(vals[:-1])):
        cur_v = pair_f(t, cur_t, v, cur_v)
        cur_t = and_f(t, cur_t)
    return cur_v


def _unpack_n(val: Expr, n: int) -> List[Expr]:
    vals: List[Expr] = []
    cur = val
    for _ in range(n - 1):
        vals.append(B.fst(cur))
        cur = B.snd(cur)
    vals.append(cur)
    return vals


class StepCtx:
    """DEF-backed Hoare single-step helpers parameterized by abstract `Inv : VMState -> Sort 0`
    so `inv_def` is NEVER unfolded at an open `pc`/`status` during typechecking!"""

    def __init__(
        self,
        prelude: ModAPrelude,
        inv_fn: Expr,
        prog_e: Expr,
        pc_k: int,
        inp: Expr,
        ex: Sequence[Expr],
        st: Expr,
        bool_inv_elim_def: ImportHandle,
        br_if_generic_def: ImportHandle,
    ) -> None:
        self.pr = prelude
        self.inv_fn = inv_fn
        self.prog_e = prog_e
        self.pc_k = pc_k
        self.inp = inp
        self.ex = ex
        self.st = st
        self.bool_inv_elim_def = bool_inv_elim_def
        self.br_if_generic_def = br_if_generic_def

    def target_inv(self, s: Expr) -> Expr:
        return B.app(self.inv_fn, s)

    def _inv_lam(self) -> Expr:
        return self.inv_fn

    def _load_common(self, rd: int, lt_e: Expr, loaded: Expr, old_rd: Expr, mem: Expr, on_ok: Callable[[Expr], Expr]) -> Expr:
        def _s_of(b: Expr) -> Expr:
            ok_w = bool_to_w64(b)
            regs = [B.w64_cmov(ok_w, loaded, old_rd) if k == rd else B.vm_reg(k, self.st) for k in range(16)]
            return B.mk_vm_state(B.w64_cmov(ok_w, B.w64_lit(self.pc_k + 1), B.w64_lit(self.pc_k)), B.w64_cmov(ok_w, B.w64_lit(0), B.w64_lit(2)), regs, mem)

        def _mk_eq_cmov(ok_lit: int, pc_v: int, st_v: int, rd_v: Expr) -> Expr:
            p_rd = self.pr.sym(B.w64(), B.w64_cmov(B.w64_lit(ok_lit), loaded, old_rd), rd_v, B.ax_w64_cmov_spec(B.w64_lit(ok_lit), loaded, old_rd))
            return self.pr.cong(B.w64(), B.vm_state(), B.lam("rv", B.w64(), lambda rv: B.mk_vm_state(B.w64_lit(pc_v), B.w64_lit(st_v), [rv if k == rd else B.vm_reg(k, self.st) for k in range(16)], mem)), rd_v, B.w64_cmov(B.w64_lit(ok_lit), loaded, old_rd), p_rd)

        s_trap = B.mk_vm_state(B.w64_lit(self.pc_k), B.w64_lit(2), [B.vm_reg(k, self.st) for k in range(16)], mem)
        s_ok = B.mk_vm_state(B.w64_lit(self.pc_k + 1), B.w64_lit(0), [loaded if k == rd else B.vm_reg(k, self.st) for k in range(16)], mem)
        inv_lam = self._inv_lam()
        return B.app(
            B.const(self.bool_inv_elim_def),
            inv_lam,
            B.lam("b", B.bool_t(), _s_of),
            lt_e,
            B.lam("_hf", B.idf(B.bool_t(), lt_e, B.false_v()), lambda _: self.pr.transport(B.vm_state(), inv_lam, s_trap, _s_of(B.false_v()), _mk_eq_cmov(0, self.pc_k, 2, old_rd), B.refl_f(B.w64(), B.w64_lit(2)))),
            B.lam("ht", B.idf(B.bool_t(), lt_e, B.true_v()), lambda ht: self.pr.transport(B.vm_state(), inv_lam, s_ok, _s_of(B.true_v()), _mk_eq_cmov(1, self.pc_k + 1, 0, loaded), on_ok(ht))),
        )

    def load_in(self, rd: int, rs1: int, on_ok: Callable[[Expr], Expr]) -> Expr:
        addr = B.vm_reg(rs1, self.st)
        return self._load_common(rd, B.w64_lt(addr, B.slice_len(self.inp)), B.slice_get(self.inp, addr), B.vm_reg(rd, self.st), B.vm_mem(self.st), on_ok)

    def load_mem(self, rd: int, rs1: int, on_ok: Callable[[Expr], Expr]) -> Expr:
        addr = B.vm_reg(rs1, self.st)
        mem = B.vm_mem(self.st)
        return self._load_common(rd, B.w64_lt(addr, B.slice_len(mem)), B.slice_get(mem, addr), B.vm_reg(rd, self.st), mem, on_ok)

    def store_mem(self, rs1: int, rs2: int, on_ok: Callable[[Expr], Expr]) -> Expr:
        addr = B.vm_reg(rs1, self.st)
        val = B.vm_reg(rs2, self.st)
        mem = B.vm_mem(self.st)
        lt_e = B.w64_lt(addr, B.slice_len(mem))
        new_mem = B.slice_set(mem, addr, val)

        def _s_of(b: Expr) -> Expr:
            ok_w = bool_to_w64(b)
            return B.mk_vm_state(B.w64_cmov(ok_w, B.w64_lit(self.pc_k + 1), B.w64_lit(self.pc_k)), B.w64_cmov(ok_w, B.w64_lit(0), B.w64_lit(2)), [B.vm_reg(k, self.st) for k in range(16)], new_mem)

        return B.app(
            B.const(self.bool_inv_elim_def),
            self._inv_lam(),
            B.lam("b", B.bool_t(), _s_of),
            lt_e,
            B.lam("_hf", B.idf(B.bool_t(), lt_e, B.false_v()), lambda _: B.refl_f(B.w64(), B.w64_lit(2))),
            B.lam("ht", B.idf(B.bool_t(), lt_e, B.true_v()), lambda ht: on_ok(ht)),
        )

    def br_if(
        self,
        rs1: int,
        target_pc: int,
        on_zero: Callable[[Expr], Expr],
        on_nz: Callable[[Expr], Expr],
    ) -> Expr:
        cond = B.vm_reg(rs1, self.st)
        eq0 = B.w64_eq(cond, B.w64_lit(0))
        return B.app(
            B.const(self.br_if_generic_def),
            self._inv_lam(),
            self.st,
            cond,
            B.w64_lit(target_pc),
            B.w64_lit(self.pc_k + 1),
            B.lam("hz", B.idf(B.w64(), cond, B.w64_lit(0)), on_zero),
            B.lam("hnz", B.idf(B.bool_t(), eq0, B.false_v()), on_nz),
        )


def build_hoare_soundness(
    sb: B.SlabBuilder,
    pr: ModAPrelude,
    *,
    prog_words: Sequence[int],
    goal_fn: Callable[..., Expr],
    init_state_fn: Callable[[Expr], Expr],
    pc_invs: Sequence[Callable[..., Expr]],
    pc_step_pfs: Sequence[Callable[..., Expr]],
    init_inv_pf: Callable[..., Expr],
    extra_params: Sequence[Tuple[str, Expr]] = (),
    init_hyp_fn: Optional[Callable[..., Expr]] = None,
    name_prefix: str = "hoare",
) -> Tuple[ImportHandle, ImportHandle]:
    """Emit O(M) linear-budget DEF-backed Module-A reflective soundness theorem for `prog_words`."""
    m = len(prog_words)
    assert len(pc_invs) == m and len(pc_step_pfs) == m
    prog_def = sb.add_import_def(B.word_slice(), B.word_slice_lit(prog_words))
    prog_e = B.const(prog_def)

    def _call_goal(inp: Expr, ex: Sequence[Expr]) -> Expr:
        return goal_fn(inp, *ex) if ex else goal_fn(inp)

    def _call_pc_inv(k: int, inp: Expr, st: Expr, ex: Sequence[Expr]) -> Expr:
        return pc_invs[k](inp, st, *ex) if ex else pc_invs[k](inp, st)

    def _call_init_pf(inp: Expr, ex: Sequence[Expr], hyp: Optional[Expr] = None) -> Expr:
        if hyp is not None:
            return init_inv_pf(inp, *ex, hyp) if ex else init_inv_pf(inp, hyp)
        return init_inv_pf(inp, *ex) if ex else init_inv_pf(inp)

    def _call_init_hyp(inp: Expr, ex: Sequence[Expr]) -> Expr:
        assert init_hyp_fn is not None
        return init_hyp_fn(inp, *ex) if ex else init_hyp_fn(inp)

    # 0. Reusable polymorphic combinators: curried at call sites (zero `OP_PAIR` overhead across
    #    300+ call sites!) with 1-lam Sigma `B.const(dom_def)` cores for deep proofs!
    inv_ty = B.arrow(B.vm_state(), B.sort_f(0))
    thunk_ty = B.arrow(B.unit(), B.sort_f(0))
    f_bvm_ty = B.arrow(B.bool_t(), B.vm_state())

    bool_inv_elim_def = sb.add_import_def(
        B.pis(
            [("Inv", inv_ty), ("f", f_bvm_ty), ("b", B.bool_t())],
            lambda inv, f, b: B.arrow(
                B.arrow(B.idf(B.bool_t(), b, B.false_v()), B.app(inv, B.app(f, B.false_v()))),
                B.arrow(B.arrow(B.idf(B.bool_t(), b, B.true_v()), B.app(inv, B.app(f, B.true_v()))), B.app(inv, B.app(f, b))),
            ),
        ),
        B.lams(
            [("Inv", inv_ty), ("f", f_bvm_ty), ("b", B.bool_t())],
            lambda inv, f, b: B.lam(
                "ff",
                B.arrow(B.idf(B.bool_t(), b, B.false_v()), B.app(inv, B.app(f, B.false_v()))),
                lambda ff: B.lam(
                    "ft",
                    B.arrow(B.idf(B.bool_t(), b, B.true_v()), B.app(inv, B.app(f, B.true_v()))),
                    lambda ft: pr.bool_cases_eq(
                        b,
                        B.app(inv, B.app(f, b)),
                        lambda hf: pr.transport(B.bool_t(), B.lam("x", B.bool_t(), lambda x: B.app(inv, B.app(f, x))), B.false_v(), b, pr.sym(B.bool_t(), b, B.false_v(), hf), B.app(ff, hf)),
                        lambda ht: pr.transport(B.bool_t(), B.lam("x", B.bool_t(), lambda x: B.app(inv, B.app(f, x))), B.true_v(), b, pr.sym(B.bool_t(), b, B.true_v(), ht), B.app(ft, ht)),
                    ),
                ),
            ),
        ),
    )

    br_cx_ty = _pack_tys([inv_ty, B.vm_state(), B.w64(), B.w64(), B.w64()])
    br_if_dom_def = sb.add_import_def(
        B.sort_f(1),
        B.sigma(
            "cx",
            br_cx_ty,
            lambda cx: (
                lambda inv, st, cond, pct, pcf: and_f(
                    B.arrow(B.idf(B.w64(), cond, B.w64_lit(0)), B.app(inv, B.app(B.const(pr.vm_with_pc_st), st, pcf, B.w64_lit(0)))),
                    B.arrow(B.idf(B.bool_t(), B.w64_eq(cond, B.w64_lit(0)), B.false_v()), B.app(inv, B.app(B.const(pr.vm_with_pc_st), st, pct, B.w64_lit(0)))),
                )
            )(*_unpack_n(cx, 5)),
        ),
    )
    br_if_dom_e = B.const(br_if_dom_def)
    br_if_core_def = sb.add_import_def(
        B.pi("p", br_if_dom_e, lambda p: (lambda inv, st, cond, pct, pcf: B.app(inv, B.app(B.const(pr.vm_with_pc_st), st, B.w64_cmov(cond, pct, pcf), B.w64_lit(0))))(*_unpack_n(B.fst(p), 5))),
        B.lam(
            "p",
            br_if_dom_e,
            lambda p: (
                lambda inv, st, cond, pct, pcf: (
                    lambda fz, fnz, eq0, pc_sym, p_cmov, mk_s: pr.bool_cases_eq(
                        eq0,
                        B.app(inv, mk_s(pc_sym)),
                        lambda hf: pr.transport(
                            B.vm_state(),
                            inv,
                            mk_s(pct),
                            mk_s(pc_sym),
                            pr.cong(B.w64(), B.vm_state(), B.lam("q", B.w64(), mk_s), pct, pc_sym, pr.sym(B.w64(), pc_sym, pct, pr.trans(B.w64(), pc_sym, bool_if(B.w64(), pct, pcf, eq0), pct, p_cmov, pr.cong(B.bool_t(), B.w64(), B.lam("b", B.bool_t(), lambda b: bool_if(B.w64(), pct, pcf, b)), eq0, B.false_v(), hf)))),
                            B.app(fnz, hf),
                        ),
                        lambda ht: pr.transport(
                            B.vm_state(),
                            inv,
                            mk_s(pcf),
                            mk_s(pc_sym),
                            pr.cong(B.w64(), B.vm_state(), B.lam("q", B.w64(), mk_s), pcf, pc_sym, pr.sym(B.w64(), pc_sym, pcf, pr.trans(B.w64(), pc_sym, bool_if(B.w64(), pct, pcf, eq0), pcf, p_cmov, pr.cong(B.bool_t(), B.w64(), B.lam("b", B.bool_t(), lambda b: bool_if(B.w64(), pct, pcf, b)), eq0, B.true_v(), ht)))),
                            B.app(fz, B.ax_w64_eq_sound(cond, B.w64_lit(0), ht)),
                        ),
                    )
                )(B.fst(B.snd(p)), B.snd(B.snd(p)), B.w64_eq(cond, B.w64_lit(0)), B.w64_cmov(cond, pct, pcf), B.ax_w64_cmov_spec(cond, pct, pcf), lambda q: B.app(B.const(pr.vm_with_pc_st), st, q, B.w64_lit(0)))
            )(*_unpack_n(B.fst(p), 5)),
        ),
    )
    br_if_generic_def = sb.add_import_def(
        B.pis(
            [("Inv", inv_ty), ("st", B.vm_state()), ("cond", B.w64()), ("pct", B.w64()), ("pcf", B.w64())],
            lambda inv, st, cond, pct, pcf: B.arrow(
                B.arrow(B.idf(B.w64(), cond, B.w64_lit(0)), B.app(inv, B.app(B.const(pr.vm_with_pc_st), st, pcf, B.w64_lit(0)))),
                B.arrow(
                    B.arrow(B.idf(B.bool_t(), B.w64_eq(cond, B.w64_lit(0)), B.false_v()), B.app(inv, B.app(B.const(pr.vm_with_pc_st), st, pct, B.w64_lit(0)))),
                    B.app(inv, B.app(B.const(pr.vm_with_pc_st), st, B.w64_cmov(cond, pct, pcf), B.w64_lit(0))),
                ),
            ),
        ),
        B.lams(
            [("Inv", inv_ty), ("st", B.vm_state()), ("cond", B.w64()), ("pct", B.w64()), ("pcf", B.w64())],
            lambda inv, st, cond, pct, pcf: (
                lambda fz_ty, fnz_ty: B.lam(
                    "fz",
                    fz_ty,
                    lambda fz: B.lam(
                        "fnz",
                        fnz_ty,
                        lambda fnz: B.app(
                            B.const(br_if_core_def),
                            B.pair(br_if_dom_e, _pack_vals([inv_ty, B.vm_state(), B.w64(), B.w64(), B.w64()], [inv, st, cond, pct, pcf]), pair_f(fz_ty, fnz_ty, fz, fnz)),
                        ),
                    ),
                )
            )(
                B.arrow(B.idf(B.w64(), cond, B.w64_lit(0)), B.app(inv, B.app(B.const(pr.vm_with_pc_st), st, pcf, B.w64_lit(0)))),
                B.arrow(B.idf(B.bool_t(), B.w64_eq(cond, B.w64_lit(0)), B.false_v()), B.app(inv, B.app(B.const(pr.vm_with_pc_st), st, pct, B.w64_lit(0)))),
            ),
        ),
    )

    lw_cx_ty = _pack_tys([inv_ty, inv_ty, B.vm_state(), B.w64()])
    leaf_wrap_dom_def = sb.add_import_def(
        B.sort_f(1),
        B.sigma(
            "cx",
            lw_cx_ty,
            lambda cx: (
                lambda qf, pk, st, k: (
                    lambda st_k: _pack_tys([
                        B.arrow(B.arrow(B.unit(), B.app(pk, st_k)), B.app(qf, st_k)),
                        B.idf(B.w64(), B.vm_status(st), B.w64_lit(0)),
                        lazy_if_ty(B.empty(), B.app(pk, st), B.w64_eq(B.vm_pc(st), k)),
                    ])
                )(B.app(B.const(pr.vm_with_pc_st), st, k, B.w64_lit(0)))
            )(*_unpack_n(cx, 4)),
        ),
    )
    leaf_wrap_dom_e = B.const(leaf_wrap_dom_def)
    leaf_wrap_core_def = sb.add_import_def(
        B.pi("p", leaf_wrap_dom_e, lambda p: (lambda qf, pk, st, k: B.app(qf, st))(*_unpack_n(B.fst(p), 4))),
        B.lam(
            "p",
            leaf_wrap_dom_e,
            lambda p: (
                lambda qf, pk, st, k: (
                    lambda core, hst0, hlf: (
                        lambda st_k, eq_pc, target, pred_b: pr.bool_cases_eq(
                            eq_pc,
                            target,
                            lambda hf: exfalso_f(target, pr.transport(B.bool_t(), pred_b, eq_pc, B.false_v(), hf, hlf)),
                            lambda ht: (
                                lambda p_eq, hpk: pr.transport(
                                    B.vm_state(),
                                    qf,
                                    st_k,
                                    st,
                                    p_eq,
                                    B.app(core, lam_const(B.unit(), pr.transport(B.vm_state(), pk, st, st_k, pr.sym(B.vm_state(), st_k, st, p_eq), hpk))),
                                )
                            )(
                                B.app(B.const(pr.vm_rewrite_pc_st), st, k, B.w64_lit(0), B.ax_w64_eq_sound(B.vm_pc(st), k, ht), hst0),
                                pr.transport(B.bool_t(), pred_b, eq_pc, B.true_v(), ht, hlf),
                            ),
                        )
                    )(
                        B.app(B.const(pr.vm_with_pc_st), st, k, B.w64_lit(0)),
                        B.w64_eq(B.vm_pc(st), k),
                        B.app(qf, st),
                        B.lam("b", B.bool_t(), lambda b: lazy_if_ty(B.empty(), B.app(pk, st), b)),
                    )
                )(*_unpack_n(B.snd(p), 3))
            )(*_unpack_n(B.fst(p), 4)),
        ),
    )
    leaf_wrap_generic_def = sb.add_import_def(
        B.pis(
            [("Q", inv_ty), ("Pk", inv_ty), ("st", B.vm_state()), ("k", B.w64())],
            lambda qf, pk, st, k: (
                lambda st_k: B.arrow(
                    B.arrow(B.arrow(B.unit(), B.app(pk, st_k)), B.app(qf, st_k)),
                    B.arrow(
                        B.idf(B.w64(), B.vm_status(st), B.w64_lit(0)),
                        B.arrow(lazy_if_ty(B.empty(), B.app(pk, st), B.w64_eq(B.vm_pc(st), k)), B.app(qf, st)),
                    ),
                )
            )(B.app(B.const(pr.vm_with_pc_st), st, k, B.w64_lit(0))),
        ),
        B.lams(
            [("Q", inv_ty), ("Pk", inv_ty), ("st", B.vm_state()), ("k", B.w64())],
            lambda qf, pk, st, k: (
                lambda st_k: (
                    lambda core_ty, st0_ty, hlf_ty: B.lam(
                        "core",
                        core_ty,
                        lambda core: B.lam(
                            "hst0",
                            st0_ty,
                            lambda hst0: B.lam(
                                "hlf",
                                hlf_ty,
                                lambda hlf: B.app(
                                    B.const(leaf_wrap_core_def),
                                    B.pair(
                                        leaf_wrap_dom_e,
                                        _pack_vals([inv_ty, inv_ty, B.vm_state(), B.w64()], [qf, pk, st, k]),
                                        _pack_vals([core_ty, st0_ty, hlf_ty], [core, hst0, hlf]),
                                    ),
                                ),
                            ),
                        ),
                    )
                )(
                    B.arrow(B.arrow(B.unit(), B.app(pk, st_k)), B.app(qf, st_k)),
                    B.idf(B.w64(), B.vm_status(st), B.w64_lit(0)),
                    lazy_if_ty(B.empty(), B.app(pk, st), B.w64_eq(B.vm_pc(st), k)),
                )
            )(B.app(B.const(pr.vm_with_pc_st), st, k, B.w64_lit(0))),
        ),
    )

    hi_cx_ty = _pack_tys([inv_ty, B.word_slice(), B.word_slice(), B.vm_state(), B.w64()])
    hoare_idle_dom_def = sb.add_import_def(
        B.sort_f(1),
        B.sigma(
            "cx",
            hi_cx_ty,
            lambda cx: (
                lambda inv, prog, inp, st, sv: (
                    lambda st_i: _pack_tys([
                        B.idf(B.w64(), B.vm_status(st), sv),
                        B.idf(B.vm_state(), B.silvm_step(prog, inp, st_i), st_i),
                        B.app(inv, st),
                    ])
                )(B.app(B.const(pr.vm_with_pc_st), st, B.vm_pc(st), sv))
            )(*_unpack_n(cx, 5)),
        ),
    )
    hoare_idle_dom_e = B.const(hoare_idle_dom_def)
    hoare_idle_generic_def = sb.add_import_def(
        B.pi("p", hoare_idle_dom_e, lambda p: (lambda inv, prog, inp, st, sv: B.app(inv, B.silvm_step(prog, inp, st)))(*_unpack_n(B.fst(p), 5))),
        B.lam(
            "p",
            hoare_idle_dom_e,
            lambda p: (
                lambda inv, prog, inp, st, sv: (
                    lambda hsv, hidle, hinv: (
                        lambda st_i: (
                            lambda p_eq: pr.transport(
                                B.vm_state(),
                                inv,
                                st_i,
                                B.silvm_step(prog, inp, st),
                                pr.trans(B.vm_state(), st_i, B.silvm_step(prog, inp, st_i), B.silvm_step(prog, inp, st), pr.sym(B.vm_state(), B.silvm_step(prog, inp, st_i), st_i, hidle), pr.cong(B.vm_state(), B.vm_state(), B.lam("x", B.vm_state(), lambda x: B.silvm_step(prog, inp, x)), st_i, st, p_eq)),
                                pr.transport(B.vm_state(), inv, st, st_i, pr.sym(B.vm_state(), st_i, st, p_eq), hinv),
                            )
                        )(B.app(B.const(pr.vm_rewrite_pc_st), st, B.vm_pc(st), sv, B.refl_f(B.w64(), B.vm_pc(st)), hsv))
                    )(B.app(B.const(pr.vm_with_pc_st), st, B.vm_pc(st), sv))
                )(*_unpack_n(B.snd(p), 3))
            )(*_unpack_n(B.fst(p), 5)),
        ),
    )

    he_cx_ty = _pack_tys([B.word_slice(), B.word_slice(), inv_ty])
    sh_ty_of = lambda inv: B.sigma("st", B.vm_state(), lambda st: B.app(inv, st))
    hoare_exec_dom_def = sb.add_import_def(
        B.sort_f(1),
        B.sigma(
            "cx",
            he_cx_ty,
            lambda cx: (
                lambda prog, inp, inv: and_f(
                    B.pi("st", B.vm_state(), lambda st: B.arrow(B.app(inv, st), B.app(inv, B.silvm_step(prog, inp, st)))),
                    B.w64(),
                )
            )(*_unpack_n(cx, 3)),
        ),
    )
    hoare_exec_dom_e = B.const(hoare_exec_dom_def)
    hoare_exec_generic_def = sb.add_import_def(
        B.pi(
            "p",
            hoare_exec_dom_e,
            lambda p: (
                lambda prog, inp, inv: B.pi("sh", sh_ty_of(inv), lambda sh: B.app(inv, B.silvm_exec(prog, inp, B.fst(sh), B.snd(B.snd(p)))))
            )(*_unpack_n(B.fst(p), 3)),
        ),
        B.lam(
            "p",
            hoare_exec_dom_e,
            lambda p: (
                lambda prog, inp, inv: (
                    lambda hstep, g, sh_ty: B.w64_bin_rec(
                        B.lam("x", B.w64(), lambda x: B.pi("sh", sh_ty, lambda sh: B.app(inv, B.silvm_exec(prog, inp, B.fst(sh), x)))),
                        B.lam("sh", sh_ty, lambda sh: B.snd(sh)),
                        B.lam(
                            "x",
                            B.w64(),
                            lambda x: B.lam(
                                "nz",
                                B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v()),
                                lambda nz: B.lam(
                                    "ih",
                                    B.pi("sh", sh_ty, lambda sh: B.app(inv, B.silvm_exec(prog, inp, B.fst(sh), B.w64_shr(x, B.w64_lit(1))))),
                                    lambda ih: B.lam(
                                        "sh",
                                        sh_ty,
                                        lambda sh: (
                                            lambda st, half: (
                                                lambda s1, h1: (
                                                    lambda s2, h2: pr.transport(
                                                        B.vm_state(),
                                                        inv,
                                                        bool_if(B.vm_state(), s2, B.silvm_step(prog, inp, s2), B.w64_bit(x, B.w64_lit(0))),
                                                        B.silvm_exec(prog, inp, st, x),
                                                        pr.sym(B.vm_state(), B.silvm_exec(prog, inp, st, x), bool_if(B.vm_state(), s2, B.silvm_step(prog, inp, s2), B.w64_bit(x, B.w64_lit(0))), B.ax_silvm_exec_step(prog, inp, st, x, nz)),
                                                        B.bool_rec(
                                                            B.lam("bit0", B.bool_t(), lambda bit0: B.app(inv, bool_if(B.vm_state(), s2, B.silvm_step(prog, inp, s2), bit0))),
                                                            h2,
                                                            B.app(hstep, s2, h2),
                                                            B.w64_bit(x, B.w64_lit(0)),
                                                        ),
                                                    )
                                                )(B.silvm_exec(prog, inp, s1, half), B.app(ih, B.pair(sh_ty, s1, h1)))
                                            )(B.silvm_exec(prog, inp, st, half), B.app(ih, sh))
                                        )(B.fst(sh), B.w64_shr(x, B.w64_lit(1))),
                                    ),
                                ),
                            ),
                        ),
                        g,
                    )
                )(B.fst(B.snd(p)), B.snd(B.snd(p)), sh_ty_of(inv))
            )(*_unpack_n(B.fst(p), 3)),
        ),
    )

    d2_cx_ty = _pack_tys([B.bool_t(), thunk_ty, thunk_ty, B.sort_f(0)])
    dispatch2_dom_def = sb.add_import_def(
        B.sort_f(1),
        B.sigma(
            "cx",
            d2_cx_ty,
            lambda cx: (
                lambda c, F, T, R: _pack_tys([
                    B.arrow(B.idf(B.bool_t(), c, B.false_v()), B.arrow(B.app(F, B.tt()), R)),
                    B.arrow(B.idf(B.bool_t(), c, B.true_v()), B.arrow(B.app(T, B.tt()), R)),
                    B.app(bool_if(thunk_ty, F, T, c), B.tt()),
                ])
            )(*_unpack_n(cx, 4)),
        ),
    )
    dispatch2_dom_e = B.const(dispatch2_dom_def)
    dispatch2_def = sb.add_import_def(
        B.pi("p", dispatch2_dom_e, lambda p: _unpack_n(B.fst(p), 4)[3]),
        B.lam(
            "p",
            dispatch2_dom_e,
            lambda p: (
                lambda c, F, T, R: (
                    lambda ff, ft, h: pr.bool_cases_eq(
                        c,
                        R,
                        lambda hf: B.app(ff, hf, pr.transport(B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(bool_if(thunk_ty, F, T, b), B.tt())), c, B.false_v(), hf, h)),
                        lambda ht: B.app(ft, ht, pr.transport(B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(bool_if(thunk_ty, F, T, b), B.tt())), c, B.true_v(), ht, h)),
                    )
                )(*_unpack_n(B.snd(p), 3))
            )(*_unpack_n(B.fst(p), 4)),
        ),
    )

    d2s_dom_def = sb.add_import_def(
        B.sort_f(1),
        B.sigma(
            "cx",
            d2_cx_ty,
            lambda cx: (
                lambda c, F, T, R: _pack_tys([
                    B.arrow(B.app(F, B.tt()), R),
                    B.arrow(B.app(T, B.tt()), R),
                    B.app(bool_if(thunk_ty, F, T, c), B.tt()),
                ])
            )(*_unpack_n(cx, 4)),
        ),
    )
    d2s_dom_e = B.const(d2s_dom_def)
    dispatch2_simple_core_def = sb.add_import_def(
        B.pi("p", d2s_dom_e, lambda p: _unpack_n(B.fst(p), 4)[3]),
        B.lam(
            "p",
            d2s_dom_e,
            lambda p: (
                lambda c, F, T, R: (
                    lambda ff, ft, h: pr.bool_cases_eq(
                        c,
                        R,
                        lambda hf: B.app(ff, pr.transport(B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(bool_if(thunk_ty, F, T, b), B.tt())), c, B.false_v(), hf, h)),
                        lambda ht: B.app(ft, pr.transport(B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.app(bool_if(thunk_ty, F, T, b), B.tt())), c, B.true_v(), ht, h)),
                    )
                )(*_unpack_n(B.snd(p), 3))
            )(*_unpack_n(B.fst(p), 4)),
        ),
    )

    dispatch2_simple_def = sb.add_import_def(
        B.pis(
            [("c", B.bool_t()), ("F", thunk_ty), ("T", thunk_ty), ("R", B.sort_f(0))],
            lambda c, F, T, R: B.arrow(
                B.arrow(B.app(F, B.tt()), R),
                B.arrow(B.arrow(B.app(T, B.tt()), R), B.arrow(B.app(bool_if(thunk_ty, F, T, c), B.tt()), R)),
            ),
        ),
        B.lams(
            [("c", B.bool_t()), ("F", thunk_ty), ("T", thunk_ty), ("R", B.sort_f(0))],
            lambda c, F, T, R: B.lam(
                "ff",
                B.arrow(B.app(F, B.tt()), R),
                lambda ff: B.lam(
                    "ft",
                    B.arrow(B.app(T, B.tt()), R),
                    lambda ft: B.lam(
                        "h",
                        B.app(bool_if(thunk_ty, F, T, c), B.tt()),
                        lambda h: B.app(
                            B.const(dispatch2_simple_core_def),
                            B.pair(
                                d2s_dom_e,
                                _pack_vals([B.bool_t(), thunk_ty, thunk_ty, B.sort_f(0)], [c, F, T, R]),
                                _pack_vals(
                                    [
                                        B.arrow(B.app(F, B.tt()), R),
                                        B.arrow(B.app(T, B.tt()), R),
                                        B.app(bool_if(thunk_ty, F, T, c), B.tt()),
                                    ],
                                    [ff, ft, h],
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # 1. Emit per-PC `pc_inv_defs[k]` + pure 2-way binary tree `inv_layers` (ZERO nested dispatch lambdas!)
    inv_binders: List[Tuple[str, Expr]] = [("inp", B.word_slice())] + list(extra_params) + [("st", B.vm_state())]

    def _pi_ex(fn: Callable[[Tuple[Expr, ...]], Expr]) -> Expr:
        return B.pis(list(extra_params), lambda *ex: fn(ex)) if extra_params else fn(())

    def _lam_ex(fn: Callable[[Tuple[Expr, ...]], Expr]) -> Expr:
        return B.lams(list(extra_params), lambda *ex: fn(ex)) if extra_params else fn(())

    def _pi_inv(fn: Callable[[Expr, Tuple[Expr, ...], Expr], Expr]) -> Expr:
        return B.pis(inv_binders, lambda *args: fn(args[0], args[1:-1], args[-1]))

    def _lam_inv(fn: Callable[[Expr, Tuple[Expr, ...], Expr], Expr]) -> Expr:
        return B.lams(inv_binders, lambda *args: fn(args[0], args[1:-1], args[-1]))

    pc_inv_defs: List[ImportHandle] = []
    leaf_inv_defs: List[ImportHandle] = []
    for k in range(m):
        pdef = sb.add_import_def(
            _pi_inv(lambda _i, _ex, _st: B.sort_f(0)),
            _lam_inv(lambda inp, ex, st, kk=k: _call_pc_inv(kk, inp, st, ex)),
        )
        pc_inv_defs.append(pdef)
        ldef = sb.add_import_def(
            _pi_inv(lambda _i, _ex, _st: B.sort_f(0)),
            _lam_inv(
                lambda inp, ex, st, kk=k, pd=pdef: lazy_if_ty(
                    B.empty(),
                    B.app(B.const(pd), inp, *ex, st),
                    B.w64_eq(B.vm_pc(st), B.w64_lit(kk)),
                ),
            ),
        )
        leaf_inv_defs.append(ldef)

    # Pure 2-way hierarchical `inv` DEF layers (depth log2(M), 1 lazy_if_ty per internal DEF!)
    inv_layers: List[Tuple[List[ImportHandle], List[int], List[Tuple[List[ImportHandle], List[int]]]]] = []
    cur_invs: List[ImportHandle] = list(leaf_inv_defs)
    cur_starts: List[int] = list(range(m))
    while len(cur_invs) > 1:
        nxt_invs: List[ImportHandle] = []
        nxt_starts: List[int] = []
        groups_meta: List[Tuple[List[ImportHandle], List[int]]] = []
        for gi in range(0, len(cur_invs), 2):
            g_invs = cur_invs[gi : gi + 2]
            g_starts = cur_starts[gi : gi + 2]
            if len(g_invs) == 1:
                g_def = g_invs[0]
            else:
                g_def = sb.add_import_def(
                    _pi_inv(lambda _i, _ex, _st: B.sort_f(0)),
                    _lam_inv(
                        lambda inp, ex, st, d0=g_invs[0], d1=g_invs[1], s1=g_starts[1]: lazy_if_ty(
                            B.app(B.const(d1), inp, *ex, st),
                            B.app(B.const(d0), inp, *ex, st),
                            B.w64_lt(B.vm_pc(st), B.w64_lit(s1)),
                        ),
                    ),
                )
            nxt_invs.append(g_def)
            nxt_starts.append(g_starts[0])
            groups_meta.append((g_invs, g_starts))
        inv_layers.append((nxt_invs, nxt_starts, groups_meta))
        cur_invs, cur_starts = nxt_invs, nxt_starts
    top_inv_def = cur_invs[0]

    def _inv_body(inp: Expr, ex: Tuple[Expr, ...], st: Expr) -> Expr:
        running_inv = B.app(B.const(top_inv_def), inp, *ex, st)
        halt_inv = B.arrow(B.idf(B.w64(), B.vm_reg(0, st), B.w64_lit(1)), _call_goal(inp, ex))
        trap_inv = B.idf(B.w64(), B.vm_status(st), B.w64_lit(2))
        non_run = lazy_if_ty(trap_inv, halt_inv, B.w64_eq(B.vm_status(st), B.w64_lit(1)))
        return lazy_if_ty(non_run, running_inv, B.w64_eq(B.vm_status(st), B.w64_lit(0)))

    inv_def = sb.add_import_def(_pi_inv(lambda _i, _ex, _st: B.sort_f(0)), _lam_inv(_inv_body))
    step_inv_def = sb.add_import_def(
        _pi_inv(lambda _i, _ex, _st: B.sort_f(0)),
        _lam_inv(lambda inp, ex, st: B.app(B.const(inv_def), inp, *ex, B.silvm_step(prog_e, inp, st))),
    )

    def inv_fn_of(inp: Expr, ex: Sequence[Expr]) -> Expr:
        return B.app(B.const(inv_def), inp, *ex)

    def inv_app(inp: Expr, ex: Sequence[Expr], st: Expr) -> Expr:
        return B.app(B.const(inv_def), inp, *ex, st)

    def step_inv_fn_of(inp: Expr, ex: Sequence[Expr]) -> Expr:
        return B.app(B.const(step_inv_def), inp, *ex)

    def step_inv_app(inp: Expr, ex: Sequence[Expr], st: Expr) -> Expr:
        return B.app(B.const(step_inv_def), inp, *ex, st)

    # 2. Emit per-PC 1-lam Sigma-packed `core_pc_defs[k]` + `leaf_step_defs[k]`
    #    using lazy `step_inv_def` so `leaf_step_defs` & `step_layers` avoid unfolding `silvm_step`/`inv_def`!
    ctx_tys: List[Expr] = [ty for _, ty in inv_binders]
    n_ctx = len(ctx_tys)
    ctx_ty = _pack_tys(ctx_tys)

    def _unpack_cx(cx: Expr) -> Tuple[Expr, List[Expr], Expr]:
        vals = _unpack_n(cx, n_ctx)
        return (vals[0], vals[1:-1], vals[-1])

    def _pack_cx(inp: Expr, ex: Sequence[Expr], st: Expr) -> Expr:
        return _pack_vals(ctx_tys, [inp, *ex, st])

    def _step_dom(inv_h: ImportHandle) -> Expr:
        return B.sigma(
            "cx",
            ctx_ty,
            lambda cx: (
                lambda inp, ex, st: and_f(
                    B.idf(B.w64(), B.vm_status(st), B.w64_lit(0)),
                    B.app(B.const(inv_h), inp, *ex, st),
                )
            )(*_unpack_cx(cx)),
        )

    core_pc_defs: List[ImportHandle] = []
    leaf_step_defs: List[ImportHandle] = []
    for k in range(m):
        pdef = pc_inv_defs[k]
        ldef = leaf_inv_defs[k]

        cdom = B.sigma(
            "cx",
            ctx_ty,
            lambda cx, pd=pdef: (
                lambda inp, ex, st: B.app(B.const(pd), inp, *ex, st)
            )(*_unpack_cx(cx)),
        )

        def _pc_core_ret(p: Expr, kk: int = k) -> Expr:
            inp, ex, st = _unpack_cx(B.fst(p))
            st_k = B.app(B.const(pr.vm_with_pc_st), st, B.w64_lit(kk), B.w64_lit(0))
            return step_inv_app(inp, ex, st_k)

        def _pc_core_body(p: Expr, kk: int = k) -> Expr:
            inp, ex, st = _unpack_cx(B.fst(p))
            hk = B.snd(p)
            ctx = StepCtx(pr, inv_fn_of(inp, ex), prog_e, kk, inp, ex, st, bool_inv_elim_def, br_if_generic_def)
            return pc_step_pfs[kk](ctx, inp, st, hk, *ex) if ex else pc_step_pfs[kk](ctx, inp, st, hk)

        cdef = sb.add_import_def(B.pi("p", cdom, _pc_core_ret), B.lam("p", cdom, _pc_core_body))
        core_pc_defs.append(cdef)

        ldom = _step_dom(ldef)

        def _leaf_ret(p: Expr) -> Expr:
            inp, ex, st = _unpack_cx(B.fst(p))
            return step_inv_app(inp, ex, st)

        def _leaf_body(p: Expr, kk: int = k, pd: ImportHandle = pdef, cd: ImportHandle = cdef, cd_e: Expr = cdom) -> Expr:
            cx = B.fst(p)
            inp, ex, st = _unpack_cx(cx)
            hst0 = B.fst(B.snd(p))
            hlf = B.snd(B.snd(p))
            kw = B.w64_lit(kk)
            st_k = B.app(B.const(pr.vm_with_pc_st), st, kw, B.w64_lit(0))
            q_l = step_inv_fn_of(inp, ex)
            pk_l = B.app(B.const(pd), inp, *ex)
            core_fn = B.lam("hk", B.arrow(B.unit(), B.app(pk_l, st_k)), lambda hk: B.app(B.const(cd), B.pair(cd_e, cx, B.app(hk, B.tt()))))
            return B.app(B.const(leaf_wrap_generic_def), q_l, pk_l, st, kw, core_fn, hst0, hlf)

        leaf_step_defs.append(sb.add_import_def(B.pi("p", ldom, _leaf_ret), B.lam("p", ldom, _leaf_body)))

    # 2c. Mirror pure 2-way `inv_layers` with 1-lam Sigma-packed `step_layers` up to `top_step_def`!
    cur_steps: List[ImportHandle] = list(leaf_step_defs)
    for layer_invs, _layer_starts, groups_meta in inv_layers:
        nxt_steps: List[ImportHandle] = []
        offset = 0
        for g_idx, (g_invs, g_starts) in enumerate(groups_meta):
            g_len = len(g_invs)
            g_steps = cur_steps[offset : offset + g_len]
            offset += g_len
            g_inv_def = layer_invs[g_idx]
            if g_len == 1:
                nxt_steps.append(g_steps[0])
                continue

            gdom = _step_dom(g_inv_def)
            d0_e = _step_dom(g_invs[0])
            d1_e = _step_dom(g_invs[1])

            def _grp_step_ret(p: Expr) -> Expr:
                inp, ex, st = _unpack_cx(B.fst(p))
                return step_inv_app(inp, ex, st)

            def _grp_step_body(
                p: Expr,
                d0: ImportHandle = g_invs[0],
                d1: ImportHandle = g_invs[1],
                p0: ImportHandle = g_steps[0],
                p1: ImportHandle = g_steps[1],
                dom0: Expr = d0_e,
                dom1: Expr = d1_e,
                s1: int = g_starts[1],
            ) -> Expr:
                cx = B.fst(p)
                inp, ex, st = _unpack_cx(cx)
                hst0 = B.fst(B.snd(p))
                hg = B.snd(B.snd(p))
                st0_ty = B.idf(B.w64(), B.vm_status(st), B.w64_lit(0))
                target = step_inv_app(inp, ex, st)
                lt_m = B.w64_lt(B.vm_pc(st), B.w64_lit(s1))
                ty_r = B.app(B.const(d1), inp, *ex, st)
                ty_l = B.app(B.const(d0), inp, *ex, st)
                return B.app(
                    B.const(dispatch2_simple_def),
                    lt_m,
                    lam_const(B.unit(), ty_r),
                    lam_const(B.unit(), ty_l),
                    target,
                    B.lam("hr", ty_r, lambda hr: B.app(B.const(p1), B.pair(dom1, cx, pair_f(st0_ty, ty_r, hst0, hr)))),
                    B.lam("hl", ty_l, lambda hl: B.app(B.const(p0), B.pair(dom0, cx, pair_f(st0_ty, ty_l, hst0, hl)))),
                    hg,
                )

            nxt_steps.append(sb.add_import_def(B.pi("p", gdom, _grp_step_ret), B.lam("p", gdom, _grp_step_body)))
        cur_steps = nxt_steps
    top_step_def = cur_steps[0]
    top_step_dom_e = _step_dom(top_inv_def)

    # 3. Combine into 1-lam `step_core_def` + thin `step_def` (zero nested dispatch blowup!)
    step_core_dom_def = sb.add_import_def(
        B.sort_f(0),
        B.sigma("cx", ctx_ty, lambda cx: (lambda inp, ex, st: inv_app(inp, ex, st))(*_unpack_cx(cx))),
    )
    step_core_dom_e = B.const(step_core_dom_def)

    def _call_d2(c: Expr, F_th: Expr, T_th: Expr, R: Expr, ff: Expr, ft: Expr, h: Expr) -> Expr:
        d2_cx = _pack_vals([B.bool_t(), thunk_ty, thunk_ty, B.sort_f(0)], [c, F_th, T_th, R])
        d2_pl = _pack_vals(
            [
                B.arrow(B.idf(B.bool_t(), c, B.false_v()), B.arrow(B.app(F_th, B.tt()), R)),
                B.arrow(B.idf(B.bool_t(), c, B.true_v()), B.arrow(B.app(T_th, B.tt()), R)),
                B.app(bool_if(thunk_ty, F_th, T_th, c), B.tt()),
            ],
            [ff, ft, h],
        )
        return B.app(B.const(dispatch2_def), B.pair(dispatch2_dom_e, d2_cx, d2_pl))

    def _build_step_core(p: Expr) -> Expr:
        cx = B.fst(p)
        h_inv = B.snd(p)
        inp, ex, st = _unpack_cx(cx)
        target = inv_app(inp, ex, B.silvm_step(prog_e, inp, st))
        inv_lam = inv_fn_of(inp, ex)

        def _via_idle(st_val: int, h_st_eq: Expr) -> Expr:
            sv = B.w64_lit(st_val)
            st_idle = B.app(B.const(pr.vm_with_pc_st), st, B.vm_pc(st), sv)
            hi_cx = _pack_vals([inv_ty, B.word_slice(), B.word_slice(), B.vm_state(), B.w64()], [inv_lam, prog_e, inp, st, sv])
            hi_pl = _pack_vals(
                [B.idf(B.w64(), B.vm_status(st), sv), B.idf(B.vm_state(), B.silvm_step(prog_e, inp, st_idle), st_idle), B.app(inv_lam, st)],
                [h_st_eq, B.refl_f(B.vm_state(), st_idle), h_inv],
            )
            return B.app(B.const(hoare_idle_generic_def), B.pair(hoare_idle_dom_e, hi_cx, hi_pl))

        running_ty = B.app(B.const(top_inv_def), inp, *ex, st)
        halt_ty = B.arrow(B.idf(B.w64(), B.vm_reg(0, st), B.w64_lit(1)), _call_goal(inp, ex))
        trap_ty = B.idf(B.w64(), B.vm_status(st), B.w64_lit(2))
        non_run_ty = lazy_if_ty(trap_ty, halt_ty, B.w64_eq(B.vm_status(st), B.w64_lit(1)))
        eq0 = B.w64_eq(B.vm_status(st), B.w64_lit(0))
        eq1 = B.w64_eq(B.vm_status(st), B.w64_lit(1))
        st0_ty = B.idf(B.w64(), B.vm_status(st), B.w64_lit(0))

        return _call_d2(
            eq0,
            lam_const(B.unit(), non_run_ty),
            lam_const(B.unit(), running_ty),
            target,
            B.lam(
                "_hf0",
                B.idf(B.bool_t(), eq0, B.false_v()),
                lambda _: B.lam(
                    "hnr",
                    non_run_ty,
                    lambda hnr: _call_d2(
                        eq1,
                        lam_const(B.unit(), trap_ty),
                        lam_const(B.unit(), halt_ty),
                        target,
                        B.lam("_hf1", B.idf(B.bool_t(), eq1, B.false_v()), lambda _: B.lam("htrap", trap_ty, lambda htrap: _via_idle(2, htrap))),
                        B.lam("ht1", B.idf(B.bool_t(), eq1, B.true_v()), lambda ht1: B.lam("_hh", halt_ty, lambda _: _via_idle(1, B.ax_w64_eq_sound(B.vm_status(st), B.w64_lit(1), ht1)))),
                        hnr,
                    ),
                ),
            ),
            B.lam("ht0", B.idf(B.bool_t(), eq0, B.true_v()), lambda ht0: B.lam("hrun", running_ty, lambda hrun: B.app(B.const(top_step_def), B.pair(top_step_dom_e, cx, pair_f(st0_ty, running_ty, B.ax_w64_eq_sound(B.vm_status(st), B.w64_lit(0), ht0), hrun))))),
            h_inv,
        )

    step_core_def = sb.add_import_def(
        B.pi("p", step_core_dom_e, lambda p: (lambda inp, ex, st: inv_app(inp, ex, B.silvm_step(prog_e, inp, st)))(*_unpack_cx(B.fst(p)))),
        B.lam("p", step_core_dom_e, _build_step_core),
    )
    step_ty = _pi_inv(lambda inp, ex, st: B.arrow(inv_app(inp, ex, st), inv_app(inp, ex, B.silvm_step(prog_e, inp, st))))
    step_body = _lam_inv(
        lambda inp, ex, st: B.lam(
            "hinv",
            inv_app(inp, ex, st),
            lambda hinv: B.app(B.const(step_core_def), B.pair(step_core_dom_e, _pack_cx(inp, ex, st), hinv)),
        ),
    )
    step_def = sb.add_import_def(step_ty, step_body)

    # 4. exec_preserves_Inv via single 1-lam `hoare_exec_generic_def` (ZERO unfolding of `inv_def`!)
    exec_binders: List[Tuple[str, Expr]] = [("inp", B.word_slice())] + list(extra_params) + [("g", B.w64())]
    exec_ty = B.pis(exec_binders, lambda *args: B.pi("st", B.vm_state(), lambda st: B.arrow(inv_app(args[0], args[1:-1], st), inv_app(args[0], args[1:-1], B.silvm_exec(prog_e, args[0], st, args[-1])))))
    exec_body = B.lams(
        exec_binders,
        lambda *args: B.lam(
            "st",
            B.vm_state(),
            lambda st: B.lam(
                "h0",
                inv_app(args[0], args[1:-1], st),
                lambda h0: (
                    lambda inv_l: (
                        lambda hstep_ty: B.app(
                            B.const(hoare_exec_generic_def),
                            B.pair(
                                hoare_exec_dom_e,
                                _pack_vals([B.word_slice(), B.word_slice(), inv_ty], [prog_e, args[0], inv_l]),
                                pair_f(hstep_ty, B.w64(), B.app(B.const(step_def), args[0], *args[1:-1]), args[-1]),
                            ),
                            B.pair(sh_ty_of(inv_l), st, h0),
                        )
                    )(B.pi("stv", B.vm_state(), lambda stv: B.arrow(B.app(inv_l, stv), B.app(inv_l, B.silvm_step(prog_e, args[0], stv)))))
                )(inv_fn_of(args[0], args[1:-1])),
            ),
        ),
    )
    exec_def = sb.add_import_def(exec_ty, exec_body)

    # 5. Final Soundness Theorem:
    #    Uses a SINGLE `OP_SILVM_EXEC` bound via `(lam sf, ...)(silvm_exec ...)` + combined
    #    `bool_and(w64_eq(vm_status sf, 1), w64_eq(vm_reg 0 sf, 1)) == true` so concrete instantiation
    #    runs `SilVM-0` STRICTLY ONCE (`1x`, NEVER `2x`/`4x`), and packs `sound_abs_core` in 1 lam!
    bool_and_elim_def = sb.add_import_def(
        B.pis(
            [("a", B.bool_t()), ("b", B.bool_t())],
            lambda a, b: B.arrow(
                B.idf(B.bool_t(), bool_and(a, b), B.true_v()),
                and_f(B.idf(B.bool_t(), a, B.true_v()), B.idf(B.bool_t(), b, B.true_v())),
            ),
        ),
        B.lams(
            [("a", B.bool_t()), ("b", B.bool_t())],
            lambda a, b: B.bool_rec(
                B.lam(
                    "x",
                    B.bool_t(),
                    lambda x: B.arrow(
                        B.idf(B.bool_t(), bool_and(x, b), B.true_v()),
                        and_f(B.idf(B.bool_t(), x, B.true_v()), B.idf(B.bool_t(), b, B.true_v())),
                    ),
                ),
                B.lam(
                    "h",
                    B.idf(B.bool_t(), B.false_v(), B.true_v()),
                    lambda h: exfalso_f(
                        and_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.idf(B.bool_t(), b, B.true_v())),
                        B.app(B.const(pr.d_true_ne_false), pr.sym(B.bool_t(), B.false_v(), B.true_v(), h)),
                    ),
                ),
                B.lam(
                    "h",
                    B.idf(B.bool_t(), b, B.true_v()),
                    lambda h: pair_f(B.idf(B.bool_t(), B.true_v(), B.true_v()), B.idf(B.bool_t(), b, B.true_v()), B.refl_f(B.bool_t(), B.true_v()), h),
                ),
                a,
            ),
        ),
    )

    def _vm_ok_both(sf: Expr) -> Expr:
        return bool_and(B.w64_eq(B.vm_status(sf), B.w64_lit(1)), B.w64_eq(B.vm_reg(0, sf), B.w64_lit(1)))

    abs_cx_tys: List[Expr] = [B.word_slice()] + [ty for _, ty in extra_params] + [B.w64(), B.vm_state()]
    n_abs_cx = len(abs_cx_tys)
    abs_cx_ty = _pack_tys(abs_cx_tys)

    def _unpack_abs_cx(cx: Expr) -> Tuple[Expr, List[Expr], Expr, Expr]:
        vs = _unpack_n(cx, n_abs_cx)
        return (vs[0], vs[1:-2], vs[-2], vs[-1])

    def _pack_abs_cx(inp: Expr, ex: Sequence[Expr], g: Expr, st0: Expr) -> Expr:
        return _pack_vals(abs_cx_tys, [inp, *ex, g, st0])

    sound_abs_dom_def = sb.add_import_def(
        B.sort_f(0),
        B.sigma(
            "cx",
            abs_cx_ty,
            lambda cx: (
                lambda inp, ex, g, st0: and_f(
                    inv_app(inp, ex, st0),
                    B.idf(B.bool_t(), _vm_ok_both(B.silvm_exec(prog_e, inp, st0, g)), B.true_v()),
                )
            )(*_unpack_abs_cx(cx)),
        ),
    )
    sound_abs_dom_e = B.const(sound_abs_dom_def)

    def _abs_core_body(p: Expr) -> Expr:
        inp, ex, g, st0 = _unpack_abs_cx(B.fst(p))
        h0 = B.fst(B.snd(p))
        h_ok = B.snd(B.snd(p))
        sf = B.silvm_exec(prog_e, inp, st0, g)
        inv_lam = inv_fn_of(inp, ex)
        h_both = B.app(B.const(bool_and_elim_def), B.w64_eq(B.vm_status(sf), B.w64_lit(1)), B.w64_eq(B.vm_reg(0, sf), B.w64_lit(1)), h_ok)
        h_halt = B.ax_w64_eq_sound(B.vm_status(sf), B.w64_lit(1), B.fst(h_both))
        h_r0 = B.ax_w64_eq_sound(B.vm_reg(0, sf), B.w64_lit(1), B.snd(h_both))
        sf1 = B.app(B.const(pr.vm_with_pc_st), sf, B.vm_pc(sf), B.w64_lit(1))
        p_eq = B.app(B.const(pr.vm_rewrite_pc_st), sf, B.vm_pc(sf), B.w64_lit(1), B.refl_f(B.w64(), B.vm_pc(sf)), h_halt)
        return B.app(
            pr.transport(B.vm_state(), inv_lam, sf, sf1, pr.sym(B.vm_state(), sf1, sf, p_eq), B.app(B.const(exec_def), inp, *ex, g, st0, h0)),
            h_r0,
        )

    sound_abs_core_def = sb.add_import_def(
        B.pi("p", sound_abs_dom_e, lambda p: (lambda inp, ex, _g, _st0: _call_goal(inp, ex))(*_unpack_abs_cx(B.fst(p)))),
        B.lam("p", sound_abs_dom_e, _abs_core_body),
    )

    # Wrap `init_state_fn(inp)` in a lazy DEF + pass via `sound_abs_curried` so `slice_zero(303104)` is NEVER duplicated!
    init_st_def = sb.add_import_def(
        B.arrow(B.word_slice(), B.vm_state()),
        B.lam("inp", B.word_slice(), init_state_fn),
    )

    def _snd_ok_ty_st(inp: Expr, g: Expr, st0: Expr) -> Expr:
        return B.app(
            B.lam("sf", B.vm_state(), lambda sf: B.idf(B.bool_t(), _vm_ok_both(sf), B.true_v())),
            B.silvm_exec(prog_e, inp, st0, g),
        )

    def _snd_ok_ty(inp: Expr, g: Expr) -> Expr:
        return _snd_ok_ty_st(inp, g, init_state_fn(inp))

    def _snd_ret(inp: Expr) -> Expr:
        if init_hyp_fn is not None:
            return _pi_ex(lambda ex: B.arrow(_call_init_hyp(inp, ex), _call_goal(inp, ex)))
        return _pi_ex(lambda ex: _call_goal(inp, ex))

    # 1-lam Sigma-packed helper taking abstract `st0` so `slice_zero(N)` isn't duplicated and zero 2^6 lam blowup!
    sfs_cx_tys: List[Expr] = [B.word_slice(), B.w64(), B.vm_state()]
    sfs_cx_ty = _pack_tys(sfs_cx_tys)

    def _sfs_h0_ty(inp: Expr, st0: Expr) -> Expr:
        if init_hyp_fn is not None:
            return _pi_ex(lambda ex: B.arrow(_call_init_hyp(inp, ex), inv_app(inp, ex, st0)))
        return _pi_ex(lambda ex: inv_app(inp, ex, st0))

    sfs_dom_def = sb.add_import_def(
        B.sort_f(0),
        B.sigma(
            "cx",
            sfs_cx_ty,
            lambda cx: (
                lambda inp, g, st0: and_f(_sfs_h0_ty(inp, st0), _snd_ok_ty_st(inp, g, st0))
            )(*_unpack_n(cx, 3)),
        ),
    )
    sfs_dom_e = B.const(sfs_dom_def)

    def _sfs_body(p: Expr) -> Expr:
        inp, g, st0 = _unpack_n(B.fst(p), 3)
        h0 = B.fst(B.snd(p))
        hok = B.snd(B.snd(p))
        if init_hyp_fn is not None:
            return _lam_ex(
                lambda ex: B.lam(
                    "hhyp",
                    _call_init_hyp(inp, ex),
                    lambda hhyp: B.app(
                        B.const(sound_abs_core_def),
                        B.pair(
                            sound_abs_dom_e,
                            _pack_abs_cx(inp, ex, g, st0),
                            pair_f(inv_app(inp, ex, st0), _snd_ok_ty_st(inp, g, st0), B.app(h0, *ex, hhyp), hok),
                        ),
                    ),
                ),
            )
        return _lam_ex(
            lambda ex: B.app(
                B.const(sound_abs_core_def),
                B.pair(
                    sound_abs_dom_e,
                    _pack_abs_cx(inp, ex, g, st0),
                    pair_f(inv_app(inp, ex, st0), _snd_ok_ty_st(inp, g, st0), B.app(h0, *ex) if ex else h0, hok),
                ),
            ),
        )

    sound_from_st0_core_def = sb.add_import_def(
        B.pi("p", sfs_dom_e, lambda p: _snd_ret(_unpack_n(B.fst(p), 3)[0])),
        B.lam("p", sfs_dom_e, _sfs_body),
    )

    init_pf_def = sb.add_import_def(
        B.pi(
            "inp",
            B.word_slice(),
            lambda inp: _pi_ex(lambda ex: B.arrow(_call_init_hyp(inp, ex), inv_app(inp, ex, B.app(B.const(init_st_def), inp))))
            if init_hyp_fn is not None
            else _pi_ex(lambda ex: inv_app(inp, ex, B.app(B.const(init_st_def), inp))),
        ),
        B.lam(
            "inp",
            B.word_slice(),
            lambda inp: _lam_ex(lambda ex: B.lam("hhyp", _call_init_hyp(inp, ex), lambda hhyp: _call_init_pf(inp, ex, hhyp)))
            if init_hyp_fn is not None
            else _lam_ex(lambda ex: _call_init_pf(inp, ex)),
        ),
    )

    sound_ty = B.pis(
        [("inp", B.word_slice()), ("g", B.w64())],
        lambda inp, g: B.arrow(_snd_ok_ty_st(inp, g, B.app(B.const(init_st_def), inp)), _snd_ret(inp)),
    )
    sound_body = B.lams(
        [("inp", B.word_slice()), ("g", B.w64())],
        lambda inp, g: B.lam(
            "hok",
            _snd_ok_ty_st(inp, g, B.app(B.const(init_st_def), inp)),
            lambda hok: (
                lambda st0: B.app(
                    B.const(sound_from_st0_core_def),
                    B.pair(
                        sfs_dom_e,
                        _pack_vals(sfs_cx_tys, [inp, g, st0]),
                        pair_f(_sfs_h0_ty(inp, st0), _snd_ok_ty_st(inp, g, st0), B.app(B.const(init_pf_def), inp), hok),
                    ),
                )
            )(B.app(B.const(init_st_def), inp)),
        ),
    )
    sound_def = sb.add_import_def(sound_ty, sound_body)
    sb.add_thm(sound_ty, B.const(sound_def), name=f"{name_prefix}_soundness")
    return (inv_def, sound_def)


# ---------------------------------------------------------------------------
# Self-Test Against BOTH Checker A (C99) & Checker B (Rust)
# ---------------------------------------------------------------------------

def _self_test() -> None:
    sb = B.SlabBuilder()
    pr = ModAPrelude(sb)

    sb.add_thm(B.pi("x", pr.intz(), lambda x: pr.znonneg(pr.zmul(x, x))), B.const(pr.z_mul_self_nonneg), name="test_z_sq_nonneg")
    sb.add_thm(B.arrow(pr.znonneg(B.pair(pr.intz(), B.nat_lit(2), B.nat_lit(4))), B.empty()), B.lam("h", pr.znonneg(B.pair(pr.intz(), B.nat_lit(2), B.nat_lit(4))), lambda h: pr.contradict_z_nonneg(2, 4, h)), name="test_neg2_not_nonneg")
    kge8 = pr.build_k_ge_bound_lemma(8)
    sb.add_thm(B.pi("k", B.nat(), lambda k: B.arrow(B.idf(B.w64(), pr.w64_nat(k), B.w64_lit(8)), B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), pr.add(B.nat_lit(8), d), k)))), B.const(kge8), name="test_kge8")

    # End-to-end Hoare soundness proof for a 5-instruction SilVM-0 program checking inp[0] == 7!
    asm = S.SilVMAssembler()
    asm.movi("r1", 0)
    asm.load_in("r2", "r1")
    asm.movi("r3", 7)
    asm.eq("r0", "r2", "r3")
    asm.halt()
    prog_words = asm.assemble()

    goal_fn = lambda inp: B.idf(B.w64(), B.slice_get(inp, B.w64_lit(0)), B.w64_lit(7))
    init_st_fn = lambda _inp: B.mk_ground_vm_state()
    inv0 = lambda inp, st: B.unit()
    inv1 = lambda inp, st: B.idf(B.w64(), B.vm_reg(1, st), B.w64_lit(0))
    inv2 = lambda inp, st: B.idf(B.w64(), B.vm_reg(2, st), B.slice_get(inp, B.w64_lit(0)))
    inv3 = lambda inp, st: and_f(B.idf(B.w64(), B.vm_reg(2, st), B.slice_get(inp, B.w64_lit(0))), B.idf(B.w64(), B.vm_reg(3, st), B.w64_lit(7)))
    inv4 = lambda inp, st: B.arrow(B.idf(B.w64(), B.vm_reg(0, st), B.w64_lit(1)), goal_fn(inp))

    def step0(_ctx: StepCtx, _inp: Expr, _st: Expr, _h: Expr) -> Expr:
        return B.refl_f(B.w64(), B.w64_lit(0))

    def step1(ctx: StepCtx, inp: Expr, st: Expr, h: Expr) -> Expr:
        return ctx.load_in(2, 1, lambda _ht: pr.cong(B.w64(), B.w64(), B.lam("idx", B.w64(), lambda idx: B.slice_get(inp, idx)), B.vm_reg(1, st), B.w64_lit(0), h))

    def step2(_ctx: StepCtx, inp: Expr, st: Expr, h: Expr) -> Expr:
        return pair_f(B.idf(B.w64(), B.vm_reg(2, st), B.slice_get(inp, B.w64_lit(0))), B.idf(B.w64(), B.w64_lit(7), B.w64_lit(7)), h, B.refl_f(B.w64(), B.w64_lit(7)))

    def step3(_ctx: StepCtx, inp: Expr, st: Expr, h: Expr) -> Expr:
        h_r2, h_r3 = B.fst(h), B.snd(h)
        eq_b = B.w64_eq(B.vm_reg(2, st), B.vm_reg(3, st))
        return B.lam(
            "hr0",
            B.idf(B.w64(), bool_to_w64(eq_b), B.w64_lit(1)),
            lambda hr0: pr.bool_cases_eq(
                eq_b,
                goal_fn(inp),
                lambda hf: exfalso_f(goal_fn(inp), pr.w64_lit_ne(0, 1, pr.transport(B.bool_t(), B.lam("b", B.bool_t(), lambda b: B.idf(B.w64(), bool_to_w64(b), B.w64_lit(1))), eq_b, B.false_v(), hf, hr0))),
                lambda ht: pr.trans(B.w64(), B.slice_get(inp, B.w64_lit(0)), B.vm_reg(2, st), B.w64_lit(7), pr.sym(B.w64(), B.vm_reg(2, st), B.slice_get(inp, B.w64_lit(0)), h_r2), pr.trans(B.w64(), B.vm_reg(2, st), B.vm_reg(3, st), B.w64_lit(7), B.ax_w64_eq_sound(B.vm_reg(2, st), B.vm_reg(3, st), ht), h_r3)),
            ),
        )

    def step4(_ctx: StepCtx, _inp: Expr, _st: Expr, h: Expr) -> Expr:
        return h

    _, sound_def = build_hoare_soundness(
        sb,
        pr,
        prog_words=prog_words,
        goal_fn=goal_fn,
        init_state_fn=init_st_fn,
        pc_invs=(inv0, inv1, inv2, inv3, inv4),
        pc_step_pfs=(step0, step1, step2, step3, step4),
        init_inv_pf=lambda _inp: B.tt(),
        name_prefix="selftest_eq7",
    )

    target_inp = B.word_slice_lit((7,))
    sb.add_thm(goal_fn(target_inp), B.app(B.const(sound_def), target_inp, B.w64_lit(16), B.refl_f(B.bool_t(), B.true_v())), name="selftest_eq7_inst")

    built = sb.build()
    with tempfile.TemporaryDirectory() as td:
        sp = Path(td).joinpath("mod_a_lib_test.slab")
        sp.write_bytes(built.slab_bytes)
        nonce = os.urandom(16).hex()
        r_a = subprocess.run([r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe", "verify", str(sp), "--nonce", nonce], capture_output=True, text=True, check=False)
        r_b = subprocess.run([r"E:\math-big-bang-v2\cargo-target\release\siv3.exe", "verify", str(sp), "--nonce", nonce], capture_output=True, text=True, check=False)
        assert r_a.returncode == 0, f"C99 failed: {r_a.stdout} {r_a.stderr}"
        assert r_b.returncode == 0, f"Rust failed: {r_b.stdout} {r_b.stderr}"
        assert r_a.stdout.strip() == r_b.stdout.strip(), f"Parity mismatch: {r_a.stdout!r} vs {r_b.stdout!r}"
        print(f"mod_a_lib self-test PASS: {r_a.stdout.strip()} (imports={len(built.imports)}, items={len(built.items)}, zone_a={built.zone_a_len}B)")


if __name__ == "__main__":
    _self_test()
