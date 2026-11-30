r"""Ring-2 Module-A `RealIM` Inhabitance Proofs (`ANTI-VAC-CONT-1`) for `0`, `-1`, `1/3`, & `sqrt(2)`.

Spec: `spec/DBALL_CONTINUUM_3C.md` §4 & `spec/SEMANTIC_ORACLE_GATE.md` §2 (`ANTI-VAC-CONT-1`).
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`).

Formalizes Cauchy nested dyadic ball streams directly in `2LTT-SILICON-A` Module A:
  RealIM := Sigma (seq : Nat -> Prod IntZ IntZ),
              (Pi k : Nat, z_le (fst (seq k)) (snd (seq k)))
           /\ (Pi k : Nat, Nested (seq (succ k)) (seq k))
           /\ (Pi k : Nat, RadLE2PowNegK (seq k))
where `seq(k) = (lo, hi)` denotes `[lo * 2^{-k}, hi * 2^{-k}]`,
`Nested` checks `2*lo(k) <= lo(k+1)` AND `hi(k+1) <= 2*hi(k)`, and
`RadLE2PowNegK` checks `hi(k) <= lo(k) + 2` (i.e. `rad(seq k) <= 2^{-k}`).

Proves explicit universally quantified (`forall k : Nat`) inhabitants for:
  1. `0`       (exact point stream `lo = hi = 0`)
  2. `-1`      (exact point stream `lo = hi = -(2^k)`)
  3. `1/3`     (binary alternating stream with exact invariant `forall k, 3*q(k) + r(k) = 2^k`)
  4. `sqrt(2)` (binary bisection stream with exact invariant `forall k, q(k)^2 <= 2*4^k < (q(k)+1)^2`)
AND embeds concrete `DBall<L>` (`L in {1, 2, 4, 8}`) witnesses (`REALIM31` `WordSliceLit`s)
for clean-room `flint.arb` cross-verification!
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units.dball import dball_core as DC  # noqa: E402

Expr = B.Expr
ImportHandle = B.ImportHandle

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")


def _conj(*xs: Expr) -> Expr:
    cur = xs[-1]
    for x in reversed(xs[:-1]):
        cur = L.and_f(x, cur)
    return cur


def _mk_conj(tys: Sequence[Expr], vals: Sequence[Expr]) -> Expr:
    cur_t, cur_v = tys[-1], vals[-1]
    for t, v in zip(reversed(tys[:-1]), reversed(vals[:-1])):
        cur_v = L.pair_f(t, cur_t, v, cur_v)
        cur_t = L.and_f(t, cur_t)
    return cur_v


class RealIMModuleADefs:
    """Complete `2LTT-SILICON-A` Module-A formalization of `RealIM` + 4 explicit witnesses."""

    def __init__(self, sb: B.SlabBuilder, pr: L.ModAPrelude) -> None:
        self.sb = sb
        self.pr = pr
        iz = pr.intz()
        self.ball_ty = B.prod(iz, iz)

        # Basic Nat helpers (compact DEF-backed combinators)
        self.nat_le = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.sort_f(0))),
            B.lams(
                [("a", B.nat()), ("b", B.nat())],
                lambda a, b: B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), pr.add(a, d), b)),
            ),
        )
        self.nat_double = sb.add_import_def(
            B.arrow(B.nat(), B.nat()),
            B.lam(
                "n",
                B.nat(),
                lambda n: B.nat_rec(
                    L.lam_const(B.nat(), B.nat()),
                    B.zero(),
                    L.lam_const(B.nat(), B.lam("r", B.nat(), lambda r: B.succ(B.succ(r)))),
                    n,
                ),
            ),
        )
        self.pow2 = sb.add_import_def(
            B.arrow(B.nat(), B.nat()),
            B.lam(
                "k",
                B.nat(),
                lambda k: B.nat_rec(
                    L.lam_const(B.nat(), B.nat()),
                    B.nat_lit(1),
                    L.lam_const(B.nat(), B.lam("r", B.nat(), lambda r: self.dbl(r))),
                    k,
                ),
            ),
        )
        self.pow4 = sb.add_import_def(
            B.arrow(B.nat(), B.nat()),
            B.lam(
                "k",
                B.nat(),
                lambda k: B.nat_rec(
                    L.lam_const(B.nat(), B.nat()),
                    B.nat_lit(1),
                    L.lam_const(B.nat(), B.lam("r", B.nat(), lambda r: self.dbl(self.dbl(r)))),
                    k,
                ),
            ),
        )

        # Decidable `nat_le_bool : Nat -> Nat -> Bool` via nested Nat.rec
        self.nat_le_bool = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.bool_t())),
            B.lam(
                "a",
                B.nat(),
                lambda a: B.nat_rec(
                    L.lam_const(B.nat(), B.arrow(B.nat(), B.bool_t())),
                    L.lam_const(B.nat(), B.true_v()),
                    B.lam(
                        "_k",
                        B.nat(),
                        lambda _k: B.lam(
                            "ih",
                            B.arrow(B.nat(), B.bool_t()),
                            lambda ih: B.lam(
                                "b",
                                B.nat(),
                                lambda b: B.nat_rec(
                                    L.lam_const(B.nat(), B.bool_t()),
                                    B.false_v(),
                                    B.lam("m", B.nat(), lambda m: L.lam_const(B.bool_t(), B.app(ih, m))),
                                    b,
                                ),
                            ),
                        ),
                    ),
                    a,
                ),
            ),
        )

        # Soundness of `nat_le_bool`: true => a <= b; false => succ b <= a
        self.nat_le_bool_true = self._def_nat_le_bool_true()
        self.nat_le_bool_false = self._def_nat_le_bool_false()

        # Arithmetic helper lemmas for `dbl`, `1/3`, and `sqrt(2)`
        self.dbl_eq_add = self._def_dbl_eq_add()
        self.dbl_add = self._def_dbl_add()
        self.dbl_mul_r = self._def_dbl_mul_r()
        self.le_refl = self._def_le_refl()
        self.le_succ_r = self._def_le_succ_r()
        self.le_mul_l = self._def_le_mul_l()
        self.mul4_eq_dd = self._def_mul4_eq_dd()
        self.sq_dbl = self._def_sq_dbl()
        self.sq_dbl_succ = self._def_sq_dbl_succ()

        # Exact IntZ order `z_le(x, y)` and `z_double(x)`
        self.z_le = sb.add_import_def(
            B.arrow(iz, B.arrow(iz, B.sort_f(0))),
            B.lams(
                [("x", iz), ("y", iz)],
                lambda x, y: self.nle(pr.add(pr.zp(x), pr.zn(y)), pr.add(pr.zp(y), pr.zn(x))),
            ),
        )
        self.z_double = sb.add_import_def(
            B.arrow(iz, iz),
            B.lam("x", iz, lambda x: pr.zmk(self.dbl(pr.zp(x)), self.dbl(pr.zn(x)))),
        )
        self.z_le_pos = self._def_z_le_pos()
        self.z_le_neg_refl = self._def_z_le_neg_refl()
        self.z_le_neg_plus2 = self._def_z_le_neg_plus2()

        # `RealIM` Cauchy Nested Dyadic Ball Stream Type (`Sort(F, 0)`)
        self.valid_ball = sb.add_import_def(
            B.arrow(self.ball_ty, B.sort_f(0)),
            B.lam("b", self.ball_ty, lambda b: self.zle(B.fst(b), B.snd(b))),
        )
        self.nested_ball = sb.add_import_def(
            B.arrow(self.ball_ty, B.arrow(self.ball_ty, B.sort_f(0))),
            B.lams(
                [("b_next", self.ball_ty), ("b_cur", self.ball_ty)],
                lambda bn, bc: L.and_f(
                    self.zle(self.zdbl(B.fst(bc)), B.fst(bn)),
                    self.zle(B.snd(bn), self.zdbl(B.snd(bc))),
                ),
            ),
        )
        self.rad_bound = sb.add_import_def(
            B.arrow(self.ball_ty, B.sort_f(0)),
            B.lam("b", self.ball_ty, lambda b: self.zle(B.snd(b), pr.zadd(B.fst(b), pr.zpos(B.nat_lit(2))))),
        )
        self.realim_ty = sb.add_import_def(
            B.sort_f(0),
            B.sigma(
                "seq",
                B.arrow(B.nat(), self.ball_ty),
                lambda seq: _conj(
                    B.pi("k", B.nat(), lambda k: B.app(B.const(self.valid_ball), B.app(seq, k))),
                    B.pi(
                        "k",
                        B.nat(),
                        lambda k: B.app(B.const(self.nested_ball), B.app(seq, B.succ(k)), B.app(seq, k)),
                    ),
                    B.pi("k", B.nat(), lambda k: B.app(B.const(self.rad_bound), B.app(seq, k))),
                ),
            ),
        )

    def nle(self, a: Expr, b: Expr) -> Expr:
        return B.app(B.const(self.nat_le), a, b)

    def dbl(self, n: Expr) -> Expr:
        return B.app(B.const(self.nat_double), n)

    def zle(self, x: Expr, y: Expr) -> Expr:
        return B.app(B.const(self.z_le), x, y)

    def zdbl(self, x: Expr) -> Expr:
        return B.app(B.const(self.z_double), x)

    def le_pair(self, a: Expr, b: Expr, d: Expr, eq_pf: Expr) -> Expr:
        return B.pair(
            B.sigma("d", B.nat(), lambda dv: B.idf(B.nat(), self.pr.add(a, dv), b)),
            d,
            eq_pf,
        )

    def _def_nat_le_bool_true(self) -> ImportHandle:
        pr = self.pr
        ty = B.pis(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.arrow(
                B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), a, b), B.true_v()),
                self.nle(a, b),
            ),
        )
        body = B.lam(
            "a",
            B.nat(),
            lambda a: B.nat_rec(
                B.lam(
                    "x",
                    B.nat(),
                    lambda x: B.pi(
                        "b",
                        B.nat(),
                        lambda b: B.arrow(
                            B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), x, b), B.true_v()),
                            self.nle(x, b),
                        ),
                    ),
                ),
                B.lam(
                    "b",
                    B.nat(),
                    lambda b: L.lam_const(
                        B.idf(B.bool_t(), B.true_v(), B.true_v()),
                        self.le_pair(B.zero(), b, b, B.refl_f(B.nat(), b)),
                    ),
                ),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.pi(
                            "b",
                            B.nat(),
                            lambda b: B.arrow(
                                B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), k, b), B.true_v()),
                                self.nle(k, b),
                            ),
                        ),
                        lambda ih: B.lam(
                            "b",
                            B.nat(),
                            lambda b: B.nat_rec(
                                B.lam(
                                    "y",
                                    B.nat(),
                                    lambda y: B.arrow(
                                        B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), B.succ(k), y), B.true_v()),
                                        self.nle(B.succ(k), y),
                                    ),
                                ),
                                B.lam(
                                    "h",
                                    B.idf(B.bool_t(), B.false_v(), B.true_v()),
                                    lambda h: L.exfalso_f(self.nle(B.succ(k), B.zero()), pr.false_ne_true(h)),
                                ),
                                B.lam(
                                    "m",
                                    B.nat(),
                                    lambda m: L.lam_const(
                                        B.arrow(
                                            B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), B.succ(k), m), B.true_v()),
                                            self.nle(B.succ(k), m),
                                        ),
                                        B.lam(
                                            "h",
                                            B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), k, m), B.true_v()),
                                            lambda h: pr.sigma_elim(
                                                B.nat(),
                                                lambda d: B.idf(B.nat(), pr.add(k, d), m),
                                                self.nle(B.succ(k), B.succ(m)),
                                                lambda d, hd: self.le_pair(
                                                    B.succ(k),
                                                    B.succ(m),
                                                    d,
                                                    pr.cong(
                                                        B.nat(),
                                                        B.nat(),
                                                        B.lam("z", B.nat(), lambda z: B.succ(z)),
                                                        pr.add(k, d),
                                                        m,
                                                        hd,
                                                    ),
                                                ),
                                                B.app(ih, m, h),
                                            ),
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

    def _def_nat_le_bool_false(self) -> ImportHandle:
        pr = self.pr
        ty = B.pis(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.arrow(
                B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), a, b), B.false_v()),
                self.nle(B.succ(b), a),
            ),
        )
        body = B.lam(
            "a",
            B.nat(),
            lambda a: B.nat_rec(
                B.lam(
                    "x",
                    B.nat(),
                    lambda x: B.pi(
                        "b",
                        B.nat(),
                        lambda b: B.arrow(
                            B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), x, b), B.false_v()),
                            self.nle(B.succ(b), x),
                        ),
                    ),
                ),
                B.lam(
                    "b",
                    B.nat(),
                    lambda b: B.lam(
                        "h",
                        B.idf(B.bool_t(), B.true_v(), B.false_v()),
                        lambda h: L.exfalso_f(self.nle(B.succ(b), B.zero()), pr.true_ne_false(h)),
                    ),
                ),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.pi(
                            "b",
                            B.nat(),
                            lambda b: B.arrow(
                                B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), k, b), B.false_v()),
                                self.nle(B.succ(b), k),
                            ),
                        ),
                        lambda ih: B.lam(
                            "b",
                            B.nat(),
                            lambda b: B.nat_rec(
                                B.lam(
                                    "y",
                                    B.nat(),
                                    lambda y: B.arrow(
                                        B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), B.succ(k), y), B.false_v()),
                                        self.nle(B.succ(y), B.succ(k)),
                                    ),
                                ),
                                L.lam_const(
                                    B.idf(B.bool_t(), B.false_v(), B.false_v()),
                                    self.le_pair(B.nat_lit(1), B.succ(k), k, B.refl_f(B.nat(), B.succ(k))),
                                ),
                                B.lam(
                                    "m",
                                    B.nat(),
                                    lambda m: L.lam_const(
                                        B.arrow(
                                            B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), B.succ(k), m), B.false_v()),
                                            self.nle(B.succ(m), B.succ(k)),
                                        ),
                                        B.lam(
                                            "h",
                                            B.idf(B.bool_t(), B.app(B.const(self.nat_le_bool), k, m), B.false_v()),
                                            lambda h: pr.sigma_elim(
                                                B.nat(),
                                                lambda d: B.idf(B.nat(), pr.add(B.succ(m), d), k),
                                                self.nle(B.succ(B.succ(m)), B.succ(k)),
                                                lambda d, hd: self.le_pair(
                                                    B.succ(B.succ(m)),
                                                    B.succ(k),
                                                    d,
                                                    pr.cong(
                                                        B.nat(),
                                                        B.nat(),
                                                        B.lam("z", B.nat(), lambda z: B.succ(z)),
                                                        pr.add(B.succ(m), d),
                                                        k,
                                                        hd,
                                                    ),
                                                ),
                                                B.app(ih, m, h),
                                            ),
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

    def _def_dbl_eq_add(self) -> ImportHandle:
        pr = self.pr
        ty = B.pi("n", B.nat(), lambda n: B.idf(B.nat(), self.dbl(n), pr.add(n, n)))
        body = B.lam(
            "n",
            B.nat(),
            lambda n: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.dbl(k), pr.add(k, k))),
                B.refl_f(B.nat(), B.zero()),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.idf(B.nat(), self.dbl(k), pr.add(k, k)),
                        lambda ih: pr.trans(
                            B.nat(),
                            B.succ(B.succ(self.dbl(k))),
                            B.succ(B.succ(pr.add(k, k))),
                            B.succ(pr.add(k, B.succ(k))),
                            pr.cong(
                                B.nat(),
                                B.nat(),
                                B.lam("x", B.nat(), lambda x: B.succ(B.succ(x))),
                                self.dbl(k),
                                pr.add(k, k),
                                ih,
                            ),
                            pr.cong(
                                B.nat(),
                                B.nat(),
                                B.lam("x", B.nat(), lambda x: B.succ(x)),
                                B.succ(pr.add(k, k)),
                                pr.add(k, B.succ(k)),
                                pr.sym(B.nat(), pr.add(k, B.succ(k)), B.succ(pr.add(k, k)), B.app(B.const(pr.nat_add_succ_r), k, k)),
                            ),
                        ),
                    ),
                ),
                n,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_dbl_add(self) -> ImportHandle:
        pr = self.pr
        ty = B.pis(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.idf(B.nat(), self.dbl(pr.add(a, b)), pr.add(self.dbl(a), self.dbl(b))),
        )
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.dbl(pr.add(k, b)), pr.add(self.dbl(k), self.dbl(b)))),
                B.refl_f(B.nat(), self.dbl(b)),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.idf(B.nat(), self.dbl(pr.add(k, b)), pr.add(self.dbl(k), self.dbl(b))),
                        lambda ih: pr.cong(
                            B.nat(),
                            B.nat(),
                            B.lam("x", B.nat(), lambda x: B.succ(B.succ(x))),
                            self.dbl(pr.add(k, b)),
                            pr.add(self.dbl(k), self.dbl(b)),
                            ih,
                        ),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_dbl_mul_r(self) -> ImportHandle:
        pr = self.pr
        ty = B.pis(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.idf(B.nat(), pr.mul(a, self.dbl(b)), self.dbl(pr.mul(a, b))),
        )
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), pr.mul(k, self.dbl(b)), self.dbl(pr.mul(k, b)))),
                B.refl_f(B.nat(), B.zero()),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.idf(B.nat(), pr.mul(k, self.dbl(b)), self.dbl(pr.mul(k, b))),
                        lambda ih: pr.trans(
                            B.nat(),
                            pr.add(self.dbl(b), pr.mul(k, self.dbl(b))),
                            pr.add(self.dbl(b), self.dbl(pr.mul(k, b))),
                            self.dbl(pr.add(b, pr.mul(k, b))),
                            pr.cong(
                                B.nat(),
                                B.nat(),
                                B.lam("x", B.nat(), lambda x: pr.add(self.dbl(b), x)),
                                pr.mul(k, self.dbl(b)),
                                self.dbl(pr.mul(k, b)),
                                ih,
                            ),
                            pr.sym(
                                B.nat(),
                                self.dbl(pr.add(b, pr.mul(k, b))),
                                pr.add(self.dbl(b), self.dbl(pr.mul(k, b))),
                                B.app(B.const(self.dbl_add), b, pr.mul(k, b)),
                            ),
                        ),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_le_refl(self) -> ImportHandle:
        pr = self.pr
        ty = B.pi("n", B.nat(), lambda n: self.nle(n, n))
        body = B.lam("n", B.nat(), lambda n: self.le_pair(n, n, B.zero(), B.app(B.const(pr.nat_add_zero_r), n)))
        return self.sb.add_import_def(ty, body)

    def _def_le_succ_r(self) -> ImportHandle:
        pr = self.pr
        ty = B.pi("n", B.nat(), lambda n: self.nle(n, B.succ(n)))
        body = B.lam(
            "n",
            B.nat(),
            lambda n: self.le_pair(
                n,
                B.succ(n),
                B.nat_lit(1),
                pr.trans(
                    B.nat(),
                    pr.add(n, B.nat_lit(1)),
                    B.succ(pr.add(n, B.zero())),
                    B.succ(n),
                    B.app(B.const(pr.nat_add_succ_r), n, B.zero()),
                    pr.cong(
                        B.nat(),
                        B.nat(),
                        B.lam("x", B.nat(), lambda x: B.succ(x)),
                        pr.add(n, B.zero()),
                        n,
                        B.app(B.const(pr.nat_add_zero_r), n),
                    ),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_le_mul_l(self) -> ImportHandle:
        pr = self.pr
        ty = B.pis(
            [("c", B.nat()), ("a", B.nat()), ("b", B.nat())],
            lambda c, a, b: B.arrow(self.nle(a, b), self.nle(pr.mul(c, a), pr.mul(c, b))),
        )
        body = B.lams(
            [("c", B.nat()), ("a", B.nat()), ("b", B.nat())],
            lambda c, a, b: B.lam(
                "h",
                self.nle(a, b),
                lambda h: pr.sigma_elim(
                    B.nat(),
                    lambda d: B.idf(B.nat(), pr.add(a, d), b),
                    self.nle(pr.mul(c, a), pr.mul(c, b)),
                    lambda d, hd: self.le_pair(
                        pr.mul(c, a),
                        pr.mul(c, b),
                        pr.mul(c, d),
                        pr.trans(
                            B.nat(),
                            pr.add(pr.mul(c, a), pr.mul(c, d)),
                            pr.mul(c, pr.add(a, d)),
                            pr.mul(c, b),
                            pr.sym(
                                B.nat(),
                                pr.mul(c, pr.add(a, d)),
                                pr.add(pr.mul(c, a), pr.mul(c, d)),
                                B.app(B.const(pr.nat_mul_distrib_l), c, a, d),
                            ),
                            pr.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: pr.mul(c, x)), pr.add(a, d), b, hd),
                        ),
                    ),
                    h,
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_mul4_eq_dd(self) -> ImportHandle:
        """Prove `mul 4 x = dbl (dbl x)`."""
        pr = self.pr
        ty = B.pi("x", B.nat(), lambda x: B.idf(B.nat(), pr.mul(B.nat_lit(4), x), self.dbl(self.dbl(x))))
        # mul 4 x reduces definitionally to add x (add x (add x (add x 0)))!
        body = B.lam(
            "x",
            B.nat(),
            lambda x: (
                lambda e1, e2, e3: pr.trans(
                    B.nat(),
                    pr.mul(B.nat_lit(4), x),
                    pr.add(pr.add(x, x), pr.add(x, x)),
                    self.dbl(self.dbl(x)),
                    pr.trans(
                        B.nat(),
                        pr.add(x, pr.add(x, pr.add(x, pr.add(x, B.zero())))),
                        pr.add(x, pr.add(x, pr.add(x, x))),
                        pr.add(pr.add(x, x), pr.add(x, x)),
                        pr.cong(
                            B.nat(),
                            B.nat(),
                            B.lam("t", B.nat(), lambda t: pr.add(x, pr.add(x, pr.add(x, t)))),
                            pr.add(x, B.zero()),
                            x,
                            B.app(B.const(pr.nat_add_zero_r), x),
                        ),
                        pr.sym(
                            B.nat(),
                            pr.add(pr.add(x, x), pr.add(x, x)),
                            pr.add(x, pr.add(x, pr.add(x, x))),
                            B.app(B.const(pr.nat_add_assoc), x, x, pr.add(x, x)),
                        ),
                    ),
                    pr.trans(
                        B.nat(),
                        pr.add(pr.add(x, x), pr.add(x, x)),
                        self.dbl(pr.add(x, x)),
                        self.dbl(self.dbl(x)),
                        e1,
                        e2,
                    ),
                )
            )(
                pr.sym(B.nat(), self.dbl(pr.add(x, x)), pr.add(pr.add(x, x), pr.add(x, x)), B.app(B.const(self.dbl_eq_add), pr.add(x, x))),
                pr.cong(
                    B.nat(),
                    B.nat(),
                    B.lam("t", B.nat(), lambda t: self.dbl(t)),
                    pr.add(x, x),
                    self.dbl(x),
                    pr.sym(B.nat(), self.dbl(x), pr.add(x, x), B.app(B.const(self.dbl_eq_add), x)),
                ),
                B.tt(),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_sq_dbl(self) -> ImportHandle:
        """Prove `mul (dbl q) (dbl q) = mul 4 (mul q q)`."""
        pr = self.pr
        ty = B.pi("q", B.nat(), lambda q: B.idf(B.nat(), pr.mul(self.dbl(q), self.dbl(q)), pr.mul(B.nat_lit(4), pr.mul(q, q))))
        body = B.lam(
            "q",
            B.nat(),
            lambda q: (
                lambda qq: pr.trans(
                    B.nat(),
                    pr.mul(self.dbl(q), self.dbl(q)),
                    self.dbl(pr.mul(self.dbl(q), q)),
                    pr.mul(B.nat_lit(4), qq),
                    B.app(B.const(self.dbl_mul_r), self.dbl(q), q),
                    pr.trans(
                        B.nat(),
                        self.dbl(pr.mul(self.dbl(q), q)),
                        self.dbl(self.dbl(qq)),
                        pr.mul(B.nat_lit(4), qq),
                        pr.cong(
                            B.nat(),
                            B.nat(),
                            B.lam("t", B.nat(), lambda t: self.dbl(t)),
                            pr.mul(self.dbl(q), q),
                            self.dbl(qq),
                            pr.trans(
                                B.nat(),
                                pr.mul(self.dbl(q), q),
                                pr.mul(q, self.dbl(q)),
                                self.dbl(qq),
                                B.app(B.const(pr.nat_mul_comm), self.dbl(q), q),
                                B.app(B.const(self.dbl_mul_r), q, q),
                            ),
                        ),
                        pr.sym(B.nat(), pr.mul(B.nat_lit(4), qq), self.dbl(self.dbl(qq)), B.app(B.const(self.mul4_eq_dd), qq)),
                    ),
                )
            )(pr.mul(q, q)),
        )
        return self.sb.add_import_def(ty, body)

    def _def_sq_dbl_succ(self) -> ImportHandle:
        """Prove `mul (succ (succ (dbl q))) (succ (succ (dbl q))) = mul 4 (mul (succ q) (succ q))`."""
        # Notice `dbl (succ q)` reduces DEFINITIONALLY to `succ (succ (dbl q))`!
        pr = self.pr
        ty = B.pi(
            "q",
            B.nat(),
            lambda q: B.idf(
                B.nat(),
                pr.mul(B.succ(B.succ(self.dbl(q))), B.succ(B.succ(self.dbl(q)))),
                pr.mul(B.nat_lit(4), pr.mul(B.succ(q), B.succ(q))),
            ),
        )
        body = B.lam("q", B.nat(), lambda q: B.app(B.const(self.sq_dbl), B.succ(q)))
        return self.sb.add_import_def(ty, body)

    def _def_z_le_pos(self) -> ImportHandle:
        pr = self.pr
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(self.nle(a, b), self.zle(pr.zmk(a, B.zero()), pr.zmk(b, B.zero()))))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.lam(
                "h",
                self.nle(a, b),
                lambda h: pr.sigma_elim(
                    B.nat(),
                    lambda d: B.idf(B.nat(), pr.add(a, d), b),
                    self.zle(pr.zmk(a, B.zero()), pr.zmk(b, B.zero())),
                    lambda d, hd: self.le_pair(
                        pr.add(a, B.zero()),
                        pr.add(b, B.zero()),
                        d,
                        pr.trans(
                            B.nat(),
                            pr.add(pr.add(a, B.zero()), d),
                            pr.add(a, d),
                            pr.add(b, B.zero()),
                            pr.cong(B.nat(), B.nat(), B.lam("t", B.nat(), lambda t: pr.add(t, d)), pr.add(a, B.zero()), a, B.app(B.const(pr.nat_add_zero_r), a)),
                            pr.trans(
                                B.nat(),
                                pr.add(a, d),
                                b,
                                pr.add(b, B.zero()),
                                hd,
                                pr.sym(B.nat(), pr.add(b, B.zero()), b, B.app(B.const(pr.nat_add_zero_r), b)),
                            ),
                        ),
                    ),
                    h,
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_z_le_neg_refl(self) -> ImportHandle:
        pr = self.pr
        ty = B.pi("n", B.nat(), lambda n: self.zle(pr.zmk(B.zero(), n), pr.zmk(B.zero(), n)))
        body = B.lam(
            "n",
            B.nat(),
            lambda n: self.le_pair(
                pr.add(B.zero(), n),
                pr.add(B.zero(), n),
                B.zero(),
                B.app(B.const(pr.nat_add_zero_r), n),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_z_le_neg_plus2(self) -> ImportHandle:
        pr = self.pr
        ty = B.pi("n", B.nat(), lambda n: self.zle(pr.zmk(B.zero(), n), pr.zadd(pr.zmk(B.zero(), n), pr.zpos(B.nat_lit(2)))))
        # add (add 0 (add n 0)) 2 = add (add 0 2) n  ->  add (add n 0) 2 = succ (succ n)
        body = B.lam(
            "n",
            B.nat(),
            lambda n: self.le_pair(
                pr.add(B.zero(), pr.add(n, B.zero())),
                pr.add(B.nat_lit(2), n),
                B.nat_lit(2),
                pr.trans(
                    B.nat(),
                    pr.add(pr.add(n, B.zero()), B.nat_lit(2)),
                    pr.add(n, B.nat_lit(2)),
                    pr.add(B.nat_lit(2), n),
                    pr.cong(
                        B.nat(),
                        B.nat(),
                        B.lam("t", B.nat(), lambda t: pr.add(t, B.nat_lit(2))),
                        pr.add(n, B.zero()),
                        n,
                        B.app(B.const(pr.nat_add_zero_r), n),
                    ),
                    B.app(B.const(pr.nat_add_comm), n, B.nat_lit(2)),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    # -----------------------------------------------------------------------
    # Build All 4 Ring-2 Module-A `RealIM` Witnesses (`0`, `-1`, `1/3`, `sqrt(2)`)
    # -----------------------------------------------------------------------

    def add_all_witness_theorems(self) -> None:
        pr = self.pr
        sb = self.sb
        bt = self.ball_ty
        rim = B.const(self.realim_ty)

        def _pack_realim(seq: Expr, pf_v: Expr, pf_n: Expr, pf_r: Expr) -> Expr:
            tys = [
                B.pi("k", B.nat(), lambda k: B.app(B.const(self.valid_ball), B.app(seq, k))),
                B.pi("k", B.nat(), lambda k: B.app(B.const(self.nested_ball), B.app(seq, B.succ(k)), B.app(seq, k))),
                B.pi("k", B.nat(), lambda k: B.app(B.const(self.rad_bound), B.app(seq, k))),
            ]
            return B.pair(
                B.sigma(
                    "s",
                    B.arrow(B.nat(), bt),
                    lambda s: _conj(
                        B.pi("k", B.nat(), lambda k: B.app(B.const(self.valid_ball), B.app(s, k))),
                        B.pi("k", B.nat(), lambda k: B.app(B.const(self.nested_ball), B.app(s, B.succ(k)), B.app(s, k))),
                        B.pi("k", B.nat(), lambda k: B.app(B.const(self.rad_bound), B.app(s, k))),
                    ),
                ),
                seq,
                _mk_conj(tys, [pf_v, pf_n, pf_r]),
            )

        # 1. Witness `0 : RealIM`
        z0 = pr.zmk(B.zero(), B.zero())
        seq0_def = sb.add_import_def(B.arrow(B.nat(), bt), L.lam_const(B.nat(), L.pair_f(pr.intz(), pr.intz(), z0, z0)))
        seq0 = B.const(seq0_def)
        pf0_v = L.lam_const(B.nat(), self.le_pair(B.zero(), B.zero(), B.zero(), B.refl_f(B.nat(), B.zero())))
        pf0_n = L.lam_const(
            B.nat(),
            L.pair_f(
                self.zle(self.zdbl(z0), z0),
                self.zle(z0, self.zdbl(z0)),
                self.le_pair(B.zero(), B.zero(), B.zero(), B.refl_f(B.nat(), B.zero())),
                self.le_pair(B.zero(), B.zero(), B.zero(), B.refl_f(B.nat(), B.zero())),
            ),
        )
        pf0_r = L.lam_const(B.nat(), self.le_pair(B.zero(), B.nat_lit(2), B.nat_lit(2), B.refl_f(B.nat(), B.nat_lit(2))))
        sb.add_thm(rim, _pack_realim(seq0, pf0_v, pf0_n, pf0_r), name="realim_zero")

        # 2. Witness `-1 : RealIM`
        seq_m1_def = sb.add_import_def(
            B.arrow(B.nat(), bt),
            B.lam("k", B.nat(), lambda k: L.pair_f(pr.intz(), pr.intz(), pr.zmk(B.zero(), B.app(B.const(self.pow2), k)), pr.zmk(B.zero(), B.app(B.const(self.pow2), k)))),
        )
        seq_m1 = B.const(seq_m1_def)
        pf_m1_v = B.lam("k", B.nat(), lambda k: B.app(B.const(self.z_le_neg_refl), B.app(B.const(self.pow2), k)))
        pf_m1_n = B.lam(
            "k",
            B.nat(),
            lambda k: L.pair_f(
                self.zle(self.zdbl(pr.zmk(B.zero(), B.app(B.const(self.pow2), k))), pr.zmk(B.zero(), B.app(B.const(self.pow2), B.succ(k)))),
                self.zle(pr.zmk(B.zero(), B.app(B.const(self.pow2), B.succ(k))), self.zdbl(pr.zmk(B.zero(), B.app(B.const(self.pow2), k)))),
                B.app(B.const(self.z_le_neg_refl), self.dbl(B.app(B.const(self.pow2), k))),
                B.app(B.const(self.z_le_neg_refl), self.dbl(B.app(B.const(self.pow2), k))),
            ),
        )
        pf_m1_r = B.lam("k", B.nat(), lambda k: B.app(B.const(self.z_le_neg_plus2), B.app(B.const(self.pow2), k)))
        sb.add_thm(rim, _pack_realim(seq_m1, pf_m1_v, pf_m1_n, pf_m1_r), name="realim_neg_one")

        # 3. Witness `1/3 : RealIM` + exact invariant `forall k, 3*q(k) + r(k) = 2^k`
        st_ty = B.prod(B.bool_t(), B.nat())
        third_state = sb.add_import_def(
            B.arrow(B.nat(), st_ty),
            B.lam(
                "k",
                B.nat(),
                lambda k: B.nat_rec(
                    L.lam_const(B.nat(), st_ty),
                    L.pair_f(B.bool_t(), B.nat(), B.false_v(), B.zero()),
                    L.lam_const(
                        B.nat(),
                        B.lam(
                            "st",
                            st_ty,
                            lambda st: L.pair_f(
                                B.bool_t(),
                                B.nat(),
                                L.bool_not(B.fst(st)),
                                L.bool_if(B.nat(), self.dbl(B.snd(st)), B.succ(self.dbl(B.snd(st))), B.fst(st)),
                            ),
                        ),
                    ),
                    k,
                ),
            ),
        )
        third_q = sb.add_import_def(B.arrow(B.nat(), B.nat()), B.lam("k", B.nat(), lambda k: B.snd(B.app(B.const(third_state), k))))
        seq_third_def = sb.add_import_def(
            B.arrow(B.nat(), bt),
            B.lam(
                "k",
                B.nat(),
                lambda k: L.pair_f(
                    pr.intz(),
                    pr.intz(),
                    pr.zmk(B.app(B.const(third_q), k), B.zero()),
                    pr.zmk(B.succ(B.app(B.const(third_q), k)), B.zero()),
                ),
            ),
        )
        seq_third = B.const(seq_third_def)

        # Shared helper: `forall q, succ q <= q + 2` (in IntZ)
        le_succ_plus2 = sb.add_import_def(
            B.pi("q", B.nat(), lambda q: self.nle(B.succ(q), pr.add(q, B.nat_lit(2)))),
            B.lam(
                "q",
                B.nat(),
                lambda q: self.le_pair(
                    B.succ(q),
                    pr.add(q, B.nat_lit(2)),
                    B.nat_lit(1),
                    pr.trans(
                        B.nat(),
                        B.succ(pr.add(q, B.nat_lit(1))),
                        B.succ(B.succ(pr.add(q, B.zero()))),
                        pr.add(q, B.nat_lit(2)),
                        pr.cong(B.nat(), B.nat(), B.lam("t", B.nat(), lambda t: B.succ(t)), pr.add(q, B.nat_lit(1)), B.succ(pr.add(q, B.zero())), B.app(B.const(pr.nat_add_succ_r), q, B.zero())),
                        pr.trans(
                            B.nat(),
                            B.succ(B.succ(pr.add(q, B.zero()))),
                            B.succ(pr.add(q, B.nat_lit(1))),
                            pr.add(q, B.nat_lit(2)),
                            pr.cong(B.nat(), B.nat(), B.lam("t", B.nat(), lambda t: B.succ(t)), B.succ(pr.add(q, B.zero())), pr.add(q, B.nat_lit(1)), pr.sym(B.nat(), pr.add(q, B.nat_lit(1)), B.succ(pr.add(q, B.zero())), B.app(B.const(pr.nat_add_succ_r), q, B.zero()))),
                            pr.sym(B.nat(), pr.add(q, B.nat_lit(2)), B.succ(pr.add(q, B.nat_lit(1))), B.app(B.const(pr.nat_add_succ_r), q, B.nat_lit(1))),
                        ),
                    ),
                ),
            ),
        )
        rad_unit_step = sb.add_import_def(
            B.pi("q", B.nat(), lambda q: self.zle(pr.zmk(B.succ(q), B.zero()), pr.zadd(pr.zmk(q, B.zero()), pr.zpos(B.nat_lit(2))))),
            B.lam("q", B.nat(), lambda q: B.app(B.const(self.z_le_pos), B.succ(q), pr.add(q, B.nat_lit(2)), B.app(B.const(le_succ_plus2), q))),
        )
        # Shared nested step helper: given `b : Bool` and `q : Nat`, `(2q + b, 2q + b + 1)` nests inside `(q, q + 1)`!
        nested_bit_step = sb.add_import_def(
            B.pis(
                [("b", B.bool_t()), ("q", B.nat())],
                lambda b, q: (
                    lambda qn: B.app(
                        B.const(self.nested_ball),
                        L.pair_f(pr.intz(), pr.intz(), pr.zmk(qn, B.zero()), pr.zmk(B.succ(qn), B.zero())),
                        L.pair_f(pr.intz(), pr.intz(), pr.zmk(q, B.zero()), pr.zmk(B.succ(q), B.zero())),
                    )
                )(L.bool_if(B.nat(), self.dbl(q), B.succ(self.dbl(q)), b)),
            ),
            B.lams(
                [("b", B.bool_t()), ("q", B.nat())],
                lambda b, q: B.bool_rec(
                    B.lam(
                        "bv",
                        B.bool_t(),
                        lambda bv: (
                            lambda qn: B.app(
                                B.const(self.nested_ball),
                                L.pair_f(pr.intz(), pr.intz(), pr.zmk(qn, B.zero()), pr.zmk(B.succ(qn), B.zero())),
                                L.pair_f(pr.intz(), pr.intz(), pr.zmk(q, B.zero()), pr.zmk(B.succ(q), B.zero())),
                            )
                        )(L.bool_if(B.nat(), self.dbl(q), B.succ(self.dbl(q)), bv)),
                    ),
                    # bv = false: qn = dbl q, hi = succ (dbl q) <= succ (succ (dbl q))
                    L.pair_f(
                        self.zle(pr.zmk(self.dbl(q), B.zero()), pr.zmk(self.dbl(q), B.zero())),
                        self.zle(pr.zmk(B.succ(self.dbl(q)), B.zero()), pr.zmk(B.succ(B.succ(self.dbl(q))), B.zero())),
                        B.app(B.const(self.z_le_pos), self.dbl(q), self.dbl(q), B.app(B.const(self.le_refl), self.dbl(q))),
                        B.app(B.const(self.z_le_pos), B.succ(self.dbl(q)), B.succ(B.succ(self.dbl(q))), B.app(B.const(self.le_succ_r), B.succ(self.dbl(q)))),
                    ),
                    # bv = true: qn = succ (dbl q), hi = succ (succ (dbl q)) <= succ (succ (dbl q))
                    L.pair_f(
                        self.zle(pr.zmk(self.dbl(q), B.zero()), pr.zmk(B.succ(self.dbl(q)), B.zero())),
                        self.zle(pr.zmk(B.succ(B.succ(self.dbl(q))), B.zero()), pr.zmk(B.succ(B.succ(self.dbl(q))), B.zero())),
                        B.app(B.const(self.z_le_pos), self.dbl(q), B.succ(self.dbl(q)), B.app(B.const(self.le_succ_r), self.dbl(q))),
                        B.app(B.const(self.z_le_pos), B.succ(B.succ(self.dbl(q))), B.succ(B.succ(self.dbl(q))), B.app(B.const(self.le_refl), B.succ(B.succ(self.dbl(q))))),
                    ),
                    b,
                ),
            ),
        )

        pf_third_v = B.lam("k", B.nat(), lambda k: B.app(B.const(self.z_le_pos), B.app(B.const(third_q), k), B.succ(B.app(B.const(third_q), k)), B.app(B.const(self.le_succ_r), B.app(B.const(third_q), k))))
        pf_third_n = B.lam("k", B.nat(), lambda k: B.app(B.const(nested_bit_step), B.fst(B.app(B.const(third_state), k)), B.app(B.const(third_q), k)))
        pf_third_r = B.lam("k", B.nat(), lambda k: B.app(B.const(rad_unit_step), B.app(B.const(third_q), k)))
        sb.add_thm(rim, _pack_realim(seq_third, pf_third_v, pf_third_n, pf_third_r), name="realim_one_third")

        # Exact invariant `forall k, 3 * q(k) + (1 if even else 2) = 2^k`
        def _third_inv(k: Expr) -> Expr:
            st = B.app(B.const(third_state), k)
            rem_v = L.bool_if(B.nat(), B.nat_lit(1), B.nat_lit(2), B.fst(st))
            return B.idf(B.nat(), pr.add(pr.mul(B.nat_lit(3), B.snd(st)), rem_v), B.app(B.const(self.pow2), k))

        # Helper: `add (mul 3 (dbl q)) 2 = dbl (add (mul 3 q) 1)`
        third_step_even = sb.add_import_def(
            B.pi("q", B.nat(), lambda q: B.idf(B.nat(), pr.add(pr.mul(B.nat_lit(3), self.dbl(q)), B.nat_lit(2)), self.dbl(pr.add(pr.mul(B.nat_lit(3), q), B.nat_lit(1))))),
            B.lam(
                "q",
                B.nat(),
                lambda q: pr.trans(
                    B.nat(),
                    pr.add(pr.mul(B.nat_lit(3), self.dbl(q)), B.nat_lit(2)),
                    pr.add(self.dbl(pr.mul(B.nat_lit(3), q)), self.dbl(B.nat_lit(1))),
                    self.dbl(pr.add(pr.mul(B.nat_lit(3), q), B.nat_lit(1))),
                    pr.cong(B.nat(), B.nat(), B.lam("t", B.nat(), lambda t: pr.add(t, B.nat_lit(2))), pr.mul(B.nat_lit(3), self.dbl(q)), self.dbl(pr.mul(B.nat_lit(3), q)), B.app(B.const(self.dbl_mul_r), B.nat_lit(3), q)),
                    pr.sym(B.nat(), self.dbl(pr.add(pr.mul(B.nat_lit(3), q), B.nat_lit(1))), pr.add(self.dbl(pr.mul(B.nat_lit(3), q)), B.nat_lit(2)), B.app(B.const(self.dbl_add), pr.mul(B.nat_lit(3), q), B.nat_lit(1))),
                ),
            ),
        )
        # Helper: `add (mul 3 (succ (dbl q))) 1 = dbl (add (mul 3 q) 2)`
        # Notice `mul 3 (succ x) = add (succ x) (add (succ x) (add (succ x) 0))` = `add (mul 3 x) 3`!
        mul3_succ = sb.add_import_def(
            B.pi("x", B.nat(), lambda x: B.idf(B.nat(), pr.mul(B.nat_lit(3), B.succ(x)), pr.add(pr.mul(B.nat_lit(3), x), B.nat_lit(3)))),
            B.lam(
                "x",
                B.nat(),
                lambda x: pr.trans(
                    B.nat(),
                    pr.mul(B.nat_lit(3), B.succ(x)),
                    pr.mul(B.nat_lit(3), pr.add(x, B.nat_lit(1))),
                    pr.add(pr.mul(B.nat_lit(3), x), B.nat_lit(3)),
                    pr.cong(
                        B.nat(),
                        B.nat(),
                        B.lam("t", B.nat(), lambda t: pr.mul(B.nat_lit(3), t)),
                        B.succ(x),
                        pr.add(x, B.nat_lit(1)),
                        pr.sym(
                            B.nat(),
                            pr.add(x, B.nat_lit(1)),
                            B.succ(x),
                            pr.trans(
                                B.nat(),
                                pr.add(x, B.nat_lit(1)),
                                B.succ(pr.add(x, B.zero())),
                                B.succ(x),
                                B.app(B.const(pr.nat_add_succ_r), x, B.zero()),
                                pr.cong(B.nat(), B.nat(), B.lam("t", B.nat(), lambda t: B.succ(t)), pr.add(x, B.zero()), x, B.app(B.const(pr.nat_add_zero_r), x)),
                            ),
                        ),
                    ),
                    B.app(B.const(pr.nat_mul_distrib_l), B.nat_lit(3), x, B.nat_lit(1)),
                ),
            ),
        )
        third_step_odd = sb.add_import_def(
            B.pi("q", B.nat(), lambda q: B.idf(B.nat(), pr.add(pr.mul(B.nat_lit(3), B.succ(self.dbl(q))), B.nat_lit(1)), self.dbl(pr.add(pr.mul(B.nat_lit(3), q), B.nat_lit(2))))),
            B.lam(
                "q",
                B.nat(),
                lambda q: pr.trans(
                    B.nat(),
                    pr.add(pr.mul(B.nat_lit(3), B.succ(self.dbl(q))), B.nat_lit(1)),
                    pr.add(pr.add(pr.mul(B.nat_lit(3), self.dbl(q)), B.nat_lit(3)), B.nat_lit(1)),
                    self.dbl(pr.add(pr.mul(B.nat_lit(3), q), B.nat_lit(2))),
                    pr.cong(B.nat(), B.nat(), B.lam("t", B.nat(), lambda t: pr.add(t, B.nat_lit(1))), pr.mul(B.nat_lit(3), B.succ(self.dbl(q))), pr.add(pr.mul(B.nat_lit(3), self.dbl(q)), B.nat_lit(3)), B.app(B.const(mul3_succ), self.dbl(q))),
                    pr.trans(
                        B.nat(),
                        pr.add(pr.add(pr.mul(B.nat_lit(3), self.dbl(q)), B.nat_lit(3)), B.nat_lit(1)),
                        pr.add(self.dbl(pr.mul(B.nat_lit(3), q)), B.nat_lit(4)),
                        self.dbl(pr.add(pr.mul(B.nat_lit(3), q), B.nat_lit(2))),
                        pr.trans(
                            B.nat(),
                            pr.add(pr.add(pr.mul(B.nat_lit(3), self.dbl(q)), B.nat_lit(3)), B.nat_lit(1)),
                            pr.add(pr.mul(B.nat_lit(3), self.dbl(q)), B.nat_lit(4)),
                            pr.add(self.dbl(pr.mul(B.nat_lit(3), q)), B.nat_lit(4)),
                            B.app(B.const(pr.nat_add_assoc), pr.mul(B.nat_lit(3), self.dbl(q)), B.nat_lit(3), B.nat_lit(1)),
                            pr.cong(B.nat(), B.nat(), B.lam("t", B.nat(), lambda t: pr.add(t, B.nat_lit(4))), pr.mul(B.nat_lit(3), self.dbl(q)), self.dbl(pr.mul(B.nat_lit(3), q)), B.app(B.const(self.dbl_mul_r), B.nat_lit(3), q)),
                        ),
                        pr.sym(B.nat(), self.dbl(pr.add(pr.mul(B.nat_lit(3), q), B.nat_lit(2))), pr.add(self.dbl(pr.mul(B.nat_lit(3), q)), B.nat_lit(4)), B.app(B.const(self.dbl_add), pr.mul(B.nat_lit(3), q), B.nat_lit(2))),
                    ),
                ),
            ),
        )
        third_inv_pf = B.lam(
            "k",
            B.nat(),
            lambda k: B.nat_rec(
                B.lam("m", B.nat(), _third_inv),
                B.refl_f(B.nat(), B.nat_lit(1)),
                B.lam(
                    "m",
                    B.nat(),
                    lambda m: B.lam(
                        "ih",
                        _third_inv(m),
                        lambda ih: (
                            lambda st: B.app(
                                B.bool_rec(
                                    B.lam(
                                        "bv",
                                        B.bool_t(),
                                        lambda bv: B.arrow(
                                            B.idf(B.nat(), pr.add(pr.mul(B.nat_lit(3), B.snd(st)), L.bool_if(B.nat(), B.nat_lit(1), B.nat_lit(2), bv)), B.app(B.const(self.pow2), m)),
                                            B.idf(
                                                B.nat(),
                                                pr.add(
                                                    pr.mul(B.nat_lit(3), L.bool_if(B.nat(), self.dbl(B.snd(st)), B.succ(self.dbl(B.snd(st))), bv)),
                                                    L.bool_if(B.nat(), B.nat_lit(1), B.nat_lit(2), L.bool_not(bv)),
                                                ),
                                                self.dbl(B.app(B.const(self.pow2), m)),
                                            ),
                                        ),
                                    ),
                                    B.lam(
                                        "he",
                                        B.idf(B.nat(), pr.add(pr.mul(B.nat_lit(3), B.snd(st)), B.nat_lit(1)), B.app(B.const(self.pow2), m)),
                                        lambda he: pr.trans(
                                            B.nat(),
                                            pr.add(pr.mul(B.nat_lit(3), self.dbl(B.snd(st))), B.nat_lit(2)),
                                            self.dbl(pr.add(pr.mul(B.nat_lit(3), B.snd(st)), B.nat_lit(1))),
                                            self.dbl(B.app(B.const(self.pow2), m)),
                                            B.app(B.const(third_step_even), B.snd(st)),
                                            pr.cong(B.nat(), B.nat(), B.lam("t", B.nat(), lambda t: self.dbl(t)), pr.add(pr.mul(B.nat_lit(3), B.snd(st)), B.nat_lit(1)), B.app(B.const(self.pow2), m), he),
                                        ),
                                    ),
                                    B.lam(
                                        "ho",
                                        B.idf(B.nat(), pr.add(pr.mul(B.nat_lit(3), B.snd(st)), B.nat_lit(2)), B.app(B.const(self.pow2), m)),
                                        lambda ho: pr.trans(
                                            B.nat(),
                                            pr.add(pr.mul(B.nat_lit(3), B.succ(self.dbl(B.snd(st)))), B.nat_lit(1)),
                                            self.dbl(pr.add(pr.mul(B.nat_lit(3), B.snd(st)), B.nat_lit(2))),
                                            self.dbl(B.app(B.const(self.pow2), m)),
                                            B.app(B.const(third_step_odd), B.snd(st)),
                                            pr.cong(B.nat(), B.nat(), B.lam("t", B.nat(), lambda t: self.dbl(t)), pr.add(pr.mul(B.nat_lit(3), B.snd(st)), B.nat_lit(2)), B.app(B.const(self.pow2), m), ho),
                                        ),
                                    ),
                                    B.fst(st),
                                ),
                                ih,
                            )
                        )(B.app(B.const(third_state), m)),
                    ),
                ),
                k,
            ),
        )
        sb.add_thm(B.pi("k", B.nat(), _third_inv), third_inv_pf, name="realim_one_third_exact_inv")

        # 4. Witness `sqrt(2) : RealIM` + exact invariant `forall k, q(k)^2 <= 2*4^k < (q(k)+1)^2`
        sqrt2_test = sb.add_import_def(
            B.pis([("k", B.nat()), ("q", B.nat())], lambda *_: B.bool_t()),
            B.lams(
                [("k", B.nat()), ("q", B.nat())],
                lambda k, q: (
                    lambda cand: B.app(B.const(self.nat_le_bool), pr.mul(cand, cand), pr.mul(B.nat_lit(2), B.app(B.const(self.pow4), B.succ(k))))
                )(B.succ(self.dbl(q))),
            ),
        )
        sqrt2_q = sb.add_import_def(
            B.arrow(B.nat(), B.nat()),
            B.lam(
                "k",
                B.nat(),
                lambda k: B.nat_rec(
                    L.lam_const(B.nat(), B.nat()),
                    B.nat_lit(1),
                    B.lam(
                        "m",
                        B.nat(),
                        lambda m: B.lam(
                            "q",
                            B.nat(),
                            lambda q: L.bool_if(B.nat(), self.dbl(q), B.succ(self.dbl(q)), B.app(B.const(sqrt2_test), m, q)),
                        ),
                    ),
                    k,
                ),
            ),
        )
        seq_sqrt2_def = sb.add_import_def(
            B.arrow(B.nat(), bt),
            B.lam(
                "k",
                B.nat(),
                lambda k: L.pair_f(
                    pr.intz(),
                    pr.intz(),
                    pr.zmk(B.app(B.const(sqrt2_q), k), B.zero()),
                    pr.zmk(B.succ(B.app(B.const(sqrt2_q), k)), B.zero()),
                ),
            ),
        )
        seq_sqrt2 = B.const(seq_sqrt2_def)
        pf_s2_v = B.lam("k", B.nat(), lambda k: B.app(B.const(self.z_le_pos), B.app(B.const(sqrt2_q), k), B.succ(B.app(B.const(sqrt2_q), k)), B.app(B.const(self.le_succ_r), B.app(B.const(sqrt2_q), k))))
        pf_s2_n = B.lam("k", B.nat(), lambda k: B.app(B.const(nested_bit_step), B.app(B.const(sqrt2_test), k, B.app(B.const(sqrt2_q), k)), B.app(B.const(sqrt2_q), k)))
        pf_s2_r = B.lam("k", B.nat(), lambda k: B.app(B.const(rad_unit_step), B.app(B.const(sqrt2_q), k)))
        sb.add_thm(rim, _pack_realim(seq_sqrt2, pf_s2_v, pf_s2_n, pf_s2_r), name="realim_sqrt2")

        # Exact invariant `forall k, q(k)^2 <= 2*4^k /\ succ(2*4^k) <= (q(k)+1)^2`
        # Helper: `mul 4 (mul 2 x) = mul 2 (dbl (dbl x))`
        mul4_mul2 = sb.add_import_def(
            B.pi("x", B.nat(), lambda x: B.idf(B.nat(), pr.mul(B.nat_lit(4), pr.mul(B.nat_lit(2), x)), pr.mul(B.nat_lit(2), self.dbl(self.dbl(x))))),
            B.lam(
                "x",
                B.nat(),
                lambda x: pr.trans(
                    B.nat(),
                    pr.mul(B.nat_lit(4), pr.mul(B.nat_lit(2), x)),
                    pr.mul(B.nat_lit(2), pr.mul(B.nat_lit(4), x)),
                    pr.mul(B.nat_lit(2), self.dbl(self.dbl(x))),
                    pr.trans(
                        B.nat(),
                        pr.mul(B.nat_lit(4), pr.mul(B.nat_lit(2), x)),
                        pr.mul(pr.mul(B.nat_lit(4), B.nat_lit(2)), x),
                        pr.mul(B.nat_lit(2), pr.mul(B.nat_lit(4), x)),
                        pr.sym(B.nat(), pr.mul(pr.mul(B.nat_lit(4), B.nat_lit(2)), x), pr.mul(B.nat_lit(4), pr.mul(B.nat_lit(2), x)), B.app(B.const(pr.nat_mul_assoc), B.nat_lit(4), B.nat_lit(2), x)),
                        B.app(B.const(pr.nat_mul_assoc), B.nat_lit(2), B.nat_lit(4), x),
                    ),
                    pr.cong(B.nat(), B.nat(), B.lam("t", B.nat(), lambda t: pr.mul(B.nat_lit(2), t)), pr.mul(B.nat_lit(4), x), self.dbl(self.dbl(x)), B.app(B.const(self.mul4_eq_dd), x)),
                ),
            ),
        )
        # Helper: `succ (mul 4 t) <= mul 4 (succ t)` (since `mul 4 (succ t) = add (succ t) ... = add (mul 4 t) 4`)
        succ_mul4_le = sb.add_import_def(
            B.pi("t", B.nat(), lambda t: self.nle(B.succ(pr.mul(B.nat_lit(4), t)), pr.mul(B.nat_lit(4), B.succ(t)))),
            B.lam(
                "t",
                B.nat(),
                lambda t: self.le_pair(
                    B.succ(pr.mul(B.nat_lit(4), t)),
                    pr.mul(B.nat_lit(4), B.succ(t)),
                    B.nat_lit(3),
                    pr.trans(
                        B.nat(),
                        B.succ(pr.add(pr.mul(B.nat_lit(4), t), B.nat_lit(3))),
                        pr.add(pr.mul(B.nat_lit(4), t), B.nat_lit(4)),
                        pr.mul(B.nat_lit(4), B.succ(t)),
                        pr.sym(B.nat(), pr.add(pr.mul(B.nat_lit(4), t), B.nat_lit(4)), B.succ(pr.add(pr.mul(B.nat_lit(4), t), B.nat_lit(3))), B.app(B.const(pr.nat_add_succ_r), pr.mul(B.nat_lit(4), t), B.nat_lit(3))),
                        pr.trans(
                            B.nat(),
                            pr.add(pr.mul(B.nat_lit(4), t), B.nat_lit(4)),
                            pr.mul(B.nat_lit(4), pr.add(t, B.nat_lit(1))),
                            pr.mul(B.nat_lit(4), B.succ(t)),
                            pr.sym(B.nat(), pr.mul(B.nat_lit(4), pr.add(t, B.nat_lit(1))), pr.add(pr.mul(B.nat_lit(4), t), B.nat_lit(4)), B.app(B.const(pr.nat_mul_distrib_l), B.nat_lit(4), t, B.nat_lit(1))),
                            pr.cong(
                                B.nat(),
                                B.nat(),
                                B.lam("x", B.nat(), lambda x: pr.mul(B.nat_lit(4), x)),
                                pr.add(t, B.nat_lit(1)),
                                B.succ(t),
                                pr.trans(
                                    B.nat(),
                                    pr.add(t, B.nat_lit(1)),
                                    B.succ(pr.add(t, B.zero())),
                                    B.succ(t),
                                    B.app(B.const(pr.nat_add_succ_r), t, B.zero()),
                                    pr.cong(B.nat(), B.nat(), B.lam("z", B.nat(), lambda z: B.succ(z)), pr.add(t, B.zero()), t, B.app(B.const(pr.nat_add_zero_r), t)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        def _s2_inv(k: Expr) -> Expr:
            q = B.app(B.const(sqrt2_q), k)
            rhs = pr.mul(B.nat_lit(2), B.app(B.const(self.pow4), k))
            return L.and_f(self.nle(pr.mul(q, q), rhs), self.nle(B.succ(rhs), pr.mul(B.succ(q), B.succ(q))))

        s2_step_lemma = sb.add_import_def(
            B.pis(
                [("m", B.nat()), ("q", B.nat())],
                lambda m, q: (
                    lambda rhs, rhs_n, q_n: B.arrow(
                        L.and_f(self.nle(pr.mul(q, q), rhs), self.nle(B.succ(rhs), pr.mul(B.succ(q), B.succ(q)))),
                        L.and_f(self.nle(pr.mul(q_n, q_n), rhs_n), self.nle(B.succ(rhs_n), pr.mul(B.succ(q_n), B.succ(q_n)))),
                    )
                )(
                    pr.mul(B.nat_lit(2), B.app(B.const(self.pow4), m)),
                    pr.mul(B.nat_lit(2), B.app(B.const(self.pow4), B.succ(m))),
                    L.bool_if(B.nat(), self.dbl(q), B.succ(self.dbl(q)), B.app(B.const(sqrt2_test), m, q)),
                ),
            ),
            B.lams(
                [("m", B.nat()), ("q", B.nat())],
                lambda m, q: (
                    lambda p4m, rhs, rhs_n, cand, test_b: B.lam(
                        "ih",
                        L.and_f(self.nle(pr.mul(q, q), rhs), self.nle(B.succ(rhs), pr.mul(B.succ(q), B.succ(q)))),
                        lambda ih: pr.bool_cases_eq(
                            test_b,
                            (
                                lambda q_n: L.and_f(self.nle(pr.mul(q_n, q_n), rhs_n), self.nle(B.succ(rhs_n), pr.mul(B.succ(q_n), B.succ(q_n))))
                            )(L.bool_if(B.nat(), self.dbl(q), cand, test_b)),
                            # test_b == false: q_n = dbl q
                            lambda hf: pr.transport(
                                B.bool_t(),
                                B.lam(
                                    "bv",
                                    B.bool_t(),
                                    lambda bv: (
                                        lambda q_n: L.and_f(self.nle(pr.mul(q_n, q_n), rhs_n), self.nle(B.succ(rhs_n), pr.mul(B.succ(q_n), B.succ(q_n))))
                                    )(L.bool_if(B.nat(), self.dbl(q), cand, bv)),
                                ),
                                B.false_v(),
                                test_b,
                                pr.sym(B.bool_t(), test_b, B.false_v(), hf),
                                L.pair_f(
                                    self.nle(pr.mul(self.dbl(q), self.dbl(q)), rhs_n),
                                    self.nle(B.succ(rhs_n), pr.mul(cand, cand)),
                                    # (2q)^2 = 4*q^2 <= 4*(2*4^m) = 2*4^{m+1}
                                    pr.transport(
                                        B.nat(),
                                        B.lam("l", B.nat(), lambda l: self.nle(l, rhs_n)),
                                        pr.mul(B.nat_lit(4), pr.mul(q, q)),
                                        pr.mul(self.dbl(q), self.dbl(q)),
                                        pr.sym(B.nat(), pr.mul(self.dbl(q), self.dbl(q)), pr.mul(B.nat_lit(4), pr.mul(q, q)), B.app(B.const(self.sq_dbl), q)),
                                        pr.transport(
                                            B.nat(),
                                            B.lam("r", B.nat(), lambda r: self.nle(pr.mul(B.nat_lit(4), pr.mul(q, q)), r)),
                                            pr.mul(B.nat_lit(4), rhs),
                                            rhs_n,
                                            B.app(B.const(mul4_mul2), p4m),
                                            B.app(B.const(self.le_mul_l), B.nat_lit(4), pr.mul(q, q), rhs, B.fst(ih)),
                                        ),
                                    ),
                                    # succ(rhs_n) <= cand^2 from nat_le_bool_false
                                    B.app(B.const(self.nat_le_bool_false), pr.mul(cand, cand), rhs_n, hf),
                                ),
                            ),
                            # test_b == true: q_n = cand = succ (dbl q)
                            lambda ht: pr.transport(
                                B.bool_t(),
                                B.lam(
                                    "bv",
                                    B.bool_t(),
                                    lambda bv: (
                                        lambda q_n: L.and_f(self.nle(pr.mul(q_n, q_n), rhs_n), self.nle(B.succ(rhs_n), pr.mul(B.succ(q_n), B.succ(q_n))))
                                    )(L.bool_if(B.nat(), self.dbl(q), cand, bv)),
                                ),
                                B.true_v(),
                                test_b,
                                pr.sym(B.bool_t(), test_b, B.true_v(), ht),
                                L.pair_f(
                                    self.nle(pr.mul(cand, cand), rhs_n),
                                    self.nle(B.succ(rhs_n), pr.mul(B.succ(cand), B.succ(cand))),
                                    # cand^2 <= rhs_n from nat_le_bool_true
                                    B.app(B.const(self.nat_le_bool_true), pr.mul(cand, cand), rhs_n, ht),
                                    # succ(rhs_n) = succ(4*rhs) <= 4*succ(rhs) <= 4*(q+1)^2 = (2q+2)^2
                                    pr.transport(
                                        B.nat(),
                                        B.lam("r", B.nat(), lambda r: self.nle(B.succ(rhs_n), r)),
                                        pr.mul(B.nat_lit(4), pr.mul(B.succ(q), B.succ(q))),
                                        pr.mul(B.succ(cand), B.succ(cand)),
                                        pr.sym(B.nat(), pr.mul(B.succ(cand), B.succ(cand)), pr.mul(B.nat_lit(4), pr.mul(B.succ(q), B.succ(q))), B.app(B.const(self.sq_dbl_succ), q)),
                                        B.app(
                                            B.const(pr.le_trans),
                                            B.succ(rhs_n),
                                            pr.mul(B.nat_lit(4), B.succ(rhs)),
                                            pr.mul(B.nat_lit(4), pr.mul(B.succ(q), B.succ(q))),
                                            pr.transport(
                                                B.nat(),
                                                B.lam("t", B.nat(), lambda t: self.nle(B.succ(t), pr.mul(B.nat_lit(4), B.succ(rhs)))),
                                                pr.mul(B.nat_lit(4), rhs),
                                                rhs_n,
                                                B.app(B.const(mul4_mul2), p4m),
                                                B.app(B.const(succ_mul4_le), rhs),
                                            ),
                                            B.app(B.const(self.le_mul_l), B.nat_lit(4), B.succ(rhs), pr.mul(B.succ(q), B.succ(q)), B.snd(ih)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    )
                )(
                    B.app(B.const(self.pow4), m),
                    pr.mul(B.nat_lit(2), B.app(B.const(self.pow4), m)),
                    pr.mul(B.nat_lit(2), B.app(B.const(self.pow4), B.succ(m))),
                    B.succ(self.dbl(q)),
                    B.app(B.const(sqrt2_test), m, q),
                ),
            ),
        )
        s2_inv_pf = B.lam(
            "k",
            B.nat(),
            lambda k: B.nat_rec(
                B.lam("m", B.nat(), _s2_inv),
                L.pair_f(
                    self.nle(B.nat_lit(1), B.nat_lit(2)),
                    self.nle(B.nat_lit(3), B.nat_lit(4)),
                    self.le_pair(B.nat_lit(1), B.nat_lit(2), B.nat_lit(1), B.refl_f(B.nat(), B.nat_lit(2))),
                    self.le_pair(B.nat_lit(3), B.nat_lit(4), B.nat_lit(1), B.refl_f(B.nat(), B.nat_lit(4))),
                ),
                B.lam(
                    "m",
                    B.nat(),
                    lambda m: B.lam(
                        "ih",
                        _s2_inv(m),
                        lambda ih: B.app(B.const(s2_step_lemma), m, B.app(B.const(sqrt2_q), m), ih),
                    ),
                ),
                k,
            ),
        )
        sb.add_thm(B.pi("k", B.nat(), _s2_inv), s2_inv_pf, name="realim_sqrt2_exact_inv")


def encode_realim_witness_slice(L_val: int, witness_id: int, ball: DC.DBall) -> Tuple[int, ...]:
    """Encode frozen `REALIM31` `WordSlice` `[MAGIC_REALIM, L, witness_id, ball[0..L+1]]`."""
    return (DC.MAGIC_REALIM, L_val, witness_id) + DC.pack_dball(ball)


def build_anti_vac_cont_1_slab(out_dir: Path) -> Dict[str, Any]:
    """Build `ANTI-VAC-CONT-1` `.slab` (`0`, `-1`, `1/3`, `sqrt(2)` `RealIM` + `DBall<L>` witnesses)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    sb = B.SlabBuilder()
    pr = L.ModAPrelude(sb)
    defs = RealIMModuleADefs(sb, pr)
    defs.add_all_witness_theorems()

    # Also embed concrete `DBall<L>` witnesses across ALL L in {1, 2, 4, 8} for `0, -1, 1/3, sqrt(2)`
    # and export raw JSON sidecar for clean-room `WORD_SLICE_LIT` byte-exact re-decoding!
    witness_records: List[Dict[str, Any]] = []
    for L_val in DC.VALID_LS:
        balls = [
            (0, "0", DC.dball_from_int(L_val, 0)),
            (1, "-1", DC.dball_from_int(L_val, -1)),
            (2, "1/3", DC.dball_from_rat(L_val, 1, 3)),
            (3, "sqrt(2)", DC.dball_sqrt(DC.dball_from_int(L_val, 2))),
        ]
        for wid, label, ball in balls:
            sl = encode_realim_witness_slice(L_val, wid, ball)
            ws_e = B.word_slice_lit(sl)
            sb.add_thm(
                B.idf(B.w64(), B.slice_get(ws_e, B.w64_lit(0)), B.w64_lit(DC.MAGIC_REALIM)),
                B.refl_f(B.w64(), B.w64_lit(DC.MAGIC_REALIM)),
                name=f"realim_dball_L{L_val}_w{wid}",
            )
            witness_records.append(
                {
                    "L": L_val,
                    "witness_id": wid,
                    "label": label,
                    "words": list(DC.pack_dball(ball)),
                    "slice_words": list(sl),
                }
            )

    built = sb.build()
    slab_path = out_dir.joinpath("anti_vac_cont_1_realim.slab")
    slab_path.write_bytes(built.slab_bytes)
    raw_path = out_dir.joinpath("anti_vac_cont_1_realim_raw.json")
    raw_path.write_text(json.dumps({"magic": DC.MAGIC_REALIM, "witnesses": witness_records}, indent=2) + "\n", encoding="utf-8")
    return {
        "id": "ANTI-VAC-CONT-1",
        "slab_path": str(slab_path),
        "raw_path": str(raw_path),
        "merkle_root": built.content_merkle_root.hex(),
        "units": len(built.items),
        "imports": len(built.imports),
        "zone_a_len": built.zone_a_len,
        "witness_count": len(witness_records),
    }


def _self_test() -> int:
    with tempfile.TemporaryDirectory(prefix="realim_test_") as td:
        info = build_anti_vac_cont_1_slab(Path(td))
        sp = info["slab_path"]
        nonce = os.urandom(16).hex()
        ra = subprocess.run([str(C99_BIN), "verify", sp, "--nonce", nonce], capture_output=True, text=True, check=False)
        rb = subprocess.run([str(RUST_BIN), "verify", sp, "--nonce", nonce], capture_output=True, text=True, check=False)
        assert ra.returncode == 0, f"C99 failed: {ra.stdout} {ra.stderr}"
        assert rb.returncode == 0, f"Rust failed: {rb.stdout} {rb.stderr}"
        assert ra.stdout.strip() == rb.stdout.strip(), f"Parity mismatch: {ra.stdout!r} vs {rb.stdout!r}"
        print(f"realim_witnesses self-test PASS: {ra.stdout.strip()} (items={info['units']}, zone_a={info['zone_a_len']}B)")
    return 0


if __name__ == "__main__":
    raise SystemExit(_self_test())
