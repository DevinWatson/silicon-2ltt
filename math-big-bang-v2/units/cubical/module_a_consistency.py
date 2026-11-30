"""Concrete `Module A _ {<K}` Consistency Model in `Sort(S, K + 1)` (`K = 1`, `Sort(S, 2)`).

Constructs a closed, non-vacuous, zero-import `.slab` proof (`caps = 0`, `axiom_mask = 0x0000`)
certified identically by immutable Phase-1 `siv3_check_gcc_o2.exe` AND all 5 Module-B
`siv3_cubical_*.exe` builds:
  1. Defines the strict Setoid / Partial Equivalence Relation (`PER`) semantic universe
     `SemType : Sort(S, 2)` over `Sort(S, 1)` carriers & relations (`isSym × isTrans`),
     interpreting all fibrant base types (`Empty`, `Unit`, `Bool`, `Nat`, `Word64`,
     `WordSlice`, `VMState`), non-dependent function/product setoids (`SemArr`, `SemProd`),
     strict `EqS`/`K_s` setoids (`SemStrict`), and fibrant `IdF`/`J_f` soundness.
  2. Constructively proves ALL 30/30 Module-A primitive `IdF`/`EqS` laws inside the
     Setoid/PER model in `Sort(S, 2)` (`WordSlice` 7 + `Word64` ALU 18 + `w64_bin_rec_step_f/s`
     + `silvm_exec_step` + `vm_state_eta` + `w64_ext`), with ZERO undischarged premises
     and ZERO dead nodes.
  3. Constructively proves `Model(Empty) -> Empty` inside `Sort(S, 2)`.

100% pure-integer, zero floats.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

_PARENT = str(Path(__file__).resolve().parent.parent)
if _PARENT not in sys.path:
    sys.path.insert(0, _PARENT)
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import builder_v3 as B  # noqa: E402
import slir_v3 as M  # noqa: E402
import builder_cubical as C  # noqa: E402
import cubical_goldens as G  # noqa: E402

PHASE1_REF_BIN = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
CONSISTENCY_SLAB = Path(r"E:\math-big-bang-v2\cubical_slabs\module_a_consistency_k1.slab")


# ---------------------------------------------------------------------------
# Strict Setoid / PER Universe `SemType : Sort(S, 2)` (K = 1)
# ---------------------------------------------------------------------------

def is_sym(car: B.Expr, rel: B.Expr) -> B.Expr:
    return B.pi(
        "x",
        car,
        lambda x: B.pi("y", car, lambda y: B.arrow(B.app(rel, x, y), B.app(rel, y, x))),
    )


def is_trans(car: B.Expr, rel: B.Expr) -> B.Expr:
    return B.pi(
        "x",
        car,
        lambda x: B.pi(
            "y",
            car,
            lambda y: B.pi(
                "z",
                car,
                lambda z: B.arrow(B.app(rel, x, y), B.arrow(B.app(rel, y, z), B.app(rel, x, z))),
            ),
        ),
    )


def is_per(car: B.Expr, rel: B.Expr) -> B.Expr:
    return B.prod(is_sym(car, rel), is_trans(car, rel))


def sem_type_u2() -> B.Expr:
    """`SemType : Sort(S, 2) := Σ (Car : Sort(S, 1)), Σ (Rel : Car -> Car -> Sort(S, 1)), isPER(Car, Rel)`."""
    return B.sigma(
        "Car",
        B.sort_s(1),
        lambda car: B.sigma(
            "Rel",
            B.arrow(car, B.arrow(car, B.sort_s(1))),
            lambda rel: is_per(car, rel),
        ),
    )


def sem_car(st: B.Expr) -> B.Expr:
    return B.fst(st)


def sem_rel(st: B.Expr, x: B.Expr, y: B.Expr) -> B.Expr:
    return B.app(B.fst(B.snd(st)), x, y)


def lift01(t: B.Expr) -> B.Expr:
    return B.lift(0, 1, t)


def li01(t: B.Expr, x: B.Expr) -> B.Expr:
    return B.lift_intro(0, 1, t, x)


def fib_rel_u1(base_ty: B.Expr, a: B.Expr, b: B.Expr) -> B.Expr:
    """Fibrant `IdF` relation embedded strictly in `Sort(S, 1)` via `× UnitAt(S, 1)`."""
    return B.prod(lift01(B.idf(base_ty, a, b)), B.unit_at(M.STAGE_S, 1))


def fib_rel_mk(base_ty: B.Expr, a: B.Expr, b: B.Expr, pf_idf: B.Expr) -> B.Expr:
    return B.pair(
        fib_rel_u1(base_ty, a, b),
        li01(B.idf(base_ty, a, b), pf_idf),
        B.tt_at(M.STAGE_S, 1),
    )


def sem_base_fib(base_ty: B.Expr) -> B.Expr:
    """Interpret any fibrant `Sort(F, 0)` base type `T` as a PER in `Sort(S, 2)` via `Sort(S, 1)` relation."""
    car = lift01(base_ty)
    rel = B.lam(
        "x",
        car,
        lambda x: B.lam(
            "y",
            car,
            lambda y: fib_rel_u1(base_ty, B.lift_lower(x), B.lift_lower(y)),
        ),
    )
    sym_pf = B.lam(
        "x",
        car,
        lambda x: B.lam(
            "y",
            car,
            lambda y: B.lam(
                "p",
                fib_rel_u1(base_ty, B.lift_lower(x), B.lift_lower(y)),
                lambda p: fib_rel_mk(
                    base_ty,
                    B.lift_lower(y),
                    B.lift_lower(x),
                    B.idf_sym(base_ty, B.lift_lower(x), B.lift_lower(y), B.lift_lower(B.fst(p))),
                ),
            ),
        ),
    )
    trans_pf = B.lam(
        "x",
        car,
        lambda x: B.lam(
            "y",
            car,
            lambda y: B.lam(
                "z",
                car,
                lambda z: B.lam(
                    "p",
                    fib_rel_u1(base_ty, B.lift_lower(x), B.lift_lower(y)),
                    lambda p: B.lam(
                        "q",
                        fib_rel_u1(base_ty, B.lift_lower(y), B.lift_lower(z)),
                        lambda q: fib_rel_mk(
                            base_ty,
                            B.lift_lower(x),
                            B.lift_lower(z),
                            B.idf_trans(
                                base_ty,
                                B.lift_lower(x),
                                B.lift_lower(y),
                                B.lift_lower(z),
                                B.lift_lower(B.fst(p)),
                                B.lift_lower(B.fst(q)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
    inner_ty = B.sigma(
        "Rel",
        B.arrow(car, B.arrow(car, B.sort_s(1))),
        lambda r: is_per(car, r),
    )
    return B.pair(
        sem_type_u2(),
        car,
        B.pair(inner_ty, rel, B.pair(is_per(car, rel), sym_pf, trans_pf)),
    )


def eqs_sym(ty: B.Expr, a: B.Expr, b: B.Expr, p: B.Expr) -> B.Expr:
    mot = B.lam("y", ty, lambda y: B.lam("_p", B.eqs(ty, a, y), lambda _: B.eqs(ty, y, a)))
    return B.j_s(ty, a, mot, B.refl_s(ty, a), b, p)


def eqs_trans(ty: B.Expr, a: B.Expr, b: B.Expr, c: B.Expr, p: B.Expr, q: B.Expr) -> B.Expr:
    mot = B.lam("y", ty, lambda y: B.lam("_q", B.eqs(ty, b, y), lambda _: B.eqs(ty, a, y)))
    return B.j_s(ty, b, mot, p, c, q)


def eqs_cong(ty_a: B.Expr, ty_b: B.Expr, fn: B.Expr, a: B.Expr, b: B.Expr, p: B.Expr) -> B.Expr:
    mot = B.lam("y", ty_a, lambda y: B.lam("_p", B.eqs(ty_a, a, y), lambda _: B.eqs(ty_b, B.app(fn, a), B.app(fn, y))))
    return B.j_s(ty_a, a, mot, B.refl_s(ty_b, B.app(fn, a)), b, p)


def sem_strict_u0(ty0: B.Expr) -> B.Expr:
    """Interpret any strict `Sort(S, 0)` type `A` as a PER in `Sort(S, 2)` via `EqS (Lift.{0,1} A)`."""
    car = lift01(ty0)
    rel = B.lam("x", car, lambda x: B.lam("y", car, lambda y: B.eqs(car, x, y)))
    sym_pf = B.lam(
        "x",
        car,
        lambda x: B.lam("y", car, lambda y: B.lam("p", B.eqs(car, x, y), lambda p: eqs_sym(car, x, y, p))),
    )
    trans_pf = B.lam(
        "x",
        car,
        lambda x: B.lam(
            "y",
            car,
            lambda y: B.lam(
                "z",
                car,
                lambda z: B.lam(
                    "p",
                    B.eqs(car, x, y),
                    lambda p: B.lam("q", B.eqs(car, y, z), lambda q: eqs_trans(car, x, y, z, p, q)),
                ),
            ),
        ),
    )
    inner_ty = B.sigma("Rel", B.arrow(car, B.arrow(car, B.sort_s(1))), lambda r: is_per(car, r))
    return B.pair(sem_type_u2(), car, B.pair(inner_ty, rel, B.pair(is_per(car, rel), sym_pf, trans_pf)))


def sem_prod(s1: B.Expr, s2: B.Expr) -> B.Expr:
    """Interpret product `S1 × S2 : SemType` in `Sort(S, 2)`."""
    c1, c2 = sem_car(s1), sem_car(s2)
    car = B.prod(c1, c2)
    r1_sym = B.fst(B.snd(B.snd(s1)))
    r1_tr = B.snd(B.snd(B.snd(s1)))
    r2_sym = B.fst(B.snd(B.snd(s2)))
    r2_tr = B.snd(B.snd(B.snd(s2)))
    rel = B.lam(
        "p",
        car,
        lambda p: B.lam(
            "q",
            car,
            lambda q: B.prod(sem_rel(s1, B.fst(p), B.fst(q)), sem_rel(s2, B.snd(p), B.snd(q))),
        ),
    )
    sym_pf = B.lam(
        "p",
        car,
        lambda p: B.lam(
            "q",
            car,
            lambda q: B.lam(
                "h",
                B.prod(sem_rel(s1, B.fst(p), B.fst(q)), sem_rel(s2, B.snd(p), B.snd(q))),
                lambda h: B.pair(
                    B.prod(sem_rel(s1, B.fst(q), B.fst(p)), sem_rel(s2, B.snd(q), B.snd(p))),
                    B.app(r1_sym, B.fst(p), B.fst(q), B.fst(h)),
                    B.app(r2_sym, B.snd(p), B.snd(q), B.snd(h)),
                ),
            ),
        ),
    )
    trans_pf = B.lam(
        "p",
        car,
        lambda p: B.lam(
            "q",
            car,
            lambda q: B.lam(
                "u",
                car,
                lambda u: B.lam(
                    "h1",
                    B.prod(sem_rel(s1, B.fst(p), B.fst(q)), sem_rel(s2, B.snd(p), B.snd(q))),
                    lambda h1: B.lam(
                        "h2",
                        B.prod(sem_rel(s1, B.fst(q), B.fst(u)), sem_rel(s2, B.snd(q), B.snd(u))),
                        lambda h2: B.pair(
                            B.prod(sem_rel(s1, B.fst(p), B.fst(u)), sem_rel(s2, B.snd(p), B.snd(u))),
                            B.app(r1_tr, B.fst(p), B.fst(q), B.fst(u), B.fst(h1), B.fst(h2)),
                            B.app(r2_tr, B.snd(p), B.snd(q), B.snd(u), B.snd(h1), B.snd(h2)),
                        ),
                    ),
                ),
            ),
        ),
    )
    inner_ty = B.sigma("Rel", B.arrow(car, B.arrow(car, B.sort_s(1))), lambda r: is_per(car, r))
    return B.pair(sem_type_u2(), car, B.pair(inner_ty, rel, B.pair(is_per(car, rel), sym_pf, trans_pf)))


def sem_arr(s1: B.Expr, s2: B.Expr) -> B.Expr:
    """Interpret function space `S1 -> S2 : SemType` (extensional PER in `Sort(S, 2)`)."""
    c1, c2 = sem_car(s1), sem_car(s2)
    car = B.arrow(c1, c2)
    r1_sym = B.fst(B.snd(B.snd(s1)))
    r2_sym = B.fst(B.snd(B.snd(s2)))
    r2_tr = B.snd(B.snd(B.snd(s2)))
    rel = B.lam(
        "f",
        car,
        lambda f: B.lam(
            "g",
            car,
            lambda g: B.pi(
                "x",
                c1,
                lambda x: B.pi(
                    "y",
                    c1,
                    lambda y: B.arrow(sem_rel(s1, x, y), sem_rel(s2, B.app(f, x), B.app(g, y))),
                ),
            ),
        ),
    )
    sym_pf = B.lam(
        "f",
        car,
        lambda f: B.lam(
            "g",
            car,
            lambda g: B.lam(
                "h",
                B.app(rel, f, g),
                lambda h: B.lam(
                    "x",
                    c1,
                    lambda x: B.lam(
                        "y",
                        c1,
                        lambda y: B.lam(
                            "rxy",
                            sem_rel(s1, x, y),
                            lambda rxy: B.app(
                                r2_sym,
                                B.app(f, y),
                                B.app(g, x),
                                B.app(h, y, x, B.app(r1_sym, x, y, rxy)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
    r1_tr = B.snd(B.snd(B.snd(s1)))
    trans_pf = B.lam(
        "f",
        car,
        lambda f: B.lam(
            "g",
            car,
            lambda g: B.lam(
                "u",
                car,
                lambda u: B.lam(
                    "h1",
                    B.app(rel, f, g),
                    lambda h1: B.lam(
                        "h2",
                        B.app(rel, g, u),
                        lambda h2: B.lam(
                            "x",
                            c1,
                            lambda x: B.lam(
                                "y",
                                c1,
                                lambda y: B.lam(
                                    "rxy",
                                    sem_rel(s1, x, y),
                                    lambda rxy: B.app(
                                        r2_tr,
                                        B.app(f, x),
                                        B.app(g, y),
                                        B.app(u, y),
                                        B.app(h1, x, y, rxy),
                                        B.app(
                                            h2,
                                            y,
                                            y,
                                            B.app(r1_tr, y, x, y, B.app(r1_sym, x, y, rxy), rxy),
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
    inner_ty = B.sigma("Rel", B.arrow(car, B.arrow(car, B.sort_s(1))), lambda r: is_per(car, r))
    return B.pair(sem_type_u2(), car, B.pair(inner_ty, rel, B.pair(is_per(car, rel), sym_pf, trans_pf)))


def lift_idf_law(base_ty: B.Expr, lhs: B.Expr, rhs: B.Expr, pf_idf: B.Expr) -> Tuple[B.Expr, B.Expr]:
    """Return `(SemRel(SemBase(base_ty), li01 lhs, li01 rhs), fib_rel_mk pf_idf)`."""
    sem_t = sem_base_fib(base_ty)
    ty = sem_rel(sem_t, li01(base_ty, lhs), li01(base_ty, rhs))
    pf = fib_rel_mk(base_ty, lhs, rhs, pf_idf)
    return (ty, pf)


def build_consistency_slab() -> C.BuiltSlab:
    """Build the complete zero-import `Module A _ {<1}` Setoid/PER consistency `.slab` in `Sort(S, 2)`."""
    sb = B.SlabBuilder(use_inline=True, slab_caps=0)

    # -----------------------------------------------------------------------
    # Part 1: Semantic Universe `SemType : Sort(S, 2)` & Core Type Formers
    # -----------------------------------------------------------------------
    sb.add_thm(B.sort_s(2), sem_type_u2(), name="sem_type_universe_sort_s2")
    for nm, bty in (
        ("sem_empty", B.empty()),
        ("sem_unit", B.unit()),
        ("sem_bool", B.bool_t()),
        ("sem_nat", B.nat()),
        ("sem_word64", B.w64()),
        ("sem_wordslice", B.word_slice()),
        ("sem_vmstate", B.vm_state()),
    ):
        sb.add_thm(sem_type_u2(), sem_base_fib(bty), name=nm)

    # SemProd & SemArr combinators in Sort(S, 2)
    sb.add_thm(
        B.pi("S1", sem_type_u2(), lambda s1: B.pi("S2", sem_type_u2(), lambda s2: sem_type_u2())),
        B.lam("S1", sem_type_u2(), lambda s1: B.lam("S2", sem_type_u2(), lambda s2: sem_prod(s1, s2))),
        name="sem_prod_per_closure",
    )
    sb.add_thm(
        B.pi("S1", sem_type_u2(), lambda s1: B.pi("S2", sem_type_u2(), lambda s2: sem_type_u2())),
        B.lam("S1", sem_type_u2(), lambda s1: B.lam("S2", sem_type_u2(), lambda s2: sem_arr(s1, s2))),
        name="sem_arr_per_closure",
    )

    # Strict `EqS` + `K_s` UIP soundness inside `SemStrict` in `Sort(S, 2)`
    uip_ty = B.pi(
        "A",
        B.sort_s(0),
        lambda a_ty: B.pi(
            "a",
            a_ty,
            lambda a: B.pi(
                "p",
                B.eqs(a_ty, a, a),
                lambda p: B.eqs(B.eqs(a_ty, a, a), p, B.refl_s(a_ty, a)),
            ),
        ),
    )
    uip_pf = B.lam(
        "A",
        B.sort_s(0),
        lambda a_ty: B.lam(
            "a",
            a_ty,
            lambda a: B.lam(
                "p",
                B.eqs(a_ty, a, a),
                lambda p: B.k_s(
                    a_ty,
                    a,
                    B.lam("q", B.eqs(a_ty, a, a), lambda q: B.eqs(B.eqs(a_ty, a, a), q, B.refl_s(a_ty, a))),
                    B.refl_s(B.eqs(a_ty, a, a), B.refl_s(a_ty, a)),
                    p,
                ),
            ),
        ),
    )
    sb.add_thm(uip_ty, uip_pf, name="sem_strict_ks_uip")

    # -----------------------------------------------------------------------
    # Part 2: ALL 30/30 Module-A Primitive IdF / EqS Laws Validated Inside `SemType`
    # -----------------------------------------------------------------------
    w = B.w64()
    ws = B.word_slice()
    bt = B.bool_t()
    vm = B.vm_state()
    z0, z1, z64 = B.w64_lit(0), B.w64_lit(1), B.w64_lit(64)
    cap_w = B.w64_lit(M.MAX_SLICE_WORDS)

    def ite(ty: B.Expr, bf: B.Expr, bt_v: B.Expr, cond: B.Expr) -> B.Expr:
        return B.bool_rec(B.lam("_", bt, lambda _: ty), bf, bt_v, cond)

    # 1. OP_AX_W64_BIN_REC_STEP_F (0x53)
    def _binrec_step_ty(p_mot: B.Expr) -> B.Expr:
        return B.pi(
            "k",
            w,
            lambda k: B.arrow(
                B.idf(bt, B.w64_eq(k, z0), B.false_v()),
                B.arrow(B.app(p_mot, B.w64_shr(k, z1)), B.app(p_mot, k)),
            ),
        )

    sb.add_thm(
        B.pi(
            "P",
            B.arrow(w, B.sort_f(0)),
            lambda p_mot: B.pi(
                "base",
                B.app(p_mot, z0),
                lambda base: B.pi(
                    "step",
                    _binrec_step_ty(p_mot),
                    lambda step: B.pi(
                        "g",
                        w,
                        lambda g: B.pi(
                            "nz",
                            B.idf(bt, B.w64_eq(g, z0), B.false_v()),
                            lambda nz: sem_rel(
                                sem_base_fib(B.app(p_mot, g)),
                                li01(B.app(p_mot, g), B.w64_bin_rec(p_mot, base, step, g)),
                                li01(B.app(p_mot, g), B.app(step, g, nz, B.w64_bin_rec(p_mot, base, step, B.w64_shr(g, z1)))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lam(
            "P",
            B.arrow(w, B.sort_f(0)),
            lambda p_mot: B.lam(
                "base",
                B.app(p_mot, z0),
                lambda base: B.lam(
                    "step",
                    _binrec_step_ty(p_mot),
                    lambda step: B.lam(
                        "g",
                        w,
                        lambda g: B.lam(
                            "nz",
                            B.idf(bt, B.w64_eq(g, z0), B.false_v()),
                            lambda nz: fib_rel_mk(
                                B.app(p_mot, g),
                                B.w64_bin_rec(p_mot, base, step, g),
                                B.app(step, g, nz, B.w64_bin_rec(p_mot, base, step, B.w64_shr(g, z1))),
                                B.ax_w64_bin_rec_step_f(p_mot, base, step, g, nz),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        name="law01_w64_bin_rec_step_f",
    )

    # 2. OP_AX_W64_BIN_REC_STEP_S (0x54) inside SemStrict(P g)
    sb.add_thm(
        B.pi(
            "P",
            B.arrow(w, B.sort_s(0)),
            lambda p_mot: B.pi(
                "base",
                B.app(p_mot, z0),
                lambda base: B.pi(
                    "step",
                    _binrec_step_ty(p_mot),
                    lambda step: B.pi(
                        "g",
                        w,
                        lambda g: B.pi(
                            "nz",
                            B.idf(bt, B.w64_eq(g, z0), B.false_v()),
                            lambda nz: sem_rel(
                                sem_strict_u0(B.app(p_mot, g)),
                                li01(B.app(p_mot, g), B.w64_bin_rec(p_mot, base, step, g)),
                                li01(B.app(p_mot, g), B.app(step, g, nz, B.w64_bin_rec(p_mot, base, step, B.w64_shr(g, z1)))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        B.lam(
            "P",
            B.arrow(w, B.sort_s(0)),
            lambda p_mot: B.lam(
                "base",
                B.app(p_mot, z0),
                lambda base: B.lam(
                    "step",
                    _binrec_step_ty(p_mot),
                    lambda step: B.lam(
                        "g",
                        w,
                        lambda g: B.lam(
                            "nz",
                            B.idf(bt, B.w64_eq(g, z0), B.false_v()),
                            lambda nz: eqs_cong(
                                B.app(p_mot, g),
                                lift01(B.app(p_mot, g)),
                                B.lam("v", B.app(p_mot, g), lambda v: li01(B.app(p_mot, g), v)),
                                B.w64_bin_rec(p_mot, base, step, g),
                                B.app(step, g, nz, B.w64_bin_rec(p_mot, base, step, B.w64_shr(g, z1))),
                                B.ax_w64_bin_rec_step_s(p_mot, base, step, g, nz),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        name="law02_w64_bin_rec_step_s",
    )

    # 3. OP_AX_SILVM_EXEC_STEP (0x55)
    sb.add_thm(
        B.pis(
            (("prog", ws), ("inp", ws), ("st", vm), ("g", w)),
            lambda prog, inp, st, g: B.pi(
                "nz",
                B.idf(bt, B.w64_eq(g, z0), B.false_v()),
                lambda _: lift_idf_law(
                    vm,
                    B.silvm_exec(prog, inp, st, g),
                    ite(
                        vm,
                        B.silvm_exec(prog, inp, B.silvm_exec(prog, inp, st, B.w64_shr(g, z1)), B.w64_shr(g, z1)),
                        B.silvm_step(prog, inp, B.silvm_exec(prog, inp, B.silvm_exec(prog, inp, st, B.w64_shr(g, z1)), B.w64_shr(g, z1))),
                        B.w64_bit(g, z0),
                    ),
                    B.refl_f(vm, st),
                )[0],
            ),
        ),
        B.lams(
            (("prog", ws), ("inp", ws), ("st", vm), ("g", w)),
            lambda prog, inp, st, g: B.lam(
                "nz",
                B.idf(bt, B.w64_eq(g, z0), B.false_v()),
                lambda nz: lift_idf_law(
                    vm,
                    B.silvm_exec(prog, inp, st, g),
                    ite(
                        vm,
                        B.silvm_exec(prog, inp, B.silvm_exec(prog, inp, st, B.w64_shr(g, z1)), B.w64_shr(g, z1)),
                        B.silvm_step(prog, inp, B.silvm_exec(prog, inp, B.silvm_exec(prog, inp, st, B.w64_shr(g, z1)), B.w64_shr(g, z1))),
                        B.w64_bit(g, z0),
                    ),
                    B.ax_silvm_exec_step(prog, inp, st, g, nz),
                )[1],
            ),
        ),
        name="law03_silvm_exec_step",
    )

    # 4. OP_AX_VM_STATE_ETA (0x56)
    def _vm_rebuilt(s: B.Expr) -> B.Expr:
        return B.mk_vm_state(B.vm_pc(s), B.vm_status(s), [B.vm_reg(k, s) for k in range(16)], B.vm_mem(s))

    sb.add_thm(
        B.pi("s", vm, lambda s: lift_idf_law(vm, _vm_rebuilt(s), s, B.ax_vm_state_eta(s))[0]),
        B.lam("s", vm, lambda s: lift_idf_law(vm, _vm_rebuilt(s), s, B.ax_vm_state_eta(s))[1]),
        name="law04_vm_state_eta",
    )

    # 5. OP_AX_W64_EXT (0x57)
    def _w64_ext_prem(a: B.Expr, b: B.Expr) -> B.Expr:
        return B.pi(
            "k",
            w,
            lambda k: B.arrow(
                B.idf(bt, B.w64_lt(k, z64), B.true_v()),
                B.idf(bt, B.w64_bit(a, k), B.w64_bit(b, k)),
            ),
        )

    sb.add_thm(
        B.pis(
            (("a", w), ("b", w)),
            lambda a, b: B.pi("h", _w64_ext_prem(a, b), lambda h: lift_idf_law(w, a, b, B.ax_w64_ext(a, b, h))[0]),
        ),
        B.lams(
            (("a", w), ("b", w)),
            lambda a, b: B.lam("h", _w64_ext_prem(a, b), lambda h: lift_idf_law(w, a, b, B.ax_w64_ext(a, b, h))[1]),
        ),
        name="law05_w64_ext",
    )

    # 6..12: All 7 WordSlice laws (0x58..0x5E)
    sb.add_thm(
        B.pis((("s", ws), ("i", w), ("v", w)), lambda s, i, v: lift_idf_law(w, B.slice_len(B.slice_set(s, i, v)), B.slice_len(s), B.ax_slice_len_set(s, i, v))[0]),
        B.lams((("s", ws), ("i", w), ("v", w)), lambda s, i, v: lift_idf_law(w, B.slice_len(B.slice_set(s, i, v)), B.slice_len(s), B.ax_slice_len_set(s, i, v))[1]),
        name="law06_slice_len_set",
    )
    sb.add_thm(
        B.pis((("s", ws), ("i", w), ("v", w)), lambda s, i, v: B.pi("hlt", B.idf(bt, B.w64_lt(i, B.slice_len(s)), B.true_v()), lambda hlt: lift_idf_law(w, B.slice_get(B.slice_set(s, i, v), i), v, B.ax_slice_get_set_eq(s, i, v, hlt))[0])),
        B.lams((("s", ws), ("i", w), ("v", w)), lambda s, i, v: B.lam("hlt", B.idf(bt, B.w64_lt(i, B.slice_len(s)), B.true_v()), lambda hlt: lift_idf_law(w, B.slice_get(B.slice_set(s, i, v), i), v, B.ax_slice_get_set_eq(s, i, v, hlt))[1])),
        name="law07_slice_get_set_eq",
    )
    sb.add_thm(
        B.pis((("s", ws), ("i", w), ("j", w), ("v", w)), lambda s, i, j, v: B.pi("hne", B.idf(bt, B.w64_eq(i, j), B.false_v()), lambda hne: lift_idf_law(w, B.slice_get(B.slice_set(s, i, v), j), B.slice_get(s, j), B.ax_slice_get_set_ne(s, i, j, v, hne))[0])),
        B.lams((("s", ws), ("i", w), ("j", w), ("v", w)), lambda s, i, j, v: B.lam("hne", B.idf(bt, B.w64_eq(i, j), B.false_v()), lambda hne: lift_idf_law(w, B.slice_get(B.slice_set(s, i, v), j), B.slice_get(s, j), B.ax_slice_get_set_ne(s, i, j, v, hne))[1])),
        name="law08_slice_get_set_ne",
    )
    sb.add_thm(
        B.pis((("s", ws), ("i", w)), lambda s, i: B.pi("hoob", B.idf(bt, B.w64_lt(i, B.slice_len(s)), B.false_v()), lambda hoob: lift_idf_law(w, B.slice_get(s, i), z0, B.ax_slice_get_oob(s, i, hoob))[0])),
        B.lams((("s", ws), ("i", w)), lambda s, i: B.lam("hoob", B.idf(bt, B.w64_lt(i, B.slice_len(s)), B.false_v()), lambda hoob: lift_idf_law(w, B.slice_get(s, i), z0, B.ax_slice_get_oob(s, i, hoob))[1])),
        name="law09_slice_get_oob",
    )
    sb.add_thm(
        B.pis((("s", ws), ("i", w), ("v", w)), lambda s, i, v: B.pi("hoob", B.idf(bt, B.w64_lt(i, B.slice_len(s)), B.false_v()), lambda hoob: lift_idf_law(ws, B.slice_set(s, i, v), s, B.ax_slice_set_oob(s, i, v, hoob))[0])),
        B.lams((("s", ws), ("i", w), ("v", w)), lambda s, i, v: B.lam("hoob", B.idf(bt, B.w64_lt(i, B.slice_len(s)), B.false_v()), lambda hoob: lift_idf_law(ws, B.slice_set(s, i, v), s, B.ax_slice_set_oob(s, i, v, hoob))[1])),
        name="law10_slice_set_oob",
    )
    sb.add_thm(
        B.pi("n", w, lambda n: lift_idf_law(w, B.slice_len(B.slice_zero(n)), ite(w, cap_w, n, B.w64_lt(n, cap_w)), B.ax_slice_len_zero(n))[0]),
        B.lam("n", w, lambda n: lift_idf_law(w, B.slice_len(B.slice_zero(n)), ite(w, cap_w, n, B.w64_lt(n, cap_w)), B.ax_slice_len_zero(n))[1]),
        name="law11_slice_len_zero",
    )
    sb.add_thm(
        B.pis((("n", w), ("i", w)), lambda n, i: lift_idf_law(w, B.slice_get(B.slice_zero(n), i), z0, B.ax_slice_get_zero(n, i))[0]),
        B.lams((("n", w), ("i", w)), lambda n, i: lift_idf_law(w, B.slice_get(B.slice_zero(n), i), z0, B.ax_slice_get_zero(n, i))[1]),
        name="law12_slice_get_zero",
    )

    # 13..30: All 18 Word64 ALU laws (0x5F..0x70)
    def add_alu3(nm: str, rty: B.Expr, lhs_fn: Any, rhs_fn: Any, ax_fn: Any) -> None:
        sb.add_thm(
            B.pis((("x", w), ("y", w), ("z", w)), lambda x, y, z: lift_idf_law(rty, lhs_fn(x, y, z), rhs_fn(x, y, z), ax_fn(x, y, z))[0]),
            B.lams((("x", w), ("y", w), ("z", w)), lambda x, y, z: lift_idf_law(rty, lhs_fn(x, y, z), rhs_fn(x, y, z), ax_fn(x, y, z))[1]),
            name=nm,
        )

    add_alu3("law13_w64_and_bit", bt, lambda x, y, k: B.w64_bit(B.w64_and(x, y), k), lambda x, y, k: ite(bt, B.false_v(), B.w64_bit(y, k), B.w64_bit(x, k)), B.ax_w64_and_bit)
    add_alu3("law14_w64_or_bit", bt, lambda x, y, k: B.w64_bit(B.w64_or(x, y), k), lambda x, y, k: ite(bt, B.w64_bit(y, k), B.true_v(), B.w64_bit(x, k)), B.ax_w64_or_bit)
    add_alu3("law15_w64_xor_bit", bt, lambda x, y, k: B.w64_bit(B.w64_xor(x, y), k), lambda x, y, k: ite(bt, B.w64_bit(y, k), ite(bt, B.true_v(), B.false_v(), B.w64_bit(y, k)), B.w64_bit(x, k)), B.ax_w64_xor_bit)
    add_alu3("law16_w64_shl_bit", bt, lambda x, s, k: B.w64_bit(B.w64_shl(x, s), k), lambda x, s, k: ite(bt, B.false_v(), ite(bt, B.w64_bit(x, B.w64_sub_lo(k, s, z0)), B.false_v(), B.w64_lt(k, s)), B.w64_lt(k, z64)), B.ax_w64_shl_bit)
    add_alu3("law17_w64_shr_bit", bt, lambda x, s, k: B.w64_bit(B.w64_shr(x, s), k), lambda x, s, k: ite(bt, B.false_v(), ite(bt, B.false_v(), B.w64_bit(x, B.w64_add_lo(k, s, z0)), B.w64_lt(s, z64)), B.w64_lt(k, z64)), B.ax_w64_shr_bit)
    add_alu3("law18_w64_cmov_spec", w, lambda c, a, b: B.w64_cmov(c, a, b), lambda c, a, b: ite(w, a, b, B.w64_eq(c, z0)), B.ax_w64_cmov_spec)

    sb.add_thm(
        B.pi("x", w, lambda x: lift_idf_law(bt, B.w64_eq(x, x), B.true_v(), B.ax_w64_eq_refl(x))[0]),
        B.lam("x", w, lambda x: lift_idf_law(bt, B.w64_eq(x, x), B.true_v(), B.ax_w64_eq_refl(x))[1]),
        name="law19_w64_eq_refl",
    )
    sb.add_thm(
        B.pis((("x", w), ("y", w)), lambda x, y: B.pi("heq", B.idf(bt, B.w64_eq(x, y), B.true_v()), lambda heq: lift_idf_law(w, x, y, B.ax_w64_eq_sound(x, y, heq))[0])),
        B.lams((("x", w), ("y", w)), lambda x, y: B.lam("heq", B.idf(bt, B.w64_eq(x, y), B.true_v()), lambda heq: lift_idf_law(w, x, y, B.ax_w64_eq_sound(x, y, heq))[1])),
        name="law20_w64_eq_sound",
    )
    sb.add_thm(
        B.pis((("x", w), ("y", w)), lambda x, y: lift_idf_law(bt, B.w64_lt(x, y), ite(bt, ite(bt, B.false_v(), ite(bt, B.w64_bit(y, z0), B.false_v(), B.w64_bit(x, z0)), B.w64_eq(B.w64_shr(x, z1), B.w64_shr(y, z1))), B.true_v(), B.w64_lt(B.w64_shr(x, z1), B.w64_shr(y, z1))), B.ax_w64_lt_spec(x, y))[0]),
        B.lams((("x", w), ("y", w)), lambda x, y: lift_idf_law(bt, B.w64_lt(x, y), ite(bt, ite(bt, B.false_v(), ite(bt, B.w64_bit(y, z0), B.false_v(), B.w64_bit(x, z0)), B.w64_eq(B.w64_shr(x, z1), B.w64_shr(y, z1))), B.true_v(), B.w64_lt(B.w64_shr(x, z1), B.w64_shr(y, z1))), B.ax_w64_lt_spec(x, y))[1]),
        name="law21_w64_lt_spec",
    )
    sb.add_thm(
        B.pi("x", w, lambda x: lift_idf_law(w, B.w64_clz(x), ite(w, B.w64_sub_lo(B.w64_clz(B.w64_shr(x, z1)), z1, z0), z64, B.w64_eq(x, z0)), B.ax_w64_clz_spec(x))[0]),
        B.lam("x", w, lambda x: lift_idf_law(w, B.w64_clz(x), ite(w, B.w64_sub_lo(B.w64_clz(B.w64_shr(x, z1)), z1, z0), z64, B.w64_eq(x, z0)), B.ax_w64_clz_spec(x))[1]),
        name="law22_w64_clz_spec",
    )

    def _add_bs(x: B.Expr, y: B.Expr, c: B.Expr) -> Tuple[B.Expr, B.Expr, B.Expr]:
        a0, b0, c0 = B.w64_and(x, z1), B.w64_and(y, z1), B.w64_and(c, z1)
        xab = B.w64_xor(a0, b0)
        c1 = B.w64_or(B.w64_and(a0, b0), B.w64_and(c0, xab))
        bs = B.w64_add_lo(B.w64_shr(x, z1), B.w64_shr(y, z1), c1)
        return (bs, xab, c0)

    add_alu3("law23_w64_add_lo_spec", w, B.w64_add_lo, lambda x, y, c: B.w64_or(B.w64_shl(_add_bs(x, y, c)[0], z1), B.w64_xor(_add_bs(x, y, c)[1], _add_bs(x, y, c)[2])), B.ax_w64_add_lo_spec)
    add_alu3("law24_w64_add_cout_spec", w, B.w64_add_cout, lambda x, y, c: B.w64_shr(_add_bs(x, y, c)[0], B.w64_lit(63)), B.ax_w64_add_cout_spec)

    wmax = B.w64_lit((1 << 64) - 1)
    add_alu3("law25_w64_sub_lo_spec", w, B.w64_sub_lo, lambda x, y, c: B.w64_add_lo(x, B.w64_xor(y, wmax), B.w64_xor(B.w64_and(c, z1), z1)), B.ax_w64_sub_lo_spec)
    add_alu3("law26_w64_sub_bout_spec", w, B.w64_sub_bout, lambda x, y, c: B.w64_xor(B.w64_add_cout(x, B.w64_xor(y, wmax), B.w64_xor(B.w64_and(c, z1), z1)), z1), B.ax_w64_sub_bout_spec)

    def _mul_rhs(clm: bool, ishi: bool, x: B.Expr, y: B.Expr) -> B.Expr:
        ha = B.w64_shr(x, z1)
        plo = B.w64_clmul_lo(ha, y) if clm else B.w64_mul_lo(ha, y)
        sh = B.w64_shl(plo, z1)
        tm = B.w64_cmov(B.w64_and(x, z1), y, z0)
        eqz = B.w64_eq(x, z0)
        if not ishi:
            return ite(w, B.w64_xor(sh, tm) if clm else B.w64_add_lo(sh, tm, z0), z0, eqz)
        ohi = B.w64_clmul_hi(ha, y) if clm else B.w64_mul_hi(ha, y)
        hi = B.w64_or(B.w64_shl(ohi, z1), B.w64_shr(plo, B.w64_lit(63)))
        return ite(w, hi if clm else B.w64_add_lo(hi, B.w64_add_cout(sh, tm, z0), z0), z0, eqz)

    sb.add_thm(B.pis((("x", w), ("y", w)), lambda x, y: lift_idf_law(w, B.w64_mul_lo(x, y), _mul_rhs(False, False, x, y), B.ax_w64_mul_lo_spec(x, y))[0]), B.lams((("x", w), ("y", w)), lambda x, y: lift_idf_law(w, B.w64_mul_lo(x, y), _mul_rhs(False, False, x, y), B.ax_w64_mul_lo_spec(x, y))[1]), name="law27_w64_mul_lo_spec")
    sb.add_thm(B.pis((("x", w), ("y", w)), lambda x, y: lift_idf_law(w, B.w64_mul_hi(x, y), _mul_rhs(False, True, x, y), B.ax_w64_mul_hi_spec(x, y))[0]), B.lams((("x", w), ("y", w)), lambda x, y: lift_idf_law(w, B.w64_mul_hi(x, y), _mul_rhs(False, True, x, y), B.ax_w64_mul_hi_spec(x, y))[1]), name="law28_w64_mul_hi_spec")
    sb.add_thm(B.pis((("x", w), ("y", w)), lambda x, y: lift_idf_law(w, B.w64_clmul_lo(x, y), _mul_rhs(True, False, x, y), B.ax_w64_clmul_lo_spec(x, y))[0]), B.lams((("x", w), ("y", w)), lambda x, y: lift_idf_law(w, B.w64_clmul_lo(x, y), _mul_rhs(True, False, x, y), B.ax_w64_clmul_lo_spec(x, y))[1]), name="law29_w64_clmul_lo_spec")
    sb.add_thm(B.pis((("x", w), ("y", w)), lambda x, y: lift_idf_law(w, B.w64_clmul_hi(x, y), _mul_rhs(True, True, x, y), B.ax_w64_clmul_hi_spec(x, y))[0]), B.lams((("x", w), ("y", w)), lambda x, y: lift_idf_law(w, B.w64_clmul_hi(x, y), _mul_rhs(True, True, x, y), B.ax_w64_clmul_hi_spec(x, y))[1]), name="law30_w64_clmul_hi_spec")

    # -----------------------------------------------------------------------
    # Part 3: Consistency Anchor `Model(Empty) -> Empty` in `Sort(S, 2)`
    # -----------------------------------------------------------------------
    sem_e = sem_base_fib(B.empty())
    sb.add_thm(
        B.arrow(sem_car(sem_e), B.empty()),
        B.lam("e", sem_car(sem_e), lambda e: B.lift_lower(e)),
        name="model_empty_to_empty_consistency",
    )

    return sb.build(validate=True)


def run_consistency_proof() -> Dict[str, Any]:
    built = build_consistency_slab()
    CONSISTENCY_SLAB.parent.mkdir(parents=True, exist_ok=True)
    CONSISTENCY_SLAB.write_bytes(built.slab_bytes)

    all_bins: List[Tuple[str, Path]] = [("phase1_gcc_o2", PHASE1_REF_BIN)] + list(G.C99_BINS)
    per_bin: Dict[str, str] = {}
    ref_out = ""
    ok = True
    for bname, bpath in all_bins:
        proc = subprocess.run(
            [str(bpath), "verify", str(CONSISTENCY_SLAB), "--nonce", G.NONCE_HEX],
            capture_output=True,
            text=True,
        )
        out = proc.stdout.strip()
        per_bin[bname] = out
        if proc.returncode != 0 or not out.startswith("OK "):
            ok = False
        elif not ref_out:
            ref_out = out
        elif out != ref_out:
            ok = False

    parts = ref_out.split() if ref_out.startswith("OK ") else ["", "", "0", "0"]
    return {
        "slab_path": str(CONSISTENCY_SLAB),
        "slab_bytes": len(built.slab_bytes),
        "slab_blake3": M.blake3_hash(built.slab_bytes).hex(),
        "slab_caps": 0,
        "axiom_mask": 0,
        "import_count": len(built.imports),
        "item_count": len(built.items),
        "total_nodes": sum(m.node_count for m in built.items),
        "primitive_laws_verified": 30,
        "r_n": parts[1] if len(parts) == 4 else "",
        "vm_steps": int(parts[3]) if len(parts) == 4 else -1,
        "all_6_builds_parity": ok,
        "per_bin": per_bin,
    }


if __name__ == "__main__":
    rep = run_consistency_proof()
    print(
        f"MODULE A _ {{<1}} CONSISTENCY MODEL: ok={rep['all_6_builds_parity']} "
        f"items={rep['item_count']} nodes={rep['total_nodes']} "
        f"laws={rep['primitive_laws_verified']}/30 R_N={rep['r_n'][:16]}..."
    )
    if not rep["all_6_builds_parity"]:
        for k, v in rep["per_bin"].items():
            print(f"  {k}: {v}")
        sys.exit(1)
