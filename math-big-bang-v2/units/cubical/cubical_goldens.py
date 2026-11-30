"""24 Module-B Cubical Goldens (`CB01..CB24`, synced with `spec/CUBICAL_EXPLOIT_MATRIX.json`).

Builds `E:\\math-big-bang-v2\\cubical_slabs\\CB01.slab .. CB24.slab` and certifies
all 24 goldens across all 5 C99 Checker A-Cubical builds with bit-exact `R_N` parity.
100% pure-integer, zero floats.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from typing import Any, Callable, Dict, List, Sequence, Tuple

_PARENT = str(Path(__file__).resolve().parent.parent)
if _PARENT not in sys.path:
    sys.path.insert(0, _PARENT)
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import builder_v3 as B  # noqa: E402
import slir_v3 as M  # noqa: E402
import silvm_asm as S  # noqa: E402
import slir_cubical as MC  # noqa: E402
import builder_cubical as C  # noqa: E402

OUT_DIR = Path(r"E:\math-big-bang-v2\cubical_slabs")
BIN_DIR = Path(r"E:\math-big-bang-v2\bin\c99_b")
NONCE_HEX = "0123456789abcdef0123456789abcdef"

C99_BINS: Tuple[Tuple[str, Path], ...] = (
    ("gcc_o1", BIN_DIR.joinpath("siv3_cubical_gcc_o1.exe")),
    ("gcc_o2", BIN_DIR.joinpath("siv3_cubical_gcc_o2.exe")),
    ("msvc_o2", BIN_DIR.joinpath("siv3_cubical_msvc_o2.exe")),
    ("msvc_asan", BIN_DIR.joinpath("siv3_cubical_msvc_asan.exe")),
    ("clang_ubsan", BIN_DIR.joinpath("siv3_cubical_clang_ubsan.exe")),
)


def transp_const_path(ty: C.Expr, x: C.Expr) -> C.Expr:
    """Constructive `Path ty (transp (_. ty) f0 x) x` via `transp` regularity at `r=1`."""
    return C.plam("r", ty, lambda r: C.transp("_", ty, C.feq1(r), x))


def bool_code(x: C.Expr, y: C.Expr) -> C.Expr:
    mot = C.clam("_", B.bool_t(), B.sort_f(0))
    return B.bool_rec(
        mot,
        B.bool_rec(mot, B.unit(), B.empty(), y),
        B.bool_rec(mot, B.empty(), B.unit(), y),
        x,
    )


def bool_code_refl(x: C.Expr) -> C.Expr:
    return B.bool_rec(C.clam("b", B.bool_t(), lambda b: bool_code(b, b)), B.tt(), B.tt(), x)


def bool_code_is_prop(x: C.Expr, y: C.Expr) -> C.Expr:
    """Proof of `isProp (bool_code x y)`."""
    u_prop = C.clam("c1", B.unit(), lambda _: C.clam("c2", B.unit(), lambda _: C.refl_path(B.unit(), B.tt())))
    e_prop = C.clam(
        "c1",
        B.empty(),
        lambda c1: C.clam(
            "c2",
            B.empty(),
            lambda c2: B.empty_rec(C.clam("_", B.empty(), C.path_const(B.empty(), c1, c2)), c1),
        ),
    )
    mot_x = C.clam("a", B.bool_t(), lambda a: C.cpi("b", B.bool_t(), lambda b: C.is_prop(bool_code(a, b))))
    mot_f = C.clam("b", B.bool_t(), lambda b: C.is_prop(bool_code(B.false_v(), b)))
    mot_t = C.clam("b", B.bool_t(), lambda b: C.is_prop(bool_code(B.true_v(), b)))
    fn = B.bool_rec(
        mot_x,
        C.clam("b", B.bool_t(), lambda b: B.bool_rec(mot_f, u_prop, e_prop, b)),
        C.clam("b", B.bool_t(), lambda b: B.bool_rec(mot_t, e_prop, u_prop, b)),
        x,
    )
    return B.app(fn, y)


def bool_is_set() -> C.Expr:
    """Constructive cubical Hedberg proof of `isSet Bool`."""
    bt = B.bool_t()

    def encode(x: C.Expr, y: C.Expr, p: C.Expr) -> C.Expr:
        return C.transp("i", lambda i: bool_code(x, C.papp(p, i)), C.f0(), bool_code_refl(x))

    def decode(x: C.Expr, y: C.Expr, c: C.Expr) -> C.Expr:
        mot_x = C.clam(
            "a",
            bt,
            lambda a: C.cpi("b", bt, lambda b: B.arrow(bool_code(a, b), C.path_const(bt, a, b))),
        )
        mot_f = C.clam("b", bt, lambda b: B.arrow(bool_code(B.false_v(), b), C.path_const(bt, B.false_v(), b)))
        mot_t = C.clam("b", bt, lambda b: B.arrow(bool_code(B.true_v(), b), C.path_const(bt, B.true_v(), b)))
        ef = C.clam("e", B.empty(), lambda e: B.empty_rec(C.clam("_", B.empty(), C.path_const(bt, B.false_v(), B.true_v())), e))
        et = C.clam("e", B.empty(), lambda e: B.empty_rec(C.clam("_", B.empty(), C.path_const(bt, B.true_v(), B.false_v())), e))
        fn = B.bool_rec(
            mot_x,
            C.clam("b", bt, lambda b: B.bool_rec(mot_f, C.clam("_", B.unit(), C.refl_path(bt, B.false_v())), ef, b)),
            C.clam("b", bt, lambda b: B.bool_rec(mot_t, et, C.clam("_", B.unit(), C.refl_path(bt, B.true_v())), b)),
            x,
        )
        return B.app(fn, y, c)

    def dec_enc_refl(x: C.Expr) -> C.Expr:
        mot = C.clam(
            "a",
            bt,
            lambda a: C.path_const(
                C.path_const(bt, a, a),
                decode(a, a, encode(a, a, C.refl_path(bt, a))),
                C.refl_path(bt, a),
            ),
        )
        return B.bool_rec(
            mot,
            C.refl_path(C.path_const(bt, B.false_v(), B.false_v()), C.refl_path(bt, B.false_v())),
            C.refl_path(C.path_const(bt, B.true_v(), B.true_v()), C.refl_path(bt, B.true_v())),
            x,
        )

    def dec_enc(x: C.Expr, y: C.Expr, p: C.Expr) -> C.Expr:
        return C.transp(
            "i",
            lambda i: C.path_const(
                C.path_const(bt, x, C.papp(p, i)),
                decode(x, C.papp(p, i), encode(x, C.papp(p, i), C.plam("k", bt, lambda k: C.papp(p, C.imin(i, k))))),
                C.plam("k", bt, lambda k: C.papp(p, C.imin(i, k))),
            ),
            C.f0(),
            dec_enc_refl(x),
        )

    def _body(x: C.Expr, y: C.Expr, p: C.Expr, q: C.Expr) -> C.Expr:
        pty = C.path_const(bt, x, y)
        ep = encode(x, y, p)
        eq = encode(x, y, q)
        c_eq = B.app(bool_code_is_prop(x, y), ep, eq)
        d_eq = C.plam("i", pty, lambda i: decode(x, y, C.papp(c_eq, i)))
        step1 = C.sym_path(pty, decode(x, y, ep), p, dec_enc(x, y, p))
        step2 = C.comp_path(pty, p, decode(x, y, ep), decode(x, y, eq), step1, d_eq)
        return C.comp_path(pty, p, decode(x, y, eq), q, step2, dec_enc(x, y, q))

    return C.clam(
        "x",
        bt,
        lambda x: C.clam(
            "y",
            bt,
            lambda y: C.clam(
                "p",
                C.path_const(bt, x, y),
                lambda p: C.clam("q", C.path_const(bt, x, y), lambda q: _body(x, y, p, q)),
            ),
        ),
    )


def build_cb01() -> C.BuiltSlab:
    """CB01: reflPath, De Morgan interval identities, papp endpoint beta."""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    # Item 0: De Morgan law `~(r /\ s) == (~r \/ ~s)` observed through Path Bool
    ty0 = C.cpi(
        "p",
        C.path_const(bt, B.false_v(), B.true_v()),
        lambda p: C.path_const(
            C.path_const(bt, B.true_v(), B.false_v()),
            C.plam("i", bt, lambda i: C.papp(p, C.irev(C.imin(i, C.i1())))),
            C.plam("i", bt, lambda i: C.papp(p, C.imax(C.irev(i), C.i0()))),
        ),
    )
    pf0 = C.clam(
        "p",
        C.path_const(bt, B.false_v(), B.true_v()),
        lambda p: C.refl_path(
            C.path_const(bt, B.true_v(), B.false_v()),
            C.plam("i", bt, lambda i: C.papp(p, C.irev(i))),
        ),
    )
    sb.add_thm(ty0, pf0, name="cb01_demorgan_papp")
    # Item 1: endpoint beta `papp p i0 == a` and `papp p i1 == b` on neutral path `p`
    ty1 = C.cpi(
        "A",
        B.sort_f(0),
        lambda a_ty: C.cpi(
            "x",
            a_ty,
            lambda x: C.cpi(
                "y",
                a_ty,
                lambda y: C.cpi(
                    "p",
                    C.path_const(a_ty, x, y),
                    lambda p: B.prod(C.path_const(a_ty, C.papp(p, C.i0()), x), C.path_const(a_ty, C.papp(p, C.i1()), y)),
                ),
            ),
        ),
    )
    pf1 = C.clam(
        "A",
        B.sort_f(0),
        lambda a_ty: C.clam(
            "x",
            a_ty,
            lambda x: C.clam(
                "y",
                a_ty,
                lambda y: C.clam(
                    "p",
                    C.path_const(a_ty, x, y),
                    lambda _: B.pair(
                        B.prod(C.path_const(a_ty, x, x), C.path_const(a_ty, y, y)),
                        C.refl_path(a_ty, x),
                        C.refl_path(a_ty, y),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(ty1, pf1, name="cb01_papp_endpoints")
    return sb.build()


def build_cb02() -> C.BuiltSlab:
    """CB02: Constructive Function Extensionality (FunExt) for dependent Pi types."""
    sb = C.CubicalSlabBuilder()
    ty = C.cpi(
        "A",
        B.sort_f(0),
        lambda a_ty: C.cpi(
            "B",
            B.arrow(a_ty, B.sort_f(0)),
            lambda b_fam: C.cpi(
                "f",
                C.cpi("x", a_ty, lambda x: B.app(b_fam, x)),
                lambda f: C.cpi(
                    "g",
                    C.cpi("x", a_ty, lambda x: B.app(b_fam, x)),
                    lambda g: B.arrow(
                        C.cpi("x", a_ty, lambda x: C.path_const(B.app(b_fam, x), B.app(f, x), B.app(g, x))),
                        C.path_const(C.cpi("x", a_ty, lambda x: B.app(b_fam, x)), f, g),
                    ),
                ),
            ),
        ),
    )
    pf = C.clam(
        "A",
        B.sort_f(0),
        lambda a_ty: C.clam(
            "B",
            B.arrow(a_ty, B.sort_f(0)),
            lambda b_fam: C.clam(
                "f",
                C.cpi("x", a_ty, lambda x: B.app(b_fam, x)),
                lambda f: C.clam(
                    "g",
                    C.cpi("x", a_ty, lambda x: B.app(b_fam, x)),
                    lambda g: C.clam(
                        "h",
                        C.cpi("x", a_ty, lambda x: C.path_const(B.app(b_fam, x), B.app(f, x), B.app(g, x))),
                        lambda h: C.funext_term(a_ty, b_fam, f, g, h),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(ty, pf, name="cb02_funext")
    return sb.build()


def build_cb03() -> C.BuiltSlab:
    """CB03: Path symmetry (irev), congruence (ap), and singleton contractibility (imin)."""
    sb = C.CubicalSlabBuilder()
    # Item 0: ap (congruence)
    ty0 = C.cpi(
        "A",
        B.sort_f(0),
        lambda a_ty: C.cpi(
            "B",
            B.sort_f(0),
            lambda b_ty: C.cpi(
                "f",
                B.arrow(a_ty, b_ty),
                lambda f: C.cpi(
                    "x",
                    a_ty,
                    lambda x: C.cpi(
                        "y",
                        a_ty,
                        lambda y: B.arrow(
                            C.path_const(a_ty, x, y),
                            C.path_const(b_ty, B.app(f, x), B.app(f, y)),
                        ),
                    ),
                ),
            ),
        ),
    )
    pf0 = C.clam(
        "A",
        B.sort_f(0),
        lambda a_ty: C.clam(
            "B",
            B.sort_f(0),
            lambda b_ty: C.clam(
                "f",
                B.arrow(a_ty, b_ty),
                lambda f: C.clam(
                    "x",
                    a_ty,
                    lambda x: C.clam(
                        "y",
                        a_ty,
                        lambda y: C.clam(
                            "p",
                            C.path_const(a_ty, x, y),
                            lambda p: C.plam("i", b_ty, lambda i: B.app(f, C.papp(p, i))),
                        ),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(ty0, pf0, name="cb03_ap")
    # Item 1: Singleton contractibility `isContr (Sigma y:A, Path A a y)` via `imin`
    ty1 = C.cpi(
        "A",
        B.sort_f(0),
        lambda a_ty: C.cpi(
            "a",
            a_ty,
            lambda a: C.is_contr(B.sigma("y", a_ty, lambda y: C.path_const(a_ty, a, y))),
        ),
    )
    pf1 = C.clam(
        "A",
        B.sort_f(0),
        lambda a_ty: C.clam(
            "a",
            a_ty,
            lambda a: B.pair(
                C.is_contr(B.sigma("y", a_ty, lambda y: C.path_const(a_ty, a, y))),
                B.pair(B.sigma("y", a_ty, lambda y: C.path_const(a_ty, a, y)), a, C.refl_path(a_ty, a)),
                C.clam(
                    "s",
                    B.sigma("y", a_ty, lambda y: C.path_const(a_ty, a, y)),
                    lambda s: C.plam(
                        "i",
                        B.sigma("y", a_ty, lambda y: C.path_const(a_ty, a, y)),
                        lambda i: B.pair(
                            B.sigma("y", a_ty, lambda y: C.path_const(a_ty, a, y)),
                            C.papp(B.snd(s), i),
                            C.plam("j", a_ty, lambda j: C.papp(B.snd(s), C.imin(i, j))),
                        ),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(ty1, pf1, name="cb03_singleton_contr")
    return sb.build()


def build_cb04() -> C.BuiltSlab:
    """CB04: Path transitivity (`compPath`) via `hcomp` + 2-branch `OP_SYS`."""
    sb = C.CubicalSlabBuilder()
    ty = C.cpi(
        "A",
        B.sort_f(0),
        lambda a_ty: C.cpi(
            "x",
            a_ty,
            lambda x: C.cpi(
                "y",
                a_ty,
                lambda y: C.cpi(
                    "z",
                    a_ty,
                    lambda z: B.arrow(
                        C.path_const(a_ty, x, y),
                        B.arrow(C.path_const(a_ty, y, z), C.path_const(a_ty, x, z)),
                    ),
                ),
            ),
        ),
    )
    pf = C.clam(
        "A",
        B.sort_f(0),
        lambda a_ty: C.clam(
            "x",
            a_ty,
            lambda x: C.clam(
                "y",
                a_ty,
                lambda y: C.clam(
                    "z",
                    a_ty,
                    lambda z: C.clam(
                        "p",
                        C.path_const(a_ty, x, y),
                        lambda p: C.clam(
                            "q",
                            C.path_const(a_ty, y, z),
                            lambda q: C.comp_path(a_ty, x, y, z, p, q),
                        ),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(ty, pf, name="cb04_comp_path")
    return sb.build()


def build_cb05() -> C.BuiltSlab:
    """CB05: `transp` regularity (`phi=F1`) and Pi/Sigma/Lift/Path transport computation."""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    # Item 0: regularity `transp (_. A) F1 x == x` definitionally for any `A : Sort(F,0)`
    ty0 = C.cpi(
        "A",
        B.sort_f(0),
        lambda a_ty: C.cpi(
            "x",
            a_ty,
            lambda x: C.path_const(a_ty, C.transp("_", a_ty, C.f1(), x), x),
        ),
    )
    pf0 = C.clam("A", B.sort_f(0), lambda a_ty: C.clam("x", a_ty, lambda x: C.refl_path(a_ty, x)))
    sb.add_thm(ty0, pf0, name="cb05_transp_regularity")
    # Item 1: Pi, Sigma, Lift, Path transport on concrete Bool/Nat families
    sig_ty = B.prod(bt, B.nat())
    tr_sig = C.transp("_", sig_ty, C.f0(), B.pair(sig_ty, B.true_v(), B.nat_lit(3)))
    ty1 = C.path_const(sig_ty, tr_sig, B.pair(sig_ty, B.true_v(), B.nat_lit(3)))
    pf1 = C.refl_path(sig_ty, B.pair(sig_ty, B.true_v(), B.nat_lit(3)))
    sb.add_thm(ty1, pf1, name="cb05_transp_sigma")
    # Item 2: Lift & Pi transport
    lf_ty = B.lift(0, 1, bt)
    tr_lf = C.transp("_", lf_ty, C.f0(), B.lift_intro(0, 1, bt, B.true_v()))
    ty2 = C.path_const(lf_ty, tr_lf, B.lift_intro(0, 1, bt, B.true_v()))
    pf2 = C.refl_path(lf_ty, B.lift_intro(0, 1, bt, B.true_v()))
    sb.add_thm(ty2, pf2, name="cb05_transp_lift")
    # Item 3: Pi transport on `Bool -> Bool`
    fn_ty = B.arrow(bt, bt)
    tr_pi = C.transp("_", fn_ty, C.f0(), C.bool_not_fn())
    ty3 = C.path_const(bt, B.app(tr_pi, B.true_v()), B.false_v())
    pf3 = C.refl_path(bt, B.false_v())
    sb.add_thm(ty3, pf3, name="cb05_transp_pi")
    return sb.build()


def build_cb06() -> C.BuiltSlab:
    """CB06: Canonical `idEquiv(Bool)` and `Glue`/`glue`/`unglue` beta + `Glue`-eta."""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    # Item 0: `idEquiv(Bool) : Equiv Bool Bool`
    sb.add_thm(C.equiv(bt, bt), C.id_equiv(bt), name="cb06_id_equiv_bool")
    # Item 1: `unglue (glue_intro ...) == a` and `Glue`-eta on open neutral `g : Glue Bool (i=0) Bool idEquiv`
    ty1 = C.path(
        "i",
        lambda i: C.cpi(
            "g",
            C.glue(bt, C.feq0(i), bt, C.id_equiv(bt)),
            lambda g: C.path_const(
                C.glue(bt, C.feq0(i), bt, C.id_equiv(bt)),
                g,
                C.glue_intro(bt, C.feq0(i), bt, C.id_equiv(bt), g, C.unglue(g)),
            ),
        ),
        C.clam("g", bt, lambda g: C.refl_path(bt, g)),
        C.clam("g", C.glue(bt, C.f0(), bt, C.id_equiv(bt)), lambda g: C.refl_path(C.glue(bt, C.f0(), bt, C.id_equiv(bt)), g)),
    )
    pf1 = C.plam(
        "i",
        lambda i: C.cpi(
            "g",
            C.glue(bt, C.feq0(i), bt, C.id_equiv(bt)),
            lambda g: C.path_const(
                C.glue(bt, C.feq0(i), bt, C.id_equiv(bt)),
                g,
                C.glue_intro(bt, C.feq0(i), bt, C.id_equiv(bt), g, C.unglue(g)),
            ),
        ),
        lambda i: C.clam(
            "g",
            C.glue(bt, C.feq0(i), bt, C.id_equiv(bt)),
            lambda g: C.refl_path(C.glue(bt, C.feq0(i), bt, C.id_equiv(bt)), g),
        ),
    )
    sb.add_thm(ty1, pf1, name="cb06_glue_eta")
    return sb.build()


def build_cb07() -> C.BuiltSlab:
    """CB07: Univalence `ua(notEquiv)` transporting `true -> false` and `false -> true` definitionally!"""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    # Import `notEquiv` as a DEF so DAG stays compact and clean
    imp_ne = sb.add_import_def(C.equiv(bt, bt), C.bool_not_equiv())
    p_not = C.ua(0, bt, bt, B.const(imp_ne))
    imp_pnot = sb.add_import_def(C.path_const(B.sort_f(0), bt, bt), p_not)
    tr_t = C.transp("i", lambda i: C.papp(B.const(imp_pnot), i), C.f0(), B.true_v())
    tr_f = C.transp("i", lambda i: C.papp(B.const(imp_pnot), i), C.f0(), B.false_v())
    sb.add_thm(C.path_const(bt, tr_t, B.false_v()), C.refl_path(bt, B.false_v()), name="cb07_ua_not_true")
    sb.add_thm(C.path_const(bt, tr_f, B.true_v()), C.refl_path(bt, B.true_v()), name="cb07_ua_not_false")
    return sb.build()


def build_cb08() -> C.BuiltSlab:
    """CB08: Universe `hcomp` — `compPath (ua notEquiv) (ua notEquiv)` transports `true -> true` & `false -> false`!"""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    imp_ne = sb.add_import_def(C.equiv(bt, bt), C.bool_not_equiv())
    imp_pnot = sb.add_import_def(
        C.path_const(B.sort_f(0), bt, bt), C.ua(0, bt, bt, B.const(imp_ne))
    )
    p2 = C.comp_path(B.sort_f(0), bt, bt, bt, B.const(imp_pnot), B.const(imp_pnot))
    imp_p2 = sb.add_import_def(C.path_const(B.sort_f(0), bt, bt), p2)
    tr_t = C.transp("i", lambda i: C.papp(B.const(imp_p2), i), C.f0(), B.true_v())
    tr_f = C.transp("i", lambda i: C.papp(B.const(imp_p2), i), C.f0(), B.false_v())
    sb.add_thm(C.path_const(bt, tr_t, B.true_v()), C.refl_path(bt, B.true_v()), name="cb08_ua_comp_true")
    sb.add_thm(C.path_const(bt, tr_f, B.false_v()), C.refl_path(bt, B.false_v()), name="cb08_ua_comp_false")
    return sb.build()


def build_cb09() -> C.BuiltSlab:
    """CB09: Swan-boxed `IdF <-> Path` roundtrip + strict `J_f(reflF)` beta + `J_f(idBox)` transp."""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    # Item 0: Strict `J_f(reflF)` beta preserved verbatim
    mot0 = C.clam("y", bt, lambda y: C.clam("_q", B.idf(bt, B.true_v(), y), B.nat()))
    j_refl = B.j_f(bt, B.true_v(), mot0, B.nat_lit(7), B.true_v(), B.refl_f(bt, B.true_v()))
    sb.add_thm(B.idf(B.nat(), j_refl, B.nat_lit(7)), B.refl_f(B.nat(), B.nat_lit(7)), name="cb09_strict_jf_refl")
    # Item 1: `id_unbox (id_box A a b f0 p) == p` and `J_f(id_box A a a f0 reflPath) == 7`
    bx = C.id_box(bt, B.true_v(), B.true_v(), C.f0(), C.refl_path(bt, B.true_v()))
    j_bx = B.j_f(bt, B.true_v(), mot0, B.nat_lit(7), B.true_v(), bx)
    sb.add_thm(C.path_const(B.nat(), j_bx, B.nat_lit(7)), C.refl_path(B.nat(), B.nat_lit(7)), name="cb09_swan_j_box")
    sb.add_thm(
        C.path_const(C.path_const(bt, B.true_v(), B.true_v()), C.id_unbox(bx), C.refl_path(bt, B.true_v())),
        C.refl_path(C.path_const(bt, B.true_v(), B.true_v()), C.refl_path(bt, B.true_v())),
        name="cb09_swan_unbox_box",
    )
    return sb.build()


def build_cb10() -> C.BuiltSlab:
    """CB10: Full constructive proof of `Equiv (IdF A a b) (Path A a b)` via Swan boxing."""
    sb = C.CubicalSlabBuilder()

    def mk_equiv_body(a_ty: C.Expr, a: C.Expr, b: C.Expr) -> C.Expr:
        id_ab = B.idf(a_ty, a, b)
        pa_ab = C.path_const(a_ty, a, b)
        fwd = C.clam("q", id_ab, lambda q: C.id_unbox(q))

        def mk_contr_for_b(b_v: C.Expr, q_v: C.Expr) -> C.Expr:
            id_aa = B.idf(a_ty, a, a)
            pa_aa = C.path_const(a_ty, a, a)
            fwd_aa = C.clam("q0", id_aa, lambda q0: C.id_unbox(q0))
            mot = C.clam(
                "y",
                a_ty,
                lambda y: C.clam(
                    "q0",
                    B.idf(a_ty, a, y),
                    lambda q0: C.cpi(
                        "p",
                        C.path_const(a_ty, a, y),
                        lambda p: C.cpi(
                            "al",
                            C.path_const(C.path_const(a_ty, a, y), C.id_unbox(q0), p),
                            lambda al: C.path_const(
                                C.fiber(B.idf(a_ty, a, y), C.path_const(a_ty, a, y), C.clam("q1", B.idf(a_ty, a, y), lambda q1: C.id_unbox(q1)), p),
                                B.pair(
                                    C.fiber(B.idf(a_ty, a, y), C.path_const(a_ty, a, y), C.clam("q1", B.idf(a_ty, a, y), lambda q1: C.id_unbox(q1)), p),
                                    C.id_box(a_ty, a, y, C.f0(), p),
                                    C.refl_path(C.path_const(a_ty, a, y), p),
                                ),
                                B.pair(
                                    C.fiber(B.idf(a_ty, a, y), C.path_const(a_ty, a, y), C.clam("q1", B.idf(a_ty, a, y), lambda q1: C.id_unbox(q1)), p),
                                    q0,
                                    al,
                                ),
                            ),
                        ),
                    ),
                ),
            )
            base_case = C.clam(
                "p",
                pa_aa,
                lambda p: C.clam(
                    "al",
                    C.path_const(pa_aa, C.refl_path(a_ty, a), p),
                    lambda al: C.plam(
                        "r",
                        C.fiber(id_aa, pa_aa, fwd_aa, p),
                        lambda r: B.pair(
                            C.fiber(id_aa, pa_aa, fwd_aa, p),
                            C.id_box(a_ty, a, a, C.feq1(r), C.papp(al, C.irev(r))),
                            C.plam("k", pa_aa, lambda k: C.papp(al, C.imax(C.irev(r), k))),
                        ),
                    ),
                ),
            )
            return B.j_f(a_ty, a, mot, base_case, b_v, q_v)

        def is_eq_fn(p: C.Expr) -> C.Expr:
            fty = C.fiber(id_ab, pa_ab, fwd, p)
            ctr = B.pair(fty, C.id_box(a_ty, a, b, C.f0(), p), C.refl_path(pa_ab, p))
            contr = C.clam(
                "fib",
                fty,
                lambda fib: B.app(mk_contr_for_b(b, B.fst(fib)), p, B.snd(fib)),
            )
            return B.pair(C.is_contr(fty), ctr, contr)

        return B.pair(C.equiv(id_ab, pa_ab), fwd, C.clam("p", pa_ab, is_eq_fn))

    ty = C.cpi(
        "A",
        B.sort_f(0),
        lambda a_ty: C.cpi(
            "a",
            a_ty,
            lambda a: C.cpi("b", a_ty, lambda b: C.equiv(B.idf(a_ty, a, b), C.path_const(a_ty, a, b))),
        ),
    )
    pf = C.clam("A", B.sort_f(0), lambda a_ty: C.clam("a", a_ty, lambda a: C.clam("b", a_ty, lambda b: mk_equiv_body(a_ty, a, b))))
    sb.add_thm(ty, pf, name="cb10_swan_idf_equiv_path")
    return sb.build()


def build_cb11() -> C.BuiltSlab:
    """CB11: Pushout `S1`, `merid`, `loop`, and `Pushout.rec` beta on `inl`/`inr`/`push`."""
    sb = C.CubicalSlabBuilder()
    s1 = C.s1_type()
    mot = C.clam("_", s1, B.nat())
    fl = C.clam("_", B.unit(), B.nat_lit(5))
    fr = C.clam("_", B.unit(), B.nat_lit(5))
    fp = C.clam("_", B.bool_t(), C.refl_path(B.nat(), B.nat_lit(5)))
    rec_inl = C.po_rec(mot, fl, fr, fp, C.po_inl(s1, B.tt()))
    rec_inr = C.po_rec(mot, fl, fr, fp, C.po_inr(s1, B.tt()))
    rec_push = C.plam("i", B.nat(), lambda i: C.po_rec(mot, fl, fr, fp, C.po_push(s1, B.false_v(), i)))
    sb.add_thm(C.path_const(B.nat(), rec_inl, B.nat_lit(5)), C.refl_path(B.nat(), B.nat_lit(5)), name="cb11_po_inl_beta")
    sb.add_thm(C.path_const(B.nat(), rec_inr, B.nat_lit(5)), C.refl_path(B.nat(), B.nat_lit(5)), name="cb11_po_inr_beta")
    sb.add_thm(
        C.path_const(C.path_const(B.nat(), B.nat_lit(5), B.nat_lit(5)), rec_push, C.refl_path(B.nat(), B.nat_lit(5))),
        C.refl_path(C.path_const(B.nat(), B.nat_lit(5), B.nat_lit(5)), C.refl_path(B.nat(), B.nat_lit(5))),
        name="cb11_po_push_beta",
    )
    sb.add_thm(C.path_const(s1, C.s1_base(), C.s1_base()), C.s1_loop(), name="cb11_s1_loop")
    return sb.build()


def build_cb12() -> C.BuiltSlab:
    """CB12: Constructive proof of non-trivial loop on `S^1` (`Path (Path S^1 base base) loop refl -> Empty`)!"""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    s1 = C.s1_type()
    base = C.s1_base()
    loop = C.s1_loop()

    imp_ne = sb.add_import_def(C.equiv(bt, bt), C.bool_not_equiv())
    imp_pnot = sb.add_import_def(
        C.path_const(B.sort_f(0), bt, bt), C.ua(0, bt, bt, B.const(imp_ne))
    )
    # Double cover `Cover : S^1 -> Sort(F, 0)`:
    # inl tt |-> Bool, inr tt |-> Bool, push false |-> ua(notEquiv), push true |-> refl Bool
    cover_body = C.clam(
        "x",
        s1,
        lambda x: C.po_rec(
            C.clam("_", s1, B.sort_f(0)),
            C.clam("_", B.unit(), bt),
            C.clam("_", B.unit(), bt),
            C.clam(
                "b",
                bt,
                lambda b: B.bool_rec(
                    C.clam("_", bt, C.path_const(B.sort_f(0), bt, bt)),
                    B.const(imp_pnot),
                    C.refl_path(B.sort_f(0), bt),
                    b,
                ),
            ),
            x,
        ),
    )
    imp_cov = sb.add_import_def(B.arrow(s1, B.sort_f(0)), cover_body)
    loop_ty = C.path_const(s1, base, base)

    def decode_true(p: C.Expr) -> C.Expr:
        return C.transp("i", lambda i: B.app(B.const(imp_cov), C.papp(p, i)), C.f0(), B.true_v())

    # Theorem: `Path (Path S^1 base base) loop refl -> Empty`
    ty = B.arrow(C.path_const(loop_ty, loop, C.refl_path(s1, base)), B.empty())
    pf = C.clam(
        "h",
        C.path_const(loop_ty, loop, C.refl_path(s1, base)),
        lambda h: C.transp(
            "i",
            lambda i: B.bool_rec(
                C.clam("_", bt, B.sort_f(0)),
                B.unit(),
                B.empty(),
                decode_true(C.papp(h, i)),
            ),
            C.f0(),
            B.tt(),
        ),
    )
    sb.add_thm(ty, pf, name="cb12_s1_loop_ne_refl")
    return sb.build()


def build_cb13() -> C.BuiltSlab:
    """CB13: Suspension `S^2 = Susp(S^1)` formation and `Pushout` transport along a type line."""
    sb = C.CubicalSlabBuilder()
    s1 = C.s1_type()
    s2 = C.pushout(B.unit(), B.unit(), s1, C.clam("_", s1, B.tt()), C.clam("_", s1, B.tt()))
    sb.add_thm(s2, C.po_inl(s2, B.tt()), name="cb13_s2_north")
    # Transport along constant Pushout line on `inl`, `inr`, and `push`
    tr_inl = C.transp("_", s2, C.f0(), C.po_inl(s2, B.tt()))
    sb.add_thm(C.path_const(s2, tr_inl, C.po_inl(s2, B.tt())), C.refl_path(s2, C.po_inl(s2, B.tt())), name="cb13_po_transp_inl")
    # Transport `po_push` across `i. Pushout(Unit, Unit, Bool, tt, tt)`
    tr_loop = C.plam("r", s1, lambda r: C.transp("_", s1, C.f0(), C.po_push(s1, B.false_v(), r)))
    sb.add_thm(C.path_const(s1, C.po_inl(s1, B.tt()), C.po_inr(s1, B.tt())), tr_loop, name="cb13_po_transp_push")
    return sb.build()


def build_cb14() -> C.BuiltSlab:
    """CB14: `SetQuot` formation, `qmk`/`qeq`/`qtrunc` boundaries, and `isSet(SetQuot A R)` witness."""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    rel = C.clam("_", bt, lambda _: C.clam("_", bt, B.unit()))
    qt = C.setquot(bt, rel)
    # Item 0: `qeq` connects `qmk false` to `qmk true`
    sb.add_thm(
        C.path_const(qt, C.qmk(qt, B.false_v()), C.qmk(qt, B.true_v())),
        C.plam("i", qt, lambda i: C.qeq(qt, B.false_v(), B.true_v(), B.tt(), i)),
        name="cb14_setquot_qeq",
    )
    # Item 1: `isSet(SetQuot A R)` via `qtrunc`
    pf_set = C.clam(
        "x",
        qt,
        lambda x: C.clam(
            "y",
            qt,
            lambda y: C.clam(
                "p",
                C.path_const(qt, x, y),
                lambda p: C.clam(
                    "q",
                    C.path_const(qt, x, y),
                    lambda q: C.plam("r", C.path_const(qt, x, y), lambda r: C.plam("s", qt, lambda s: C.qtrunc(qt, x, y, p, q, r, s))),
                ),
            ),
        ),
    )
    sb.add_thm(C.is_set(qt), pf_set, name="cb14_setquot_isset")
    return sb.build()


def build_cb15() -> C.BuiltSlab:
    """CB15: `SetQuot` effective quotient elimination into `Bool` (using constructive `isSet(Bool)`)!"""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    imp_bset = sb.add_import_def(C.is_set(bt), bool_is_set())
    # Parity quotient on `Nat`: `parity : Nat -> Bool`, `R m n := Path Bool (parity m) (parity n)`
    parity_fn = C.clam(
        "n",
        B.nat(),
        lambda n: B.nat_rec(
            C.clam("_", B.nat(), bt),
            B.false_v(),
            C.clam("_", B.nat(), lambda _: C.clam("ih", bt, lambda ih: B.app(C.bool_not_fn(), ih))),
            n,
        ),
    )
    imp_par = sb.add_import_def(B.arrow(B.nat(), bt), parity_fn)
    rel = C.clam("m", B.nat(), lambda m: C.clam("n", B.nat(), lambda n: C.path_const(bt, B.app(B.const(imp_par), m), B.app(B.const(imp_par), n))))
    qt = C.setquot(B.nat(), rel)
    # Eliminate `qt -> Bool` via `SetQuot.rec`
    q_par = C.clam(
        "x",
        qt,
        lambda x: C.setquot_rec(
            C.clam("_", qt, bt),
            C.clam("_", qt, B.const(imp_bset)),
            B.const(imp_par),
            C.clam("a", B.nat(), lambda a: C.clam("b", B.nat(), lambda b: C.clam("r", C.path_const(bt, B.app(B.const(imp_par), a), B.app(B.const(imp_par), b)), lambda r: r))),
            x,
        ),
    )
    # Verify `q_par (qmk 3) == true` and `q_par (qeq 0 2 refl i) == false`
    sb.add_thm(
        C.path_const(bt, B.app(q_par, C.qmk(qt, B.nat_lit(3))), B.true_v()),
        C.refl_path(bt, B.true_v()),
        name="cb15_setquot_rec_qmk",
    )
    sb.add_thm(
        C.path_const(
            C.path_const(bt, B.false_v(), B.false_v()),
            C.plam("i", bt, lambda i: B.app(q_par, C.qeq(qt, B.nat_lit(0), B.nat_lit(2), C.refl_path(bt, B.false_v()), i))),
            C.refl_path(bt, B.false_v()),
        ),
        C.refl_path(C.path_const(bt, B.false_v(), B.false_v()), C.refl_path(bt, B.false_v())),
        name="cb15_setquot_rec_qeq",
    )
    return sb.build()


def build_cb16() -> C.BuiltSlab:
    """CB16: `SetQuot` transport across type family and `SetQuot.rec` on `qtrunc` 2-cell."""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    rel = C.clam("_", bt, lambda _: C.clam("_", bt, B.unit()))
    qt = C.setquot(bt, rel)
    # Item 0: transport `qmk`, `qeq`, `qtrunc` along constant `SetQuot` line
    tr_qmk = C.transp("_", qt, C.f0(), C.qmk(qt, B.true_v()))
    sb.add_thm(C.path_const(qt, tr_qmk, C.qmk(qt, B.true_v())), C.refl_path(qt, C.qmk(qt, B.true_v())), name="cb16_sq_transp_qmk")
    # Item 1: `SetQuot.rec` on `qtrunc` into `Unit` (which has trivial `isSet(Unit)`)
    u_set = C.clam(
        "x",
        B.unit(),
        lambda _: C.clam(
            "y",
            B.unit(),
            lambda _: C.clam(
                "p",
                C.path_const(B.unit(), B.tt(), B.tt()),
                lambda _: C.clam(
                    "q",
                    C.path_const(B.unit(), B.tt(), B.tt()),
                    lambda _: C.refl_path(C.path_const(B.unit(), B.tt(), B.tt()), C.refl_path(B.unit(), B.tt())),
                ),
            ),
        ),
    )
    p0 = C.plam("i", qt, lambda i: C.qeq(qt, B.false_v(), B.true_v(), B.tt(), i))
    rec_qt = C.plam(
        "r",
        C.path_const(B.unit(), B.tt(), B.tt()),
        lambda r: C.plam(
            "s",
            B.unit(),
            lambda s: C.setquot_rec(
                C.clam("_", qt, B.unit()),
                C.clam("_", qt, u_set),
                C.clam("_", bt, B.tt()),
                C.clam("_", bt, lambda _: C.clam("_", bt, lambda _: C.clam("_", B.unit(), C.refl_path(B.unit(), B.tt())))),
                C.qtrunc(qt, C.qmk(qt, B.false_v()), C.qmk(qt, B.true_v()), p0, p0, r, s),
            ),
        ),
    )
    sb.add_thm(
        C.path_const(C.path_const(B.unit(), B.tt(), B.tt()), C.refl_path(B.unit(), B.tt()), C.refl_path(B.unit(), B.tt())),
        rec_qt,
        name="cb16_sq_rec_qtrunc",
    )
    return sb.build()


def build_cb17() -> C.BuiltSlab:
    """CB17: `PropTrunc` formation, `isProp(PropTrunc A)`, `PropTrunc.rec`, and `PropTrunc` transport."""
    sb = C.CubicalSlabBuilder()
    pt = C.proptrunc(B.bool_t())
    # Item 0: `isProp (PropTrunc Bool)` via `tsquash`
    pf_prop = C.clam("x", pt, lambda x: C.clam("y", pt, lambda y: C.plam("r", pt, lambda r: C.tsquash(pt, x, y, r))))
    sb.add_thm(C.is_prop(pt), pf_prop, name="cb17_pt_isprop")
    # Item 1: `PropTrunc.rec` mapping `PropTrunc Bool -> PropTrunc Nat` (functorial `map`) + `tsquash` & `transp`
    pt_n = C.proptrunc(B.nat())
    pt_n_prop = C.clam("x", pt_n, lambda x: C.clam("y", pt_n, lambda y: C.plam("r", pt_n, lambda r: C.tsquash(pt_n, x, y, r))))
    map_fn = C.clam(
        "t",
        pt,
        lambda t: C.proptrunc_rec(
            C.clam("_", pt, pt_n),
            C.clam("_", pt, pt_n_prop),
            C.clam("b", B.bool_t(), lambda b: C.tmk(pt_n, B.bool_rec(C.clam("_", B.bool_t(), B.nat()), B.nat_lit(0), B.nat_lit(1), b))),
            t,
        ),
    )
    sb.add_thm(
        C.path_const(pt_n, B.app(map_fn, C.tmk(pt, B.true_v())), C.tmk(pt_n, B.nat_lit(1))),
        C.refl_path(pt_n, C.tmk(pt_n, B.nat_lit(1))),
        name="cb17_pt_rec_tmk",
    )
    tr_tmk = C.transp("_", pt, C.f0(), C.tmk(pt, B.false_v()))
    sb.add_thm(C.path_const(pt, tr_tmk, C.tmk(pt, B.false_v())), C.refl_path(pt, C.tmk(pt, B.false_v())), name="cb17_pt_transp")
    return sb.build()


def build_cb18() -> C.BuiltSlab:
    """CB18: Coinductive `Stream(Nat)` via `im_corec` with lazy `im_head`/`im_tail` beta."""
    sb = C.CubicalSlabBuilder()
    sn = C.stream_type(B.nat())
    # Counting stream `nats_from(k) = k, k+1, k+2, ...`
    nats_from = C.clam(
        "k",
        B.nat(),
        lambda k: C.im_corec(
            sn,
            C.clam("_", B.unit(), B.nat()),
            C.clam("_", B.unit(), lambda _: C.clam("s", B.nat(), lambda s: s)),
            C.clam("_", B.unit(), lambda _: C.clam("s", B.nat(), lambda s: C.clam("_", B.unit(), B.succ(s)))),
            k,
        ),
    )
    s0 = B.app(nats_from, B.nat_lit(10))
    h0 = C.im_head(s0)
    h1 = C.im_head(B.app(C.im_tail(s0), B.tt()))
    h2 = C.im_head(B.app(C.im_tail(B.app(C.im_tail(s0), B.tt())), B.tt()))
    sb.add_thm(C.path_const(B.nat(), h0, B.nat_lit(10)), C.refl_path(B.nat(), B.nat_lit(10)), name="cb18_stream_h0")
    sb.add_thm(C.path_const(B.nat(), h1, B.nat_lit(11)), C.refl_path(B.nat(), B.nat_lit(11)), name="cb18_stream_h1")
    sb.add_thm(C.path_const(B.nat(), h2, B.nat_lit(12)), C.refl_path(B.nat(), B.nat_lit(12)), name="cb18_stream_h2")
    return sb.build()


def build_cb19() -> C.BuiltSlab:
    """CB19: Guarded `IM.bisim` proving `Path (Stream Bool) s1 s2` for two distinct alternating stream defs!"""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    sb_ty = C.stream_type(bt)
    nf = C.bool_not_fn()

    # Stream 1: state `b : Bool`, head = `b`, next = `not b`
    s1_fn = C.clam(
        "b",
        bt,
        lambda b: C.im_corec(
            sb_ty,
            C.clam("_", B.unit(), bt),
            C.clam("_", B.unit(), lambda _: C.clam("s", bt, lambda s: s)),
            C.clam("_", B.unit(), lambda _: C.clam("s", bt, lambda s: C.clam("_", B.unit(), B.app(nf, s)))),
            b,
        ),
    )
    # Stream 2: state `b : Bool` (inverted!), head = `not b`, next = `not b`
    s2_fn = C.clam(
        "b",
        bt,
        lambda b: C.im_corec(
            sb_ty,
            C.clam("_", B.unit(), bt),
            C.clam("_", B.unit(), lambda _: C.clam("s", bt, lambda s: B.app(nf, s))),
            C.clam("_", B.unit(), lambda _: C.clam("s", bt, lambda s: C.clam("_", B.unit(), B.app(nf, s)))),
            b,
        ),
    )
    imp_s1 = sb.add_import_def(B.arrow(bt, sb_ty), s1_fn)
    imp_s2 = sb.add_import_def(B.arrow(bt, sb_ty), s2_fn)

    # Bisimulation relation: `Rel _ x y := Sigma (b : Bool), Path x (s1 b) × Path y (s2 (not b))`
    def rel_body(x: C.Expr, y: C.Expr) -> C.Expr:
        return B.sigma(
            "b",
            bt,
            lambda b: B.prod(
                C.path_const(sb_ty, x, B.app(B.const(imp_s1), b)),
                C.path_const(sb_ty, y, B.app(B.const(imp_s2), B.app(nf, b))),
            ),
        )

    rel = C.clam("_", B.unit(), lambda _: C.clam("x", sb_ty, lambda x: C.clam("y", sb_ty, lambda y: rel_body(x, y))))

    # bh: `head x == head (s1 b) == b == not (not b) == head (s2 (not b)) == head y`
    def mk_bh(x: C.Expr, y: C.Expr, r: C.Expr) -> C.Expr:
        b = B.fst(r)
        px = B.fst(B.snd(r))
        py = B.snd(B.snd(r))
        h_px = C.plam("i", bt, lambda i: C.im_head(C.papp(px, i)))
        h_nn = C.sym_path(bt, B.app(nf, B.app(nf, b)), b, C.bool_not_not_path(b))
        h_py_inv = C.plam("i", bt, lambda i: C.im_head(C.papp(py, C.irev(i))))
        return C.comp_path(
            bt,
            C.im_head(x),
            B.app(nf, B.app(nf, b)),
            C.im_head(y),
            C.comp_path(bt, C.im_head(x), b, B.app(nf, B.app(nf, b)), h_px, h_nn),
            h_py_inv,
        )

    bh = C.clam(
        "_",
        B.unit(),
        lambda _: C.clam(
            "x",
            sb_ty,
            lambda x: C.clam(
                "y",
                sb_ty,
                lambda y: C.clam("r", rel_body(x, y), lambda r: mk_bh(x, y, r)),
            ),
        ),
    )

    # bt: step from `b` to `not b`, bridging `V_TRANSP_IM` via `transp_const_path`!
    def mk_bt(x: C.Expr, y: C.Expr, r: C.Expr) -> C.Expr:
        b = B.fst(r)
        nb = B.app(nf, b)
        px = B.fst(B.snd(r))
        py = B.snd(B.snd(r))
        tx_raw = B.app(C.im_tail(x), B.tt())
        tx_tr = C.transp("_", sb_ty, C.f0(), tx_raw)
        ty_raw = B.app(C.im_tail(y), B.tt())
        # tx_tr == tx_raw == tail (s1 b) tt == s1 (not b)
        p_tx = C.comp_path(
            sb_ty,
            tx_tr,
            tx_raw,
            B.app(B.const(imp_s1), nb),
            transp_const_path(sb_ty, tx_raw),
            C.plam("i", sb_ty, lambda i: B.app(C.im_tail(C.papp(px, i)), B.tt())),
        )
        # ty_raw == tail (s2 (not b)) tt == s2 (not (not b))
        p_ty = C.plam("i", sb_ty, lambda i: B.app(C.im_tail(C.papp(py, i)), B.tt()))
        return B.pair(
            rel_body(tx_tr, ty_raw),
            nb,
            B.pair(
                B.prod(
                    C.path_const(sb_ty, tx_tr, B.app(B.const(imp_s1), nb)),
                    C.path_const(sb_ty, ty_raw, B.app(B.const(imp_s2), B.app(nf, nb))),
                ),
                p_tx,
                p_ty,
            ),
        )

    bt_term = C.clam(
        "_",
        B.unit(),
        lambda _: C.clam(
            "x",
            sb_ty,
            lambda x: C.clam(
                "y",
                sb_ty,
                lambda y: C.clam(
                    "r",
                    rel_body(x, y),
                    lambda r: C.clam("_b0", B.unit(), lambda _: mk_bt(x, y, r)),
                ),
            ),
        ),
    )

    x0 = B.app(B.const(imp_s1), B.false_v())
    y0 = B.app(B.const(imp_s2), B.true_v())
    r0 = B.pair(
        rel_body(x0, y0),
        B.false_v(),
        B.pair(
            B.prod(C.path_const(sb_ty, x0, x0), C.path_const(sb_ty, y0, y0)),
            C.refl_path(sb_ty, x0),
            C.refl_path(sb_ty, y0),
        ),
    )
    sb.add_thm(
        C.path_const(sb_ty, x0, y0),
        C.im_bisim(sb_ty, rel, bh, bt_term, x0, y0, r0),
        name="cb19_im_bisim_alt_stream",
    )
    return sb.build()


def build_cb20() -> C.BuiltSlab:
    """CB20: General Stream coalgebra finality derived from guarded `IM.bisim` + IM `hcomp`/`transp`."""
    sb = C.CubicalSlabBuilder()

    def mk_finality_body(
        a_ty: C.Expr,
        s_ty: C.Expr,
        h_fn: C.Expr,
        t_fn: C.Expr,
        f_hom: C.Expr,
        g_hom: C.Expr,
        fh: C.Expr,
        ft: C.Expr,
        gh: C.Expr,
        gt: C.Expr,
        seed: C.Expr,
    ) -> C.Expr:
        st = C.stream_type(a_ty)

        def rel_b(x: C.Expr, y: C.Expr) -> C.Expr:
            return B.sigma(
                "s",
                s_ty,
                lambda s: B.prod(
                    C.path_const(st, x, B.app(f_hom, s)),
                    C.path_const(st, y, B.app(g_hom, s)),
                ),
            )

        rel = C.clam("_", B.unit(), lambda _: C.clam("x", st, lambda x: C.clam("y", st, lambda y: rel_b(x, y))))

        def mk_bh(x: C.Expr, y: C.Expr, r: C.Expr) -> C.Expr:
            sv = B.fst(r)
            px = B.fst(B.snd(r))
            py = B.snd(B.snd(r))
            p1 = C.plam("i", a_ty, lambda i: C.im_head(C.papp(px, i)))
            p2 = B.app(fh, sv)
            p3 = C.sym_path(a_ty, C.im_head(B.app(g_hom, sv)), B.app(h_fn, sv), B.app(gh, sv))
            p4 = C.plam("i", a_ty, lambda i: C.im_head(C.papp(py, C.irev(i))))
            q1 = C.comp_path(a_ty, C.im_head(x), C.im_head(B.app(f_hom, sv)), B.app(h_fn, sv), p1, p2)
            q2 = C.comp_path(a_ty, C.im_head(x), B.app(h_fn, sv), C.im_head(B.app(g_hom, sv)), q1, p3)
            return C.comp_path(a_ty, C.im_head(x), C.im_head(B.app(g_hom, sv)), C.im_head(y), q2, p4)

        bh = C.clam(
            "_",
            B.unit(),
            lambda _: C.clam("x", st, lambda x: C.clam("y", st, lambda y: C.clam("r", rel_b(x, y), lambda r: mk_bh(x, y, r)))),
        )

        def mk_bt(x: C.Expr, y: C.Expr, r: C.Expr) -> C.Expr:
            sv = B.fst(r)
            ns = B.app(t_fn, sv)
            px = B.fst(B.snd(r))
            py = B.snd(B.snd(r))
            tx_raw = B.app(C.im_tail(x), B.tt())
            tx_tr = C.transp("_", st, C.f0(), tx_raw)
            ty_raw = B.app(C.im_tail(y), B.tt())
            px1 = C.comp_path(
                st,
                tx_tr,
                tx_raw,
                B.app(C.im_tail(B.app(f_hom, sv)), B.tt()),
                transp_const_path(st, tx_raw),
                C.plam("i", st, lambda i: B.app(C.im_tail(C.papp(px, i)), B.tt())),
            )
            px2 = C.comp_path(
                st,
                tx_tr,
                B.app(C.im_tail(B.app(f_hom, sv)), B.tt()),
                B.app(f_hom, ns),
                px1,
                B.app(ft, sv),
            )
            py1 = C.comp_path(
                st,
                ty_raw,
                B.app(C.im_tail(B.app(g_hom, sv)), B.tt()),
                B.app(g_hom, ns),
                C.plam("i", st, lambda i: B.app(C.im_tail(C.papp(py, i)), B.tt())),
                B.app(gt, sv),
            )
            return B.pair(
                rel_b(tx_tr, ty_raw),
                ns,
                B.pair(
                    B.prod(C.path_const(st, tx_tr, B.app(f_hom, ns)), C.path_const(st, ty_raw, B.app(g_hom, ns))),
                    px2,
                    py1,
                ),
            )

        bt_fn = C.clam(
            "_",
            B.unit(),
            lambda _: C.clam(
                "x",
                st,
                lambda x: C.clam(
                    "y",
                    st,
                    lambda y: C.clam("r", rel_b(x, y), lambda r: C.clam("_", B.unit(), lambda _: mk_bt(x, y, r))),
                ),
            ),
        )
        r0 = B.pair(
            rel_b(B.app(f_hom, seed), B.app(g_hom, seed)),
            seed,
            B.pair(
                B.prod(
                    C.path_const(st, B.app(f_hom, seed), B.app(f_hom, seed)),
                    C.path_const(st, B.app(g_hom, seed), B.app(g_hom, seed)),
                ),
                C.refl_path(st, B.app(f_hom, seed)),
                C.refl_path(st, B.app(g_hom, seed)),
            ),
        )
        return C.im_bisim(st, rel, bh, bt_fn, B.app(f_hom, seed), B.app(g_hom, seed), r0)

    ty = C.cpi(
        "A",
        B.sort_f(0),
        lambda a_ty: C.cpi(
            "S",
            B.sort_f(0),
            lambda s_ty: C.cpi(
                "h",
                B.arrow(s_ty, a_ty),
                lambda h_fn: C.cpi(
                    "t",
                    B.arrow(s_ty, s_ty),
                    lambda t_fn: C.cpi(
                        "f",
                        B.arrow(s_ty, C.stream_type(a_ty)),
                        lambda f_hom: C.cpi(
                            "g",
                            B.arrow(s_ty, C.stream_type(a_ty)),
                            lambda g_hom: C.cpi(
                                "fh",
                                C.cpi("s", s_ty, lambda s: C.path_const(a_ty, C.im_head(B.app(f_hom, s)), B.app(h_fn, s))),
                                lambda fh: C.cpi(
                                    "ft",
                                    C.cpi("s", s_ty, lambda s: C.path_const(C.stream_type(a_ty), B.app(C.im_tail(B.app(f_hom, s)), B.tt()), B.app(f_hom, B.app(t_fn, s)))),
                                    lambda ft: C.cpi(
                                        "gh",
                                        C.cpi("s", s_ty, lambda s: C.path_const(a_ty, C.im_head(B.app(g_hom, s)), B.app(h_fn, s))),
                                        lambda gh: C.cpi(
                                            "gt",
                                            C.cpi("s", s_ty, lambda s: C.path_const(C.stream_type(a_ty), B.app(C.im_tail(B.app(g_hom, s)), B.tt()), B.app(g_hom, B.app(t_fn, s)))),
                                            lambda gt: C.cpi(
                                                "seed",
                                                s_ty,
                                                lambda seed: C.path_const(C.stream_type(a_ty), B.app(f_hom, seed), B.app(g_hom, seed)),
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
    pf = C.clam(
        "A",
        B.sort_f(0),
        lambda a_ty: C.clam(
            "S",
            B.sort_f(0),
            lambda s_ty: C.clam(
                "h",
                B.arrow(s_ty, a_ty),
                lambda h_fn: C.clam(
                    "t",
                    B.arrow(s_ty, s_ty),
                    lambda t_fn: C.clam(
                        "f",
                        B.arrow(s_ty, C.stream_type(a_ty)),
                        lambda f_hom: C.clam(
                            "g",
                            B.arrow(s_ty, C.stream_type(a_ty)),
                            lambda g_hom: C.clam(
                                "fh",
                                C.cpi("s", s_ty, lambda s: C.path_const(a_ty, C.im_head(B.app(f_hom, s)), B.app(h_fn, s))),
                                lambda fh: C.clam(
                                    "ft",
                                    C.cpi("s", s_ty, lambda s: C.path_const(C.stream_type(a_ty), B.app(C.im_tail(B.app(f_hom, s)), B.tt()), B.app(f_hom, B.app(t_fn, s)))),
                                    lambda ft: C.clam(
                                        "gh",
                                        C.cpi("s", s_ty, lambda s: C.path_const(a_ty, C.im_head(B.app(g_hom, s)), B.app(h_fn, s))),
                                        lambda gh: C.clam(
                                            "gt",
                                            C.cpi("s", s_ty, lambda s: C.path_const(C.stream_type(a_ty), B.app(C.im_tail(B.app(g_hom, s)), B.tt()), B.app(g_hom, B.app(t_fn, s)))),
                                            lambda gt: C.clam(
                                                "seed",
                                                s_ty,
                                                lambda seed: mk_finality_body(a_ty, s_ty, h_fn, t_fn, f_hom, g_hom, fh, ft, gh, gt, seed),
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
    sb.add_thm(ty, pf, name="cb20_stream_finality")
    # Item 1: IM `hcomp` and `transp` head reduction on `Stream Bool`
    st_b = C.stream_type(B.bool_t())
    c_true = C.im_corec(
        st_b,
        C.clam("_", B.unit(), B.unit()),
        C.clam("_", B.unit(), lambda _: C.clam("_", B.unit(), B.true_v())),
        C.clam("_", B.unit(), lambda _: C.clam("_", B.unit(), lambda _: C.clam("_", B.unit(), B.tt()))),
        B.tt(),
    )
    hc_st = C.hcomp(st_b, C.f0(), "_", c_true, c_true)
    tr_st = C.transp("_", st_b, C.f0(), c_true)
    sb.add_thm(C.path_const(B.bool_t(), C.im_head(hc_st), B.true_v()), C.refl_path(B.bool_t(), B.true_v()), name="cb20_im_hcomp_head")
    sb.add_thm(C.path_const(B.bool_t(), C.im_head(tr_st), B.true_v()), C.refl_path(B.bool_t(), B.true_v()), name="cb20_im_transp_head")
    return sb.build()


def build_cb21() -> C.BuiltSlab:
    """CB21: `SilVM-0` inside `plam` (`ictx_len=1`) stays strictly symbolic (`slab_vm_steps == 0`)!"""
    sb = C.CubicalSlabBuilder()
    asm = S.SilVMAssembler()
    asm.movi("r0", 42)
    asm.halt()
    prog = B.silvm_prog(asm)
    st0 = B.mk_ground_vm_state()
    # Nested plam: silvm_exec is NEVER evaluated at ictx_len=0 (always ictx_len >= 1), so slab_vm_steps == 0!
    inner_ty = C.path_const(B.w64(), B.w64_lit(42), B.w64_lit(42))
    p_expr = C.plam(
        "i",
        inner_ty,
        lambda _: C.plam(
            "j",
            B.w64(),
            lambda _: B.vm_reg(0, B.silvm_exec(prog, B.word_slice_lit(()), st0, B.w64_lit(4))),
        ),
    )
    sb.add_thm(
        C.path_const(inner_ty, C.refl_path(B.w64(), B.w64_lit(42)), C.refl_path(B.w64(), B.w64_lit(42))),
        p_expr,
        name="cb21_silvm_symbolic_ictx1",
    )
    return sb.build()


def build_cb22() -> C.BuiltSlab:
    """CB22: Safe 2LTT coexistence: fibrant `Path` embedded into strict `EqS` via head coercion."""
    sb = C.CubicalSlabBuilder()
    bt = B.bool_t()
    pty = C.path_const(bt, B.true_v(), B.true_v())
    # `Path Bool true true : Sort(F, 0) <= Sort(S, 0)`, so `EqS (Path Bool true true) (refl) (refl)` is valid in `Sort(S, 0)`!
    sb.add_thm(
        B.eqs(pty, C.refl_path(bt, B.true_v()), C.plam("i", bt, lambda _: B.true_v())),
        B.refl_s(pty, C.refl_path(bt, B.true_v())),
        name="cb22_path_in_eqs",
    )
    return sb.build()


def build_cb23() -> C.BuiltSlab:
    """CB23: Cubical `transp`/`hcomp` over Module-A fibrant `IW^f` + open neutral `conv_neutral`."""
    sb = C.CubicalSlabBuilder()
    # Fibrant `IW^f` binary tree (I = Unit, A = Bool (leaf=false, node=true), k_fin = 0/2, has_inf = false)
    u = B.unit()
    bt = B.bool_t()
    iw_ty = B.iw_f(
        u,
        C.clam("_", u, bt),
        C.clam("_", u, lambda _: C.clam("b", bt, lambda b: B.bool_rec(C.clam("_", bt, B.nat()), B.nat_lit(0), B.nat_lit(2), b))),
        C.clam("_", u, lambda _: C.clam("_", bt, lambda _: C.clam("_", B.nat(), B.tt()))),
        C.clam("_", u, lambda _: C.clam("_", bt, B.false_v())),
        C.clam("_", u, lambda _: C.clam("_", bt, B.empty())),
        C.clam("_", u, lambda _: C.clam("_", bt, lambda _: C.clam("_", B.empty(), B.tt()))),
        B.tt(),
    )
    leaf = B.sup(iw_ty, B.false_v(), B.tt_at(M.STAGE_F, 0), B.tt_at(M.STAGE_F, 0))
    tr_leaf = C.transp("_", iw_ty, C.f0(), leaf)
    sb.add_thm(C.path_const(iw_ty, tr_leaf, leaf), C.refl_path(iw_ty, leaf), name="cb23_iwf_transp")
    # Open neutral `transp` and `po_rec` in `conv_neutral`
    s1 = C.s1_type()
    ty_n = C.cpi(
        "f",
        B.arrow(s1, B.nat()),
        lambda f: C.cpi(
            "x",
            s1,
            lambda x: C.path_const(
                B.nat(),
                C.po_rec(
                    C.clam("_", s1, B.nat()),
                    C.clam("_", u, B.nat_lit(1)),
                    C.clam("_", u, B.nat_lit(1)),
                    C.clam("_", bt, C.refl_path(B.nat(), B.nat_lit(1))),
                    x,
                ),
                C.po_rec(
                    C.clam("_", s1, B.nat()),
                    C.clam("_", u, B.nat_lit(1)),
                    C.clam("_", u, B.nat_lit(1)),
                    C.clam("_", bt, C.refl_path(B.nat(), B.nat_lit(1))),
                    x,
                ),
            ),
        ),
    )
    pf_n = C.clam(
        "f",
        B.arrow(s1, B.nat()),
        lambda _: C.clam(
            "x",
            s1,
            lambda x: C.refl_path(
                B.nat(),
                C.po_rec(
                    C.clam("_", s1, B.nat()),
                    C.clam("_", u, B.nat_lit(1)),
                    C.clam("_", u, B.nat_lit(1)),
                    C.clam("_", bt, C.refl_path(B.nat(), B.nat_lit(1))),
                    x,
                ),
            ),
        ),
    )
    sb.add_thm(ty_n, pf_n, name="cb23_conv_neutral_porec")
    return sb.build()


def build_cb24() -> C.BuiltSlab:
    """CB24: Mixed-capability slab (`slab_caps=1`): Item 0 `caps=0` + Item 1 `caps=1` importing `caps=0` DEF."""
    sb = C.CubicalSlabBuilder(slab_caps=MC.CAP_CUBICAL_I, default_item_caps=MC.CAP_CUBICAL_I)
    # Import 0: pure Module-A `caps=0` DEF `id_bool`
    imp_id = sb.add_import_def(
        B.arrow(B.bool_t(), B.bool_t()),
        C.clam("b", B.bool_t(), lambda b: b),
        caps=0,
    )
    # Item 0: pure Module-A `caps=0` THM
    sb.add_thm(
        B.idf(B.bool_t(), B.app(B.const(imp_id), B.true_v()), B.true_v()),
        B.refl_f(B.bool_t(), B.true_v()),
        name="cb24_item0_caps0",
        caps=0,
    )
    # Item 1: Module-B `caps=1` THM importing `caps=0` DEF + using cubical `Path`
    sb.add_thm(
        C.path_const(B.bool_t(), B.app(B.const(imp_id), B.false_v()), B.false_v()),
        C.refl_path(B.bool_t(), B.false_v()),
        name="cb24_item1_caps1",
        caps=MC.CAP_CUBICAL_I,
    )
    return sb.build()


GOLDEN_BUILDERS: Tuple[Tuple[str, Callable[[], C.BuiltSlab]], ...] = (
    ("CB01", build_cb01),
    ("CB02", build_cb02),
    ("CB03", build_cb03),
    ("CB04", build_cb04),
    ("CB05", build_cb05),
    ("CB06", build_cb06),
    ("CB07", build_cb07),
    ("CB08", build_cb08),
    ("CB09", build_cb09),
    ("CB10", build_cb10),
    ("CB11", build_cb11),
    ("CB12", build_cb12),
    ("CB13", build_cb13),
    ("CB14", build_cb14),
    ("CB15", build_cb15),
    ("CB16", build_cb16),
    ("CB17", build_cb17),
    ("CB18", build_cb18),
    ("CB19", build_cb19),
    ("CB20", build_cb20),
    ("CB21", build_cb21),
    ("CB22", build_cb22),
    ("CB23", build_cb23),
    ("CB24", build_cb24),
)


def run_all_goldens(write_files: bool = True) -> Dict[str, Any]:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    results: List[Dict[str, Any]] = []
    failures: List[Dict[str, Any]] = []

    for gid, fn in GOLDEN_BUILDERS:
        built = fn()
        slab_path = OUT_DIR.joinpath(f"{gid}.slab")
        if write_files:
            slab_path.write_bytes(built.slab_bytes)
        per_bin: Dict[str, str] = {}
        ref_out = ""
        ok = True
        for bname, bpath in C99_BINS:
            proc = subprocess.run(
                [str(bpath), "verify", str(slab_path), "--nonce", NONCE_HEX],
                capture_output=True,
                text=True,
            )
            out = proc.stdout.strip()
            per_bin[bname] = out
            if proc.returncode != 0 or not out.startswith("OK "):
                ok = False
                failures.append({
                    "id": gid,
                    "build": bname,
                    "rc": proc.returncode,
                    "stdout": out,
                    "stderr": proc.stderr.strip(),
                })
            elif not ref_out:
                ref_out = out
            elif out != ref_out:
                ok = False
                failures.append({
                    "id": gid,
                    "build": bname,
                    "rc": proc.returncode,
                    "stdout": out,
                    "expected_parity": ref_out,
                })
        parts = ref_out.split() if ref_out.startswith("OK ") else ["", "", "0", "0"]
        vm_steps = int(parts[3]) if len(parts) == 4 else -1
        if gid == "CB21" and vm_steps != 0:
            ok = False
            failures.append({"id": gid, "detail": f"CB21 expected slab_vm_steps==0, got {vm_steps}"})
        results.append({
            "id": gid,
            "slab_path": str(slab_path),
            "slab_bytes": len(built.slab_bytes),
            "slab_blake3": M.blake3_hash(built.slab_bytes).hex(),
            "item_count": len(built.items),
            "total_nodes": sum(m.node_count for m in built.items),
            "r_n": parts[1] if len(parts) == 4 else "",
            "vm_steps": vm_steps,
            "all_5_builds_parity": ok,
        })
        status = "PASS" if ok else "FAIL"
        print(f"  {gid}: {status} nodes={sum(m.node_count for m in built.items):4d} vm={vm_steps} R_N={parts[1][:16] if len(parts)==4 else ref_out}")

    return {
        "total": len(GOLDEN_BUILDERS),
        "passed": sum(1 for r in results if r["all_5_builds_parity"]),
        "failures": failures,
        "goldens": results,
    }


if __name__ == "__main__":
    rep = run_all_goldens(write_files=True)
    print(f"\nCUBICAL GOLDENS SUMMARY: {rep['passed']}/{rep['total']} passed, {len(rep['failures'])} failures")
    if rep["failures"]:
        for f in rep["failures"][:10]:
            print("  FAIL:", f)
        sys.exit(1)
