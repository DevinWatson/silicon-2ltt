"""Ergonomic named-binder & named-interval-binder DSL for 2LTT-Silicon Module B (`CAP_CUBICAL_I`).

Reuses immutable `units/builder_v3.py` and `units/slir_v3.py` without modifying them.
Provides automatic De Bruijn resolution for BOTH term context `Γ` and interval context `Ψ`,
deduplicating DAG compilation, HoTT combinators (`Equiv`, `idEquiv`, `ua`, `notEquiv`, `S^1`,
`FunExt`, `Stream`), and `.slab` emission via `units/cubical/slir_cubical.py`.

100% pure-integer, zero floats.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple, Union

_PARENT = str(Path(__file__).resolve().parent.parent)
if _PARENT not in sys.path:
    sys.path.insert(0, _PARENT)
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import builder_v3 as B  # noqa: E402
import slir_v3 as M  # noqa: E402
import slir_cubical as MC  # noqa: E402

Expr = B.Expr
ImportHandle = B.ImportHandle
BuiltItemInfo = B.BuiltItemInfo
BuiltSlab = B.BuiltSlab

_NEXT_IBINDER_ID: List[int] = [1]


def _fresh_ibinder_id() -> int:
    bid = _NEXT_IBINDER_ID[0]
    _NEXT_IBINDER_ID[0] = bid + 1
    return bid


def _cnode(op: int, *args: Expr, payload: Any = None, binder_id: int = 0, binder_name: str = "") -> Expr:
    return Expr("node", op=op, args=args, payload=payload, binder_id=binder_id, binder_name=binder_name)


def clam(name: str, dom: Expr, body_fn: Union[Callable[[Expr], Expr], Expr]) -> Expr:
    """Safe lambda builder that treats a direct `Expr` as a constant body (never invoking `Expr.__call__`)."""
    if isinstance(body_fn, Expr):
        return B.lam(name, dom, lambda _: body_fn)
    return B.lam(name, dom, body_fn)


def cpi(name: str, dom: Expr, cod_fn: Union[Callable[[Expr], Expr], Expr]) -> Expr:
    """Safe Pi builder that treats a direct `Expr` as a non-dependent codomain."""
    if isinstance(cod_fn, Expr):
        return B.pi(name, dom, lambda _: cod_fn)
    return B.pi(name, dom, cod_fn)


# ---------------------------------------------------------------------------
# Module-B Interval `I`, Face `Φ` & Partial Systems (`0x80..0x8C`)
# ---------------------------------------------------------------------------

def i0() -> Expr:
    return _cnode(MC.OP_I0)


def i1() -> Expr:
    return _cnode(MC.OP_I1)


def raw_ivar(dim_idx: int) -> Expr:
    return Expr("raw_ivar", op=MC.OP_IVAR, payload=int(dim_idx))


def imin(r: Expr, s: Expr) -> Expr:
    return _cnode(MC.OP_IMIN, r, s)


def imax(r: Expr, s: Expr) -> Expr:
    return _cnode(MC.OP_IMAX, r, s)


def irev(r: Expr) -> Expr:
    return _cnode(MC.OP_IREV, r)


def f0() -> Expr:
    return _cnode(MC.OP_F0)


def f1() -> Expr:
    return _cnode(MC.OP_F1)


def feq0(r: Expr) -> Expr:
    return _cnode(MC.OP_FEQ0, r)


def feq1(r: Expr) -> Expr:
    return _cnode(MC.OP_FEQ1, r)


def fand(phi: Expr, psi: Expr) -> Expr:
    return _cnode(MC.OP_FAND, phi, psi)


def for_(phi: Expr, psi: Expr) -> Expr:
    return _cnode(MC.OP_FOR, phi, psi)


def sys_(ty: Expr, branches: Sequence[Tuple[Expr, Expr]], *, raw_count: Optional[int] = None) -> Expr:
    """Partial system `OP_SYS(A, m; phi_0, t_0, ...)`."""
    flat: List[Expr] = [ty]
    for phi_k, t_k in branches:
        flat.append(phi_k)
        flat.append(t_k)
    cnt = len(branches) if raw_count is None else raw_count
    return _cnode(MC.OP_SYS, *flat, payload=int(cnt))


# ---------------------------------------------------------------------------
# Path, transp, hcomp, Glue, Swan IdF ≃ Path (`0x8D..0x96`)
# ---------------------------------------------------------------------------

def path(
    name: str,
    a_line_fn: Union[Callable[[Expr], Expr], Expr],
    a0: Expr,
    a1: Expr,
) -> Expr:
    bid = _fresh_ibinder_id()
    if isinstance(a_line_fn, Expr):
        a_line = a_line_fn
    else:
        iv = Expr("ibvar", binder_id=bid, binder_name=name)
        a_line = a_line_fn(iv)
    return _cnode(MC.OP_PATH, a_line, a0, a1, binder_id=bid, binder_name=name)


def path_const(ty: Expr, a0: Expr, a1: Expr) -> Expr:
    return path("_", ty, a0, a1)


def plam(
    name: str,
    a_line_fn: Union[Callable[[Expr], Expr], Expr],
    body_fn: Union[Callable[[Expr], Expr], Expr],
) -> Expr:
    bid = _fresh_ibinder_id()
    iv = Expr("ibvar", binder_id=bid, binder_name=name)
    a_line = a_line_fn if isinstance(a_line_fn, Expr) else a_line_fn(iv)
    body = body_fn if isinstance(body_fn, Expr) else body_fn(iv)
    return _cnode(MC.OP_PLAM, a_line, body, binder_id=bid, binder_name=name)


def refl_path(ty: Expr, a: Expr) -> Expr:
    return plam("_", ty, a)


def papp(p: Expr, r: Expr) -> Expr:
    return _cnode(MC.OP_PAPP, p, r)


def transp(
    name: str,
    a_line_fn: Union[Callable[[Expr], Expr], Expr],
    phi: Expr,
    u0: Expr,
) -> Expr:
    bid = _fresh_ibinder_id()
    if isinstance(a_line_fn, Expr):
        a_line = a_line_fn
    else:
        iv = Expr("ibvar", binder_id=bid, binder_name=name)
        a_line = a_line_fn(iv)
    return _cnode(MC.OP_TRANSP, a_line, phi, u0, binder_id=bid, binder_name=name)


def hcomp(
    ty: Expr,
    phi: Expr,
    name: str,
    u_tube_fn: Union[Callable[[Expr], Expr], Expr],
    u0: Expr,
) -> Expr:
    bid = _fresh_ibinder_id()
    if isinstance(u_tube_fn, Expr):
        u_tube = u_tube_fn
    else:
        iv = Expr("ibvar", binder_id=bid, binder_name=name)
        u_tube = u_tube_fn(iv)
    return _cnode(MC.OP_HCOMP, ty, phi, u_tube, u0, binder_id=bid, binder_name=name)


def glue(a_ty: Expr, phi: Expr, t_ty: Expr, e_val: Expr) -> Expr:
    return _cnode(MC.OP_GLUE, a_ty, phi, t_ty, e_val)


def glue_intro(a_ty: Expr, phi: Expr, t_ty: Expr, e_val: Expr, t_val: Expr, a_val: Expr) -> Expr:
    return _cnode(MC.OP_GLUE_INTRO, a_ty, phi, t_ty, e_val, t_val, a_val)


def unglue(g: Expr) -> Expr:
    return _cnode(MC.OP_UNGLUE, g)


def id_box(ty: Expr, a: Expr, b: Expr, phi: Expr, p: Expr) -> Expr:
    return _cnode(MC.OP_IDF_BOX, ty, a, b, phi, p)


def id_unbox(q: Expr) -> Expr:
    return _cnode(MC.OP_IDF_UNBOX, q)


# ---------------------------------------------------------------------------
# HITs (`Pushout`, `SetQuot`, `PropTrunc`) & Coinductive `IM` (`0x98..0xAD`)
# ---------------------------------------------------------------------------

def pushout(a_ty: Expr, b_ty: Expr, c_ty: Expr, f: Expr, g: Expr) -> Expr:
    return _cnode(MC.OP_PUSHOUT, a_ty, b_ty, c_ty, f, g)


def po_inl(p_ty: Expr, a: Expr) -> Expr:
    return _cnode(MC.OP_PO_INL, p_ty, a)


def po_inr(p_ty: Expr, b: Expr) -> Expr:
    return _cnode(MC.OP_PO_INR, p_ty, b)


def po_push(p_ty: Expr, c: Expr, r: Expr) -> Expr:
    return _cnode(MC.OP_PO_PUSH, p_ty, c, r)


def po_rec(motive: Expr, fl: Expr, fr: Expr, fp: Expr, x: Expr) -> Expr:
    return _cnode(MC.OP_PO_REC, motive, fl, fr, fp, x)


def setquot(a_ty: Expr, rel: Expr) -> Expr:
    return _cnode(MC.OP_SETQUOT, a_ty, rel)


def qmk(q_ty: Expr, a: Expr) -> Expr:
    return _cnode(MC.OP_QMK, q_ty, a)


def qeq(q_ty: Expr, a: Expr, b: Expr, rel_ab: Expr, r: Expr) -> Expr:
    return _cnode(MC.OP_QEQ, q_ty, a, b, rel_ab, r)


def qtrunc(q_ty: Expr, x: Expr, y: Expr, p: Expr, q: Expr, r: Expr, s: Expr) -> Expr:
    return _cnode(MC.OP_QTRUNC, q_ty, x, y, p, q, r, s)


def setquot_rec(motive: Expr, is_set_m: Expr, f: Expr, feq: Expr, x: Expr) -> Expr:
    return _cnode(MC.OP_SETQUOT_REC, motive, is_set_m, f, feq, x)


def proptrunc(a_ty: Expr) -> Expr:
    return _cnode(MC.OP_PROPTRUNC, a_ty)


def tmk(t_ty: Expr, a: Expr) -> Expr:
    return _cnode(MC.OP_TMK, t_ty, a)


def tsquash(t_ty: Expr, x: Expr, y: Expr, r: Expr) -> Expr:
    return _cnode(MC.OP_TSQUASH, t_ty, x, y, r)


def proptrunc_rec(motive: Expr, is_prop_m: Expr, f: Expr, x: Expr) -> Expr:
    return _cnode(MC.OP_PROPTRUNC_REC, motive, is_prop_m, f, x)


def im(idx_ty: Expr, a_fam: Expr, b_fam: Expr, r_step: Expr, idx_val: Expr) -> Expr:
    return _cnode(MC.OP_IM, idx_ty, a_fam, b_fam, r_step, idx_val)


def im_head(x: Expr) -> Expr:
    return _cnode(MC.OP_IM_HEAD, x)


def im_tail(x: Expr) -> Expr:
    return _cnode(MC.OP_IM_TAIL, x)


def im_corec(m_ty: Expr, state_fam: Expr, h_step: Expr, t_step: Expr, seed: Expr) -> Expr:
    return _cnode(MC.OP_IM_COREC, m_ty, state_fam, h_step, t_step, seed)


def im_bisim(
    m_ty: Expr,
    rel: Expr,
    bh: Expr,
    bt: Expr,
    x: Expr,
    y: Expr,
    rel_xy: Expr,
) -> Expr:
    return _cnode(MC.OP_IM_BISIM, m_ty, rel, bh, bt, x, y, rel_xy)


# ---------------------------------------------------------------------------
# Canonical HoTT Combinators (Synced verbatim with `spec/2LTT-SILICON-B.md`)
# ---------------------------------------------------------------------------

def is_contr(x_ty: Expr) -> Expr:
    return B.sigma("c", x_ty, lambda c: B.pi("x", x_ty, lambda x: path_const(x_ty, c, x)))


def fiber(t_ty: Expr, a_ty: Expr, f: Expr, a: Expr) -> Expr:
    return B.sigma("t", t_ty, lambda t: path_const(a_ty, B.app(f, t), a))


def is_equiv(t_ty: Expr, a_ty: Expr, f: Expr) -> Expr:
    return B.pi("a", a_ty, lambda a: is_contr(fiber(t_ty, a_ty, f, a)))


def equiv(t_ty: Expr, a_ty: Expr) -> Expr:
    return B.sigma("f", B.arrow(t_ty, a_ty), lambda f: is_equiv(t_ty, a_ty, f))


def is_prop(x_ty: Expr) -> Expr:
    return B.pi("x", x_ty, lambda x: B.pi("y", x_ty, lambda y: path_const(x_ty, x, y)))


def is_set(x_ty: Expr) -> Expr:
    return B.pi(
        "x",
        x_ty,
        lambda x: B.pi(
            "y",
            x_ty,
            lambda y: B.pi(
                "p",
                path_const(x_ty, x, y),
                lambda p: B.pi(
                    "q",
                    path_const(x_ty, x, y),
                    lambda q: path_const(path_const(x_ty, x, y), p, q),
                ),
            ),
        ),
    )


def id_equiv(x_ty: Expr) -> Expr:
    """Canonical `idEquiv(X) : Equiv(X, X)` (zero transp/hcomp)."""
    id_fn = B.lam("x", x_ty, lambda x: x)

    def _mk_contr(a: Expr) -> Expr:
        fty = fiber(x_ty, x_ty, id_fn, a)
        center = B.pair(fty, a, refl_path(x_ty, a))
        contr = B.lam(
            "fib",
            fty,
            lambda fib: plam(
                "r",
                fty,
                lambda r: B.pair(
                    fty,
                    papp(B.snd(fib), irev(r)),
                    plam("k", x_ty, lambda k: papp(B.snd(fib), imax(irev(r), k))),
                ),
            ),
        )
        return B.pair(is_contr(fty), center, contr)

    return B.pair(equiv(x_ty, x_ty), id_fn, B.lam("a", x_ty, _mk_contr))


def ua(u_lvl: B.LevelLike, a_ty: Expr, b_ty: Expr, e_val: Expr) -> Expr:
    """Univalence path `ua(A, B, e) : Path (_. Sort(F, u)) A B` via `OP_GLUE`."""
    return plam(
        "i",
        B.sort_f(u_lvl),
        lambda i: glue(
            b_ty,
            for_(feq0(i), feq1(i)),
            sys_(B.sort_f(u_lvl), ((feq0(i), a_ty), (feq1(i), b_ty))),
            sys_(
                equiv(sys_(B.sort_f(u_lvl), ((feq0(i), a_ty), (feq1(i), b_ty))), b_ty),
                ((feq0(i), e_val), (feq1(i), id_equiv(b_ty))),
            ),
        ),
    )


def bool_not_fn() -> Expr:
    return B.lam(
        "b",
        B.bool_t(),
        lambda b: B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.true_v(), B.false_v(), b),
    )


def bool_not_not_path(b: Expr) -> Expr:
    """Path `Bool` `(not (not b))` `b` by `Bool.rec`."""
    nf = bool_not_fn()
    mot = B.lam("x", B.bool_t(), lambda x: path_const(B.bool_t(), B.app(nf, B.app(nf, x)), x))
    return B.bool_rec(mot, refl_path(B.bool_t(), B.false_v()), refl_path(B.bool_t(), B.true_v()), b)


def bool_not_equiv() -> Expr:
    """Constructive equivalence `notEquiv : Equiv Bool Bool`."""
    nf = bool_not_fn()
    bt = B.bool_t()

    def _mk_contr(a: Expr) -> Expr:
        fty = fiber(bt, bt, nf, a)
        na = B.app(nf, a)
        center = B.pair(fty, na, bool_not_not_path(a))
        # For fib = (t, p : Path Bool (not t) a), construct path from (not a, not_not a) to (t, p):
        # First transport along p using not: q(r) = not (papp p (~r)) : Path Bool (not a) (not (not t)) = t!
        # Even simpler by case analysis on a : Bool and t : Bool? Wait: p : Path Bool (not t) a
        # works uniformly for open/closed by J/hcomp or direct involutive formula!
        # Let's use the exact involutive contraction (for any a, fib = (t, p)):
        # Since not (not x) = x definitionally on false/true, bool_rec on a and t gives a 10-line closed formula!
        # Wait: on open `p`, `p : Path Bool (not t) a`, note `q(k) := not (p @ ~k)` has `q(0) = not a` and `q(1) = not (not t)`.
        # By bool_rec on t, `not (not t) ≡ t` definitionally for t = false/true, and `bool_not_not_path t` is `refl`!
        # So for each concrete `(a, t) ∈ Bool × Bool`, `not(not a) = a` and `not(not t) = t` DEFINITIONALLY!
        # Therefore `q_r(r) = not (p @ ~r)` has endpoints `q_r(0) = not a` and `q_r(1) = t`,
        # and `not (q_r(r))` vs `p @ (~r \/ k)` matches endpoints `k=0: not(not(p@~r)) = p@~r`, `k=1: p@1 = a`,
        # `r=0: p@1 = a = not(not a)`, `r=1: p@k`!
        # Let's check: does `not (not (p @ s))` equal `p @ s` for open `s`? NO, only by `bool_not_not_path (p @ s)`!
        # Use `hcomp` on `Bool` for the square `(r, k)`! Or even simpler: for `t : Bool`, `not (not x)` has path `bool_not_not_path x`.
        # At `(r, k)`: we want `h(r, k) : Bool` with:
        #   - `k = 0`: `not (q(r))` where `q(r) = not (p @ ~r)`
        #   - `k = 1`: `a`
        #   - `r = 0`: `a` (since `bool_not_not_path a` is `refl` once we split `a`!)
        #   - `r = 1`: `p @ k`
        # Take `h(r, k) = hcomp Bool (k=0 \/ k=1 \/ r=0 \/ r=1) (s. [k=0 -> bool_not_not_path (p @ ~r) @ ~s | k=1 -> a | r=0 -> a | r=1 -> p @ k]) (p @ (~r \/ k))`!
        # Wait: check cap at `s = 0`!
        #   - `k = 0`: `bool_not_not_path (p @ ~r) @ 1 = p @ ~r` == `p @ (~r \/ 0)`! MATCH!
        #   - `k = 1`: `a` == `p @ (~r \/ 1) = p @ 1 = a`! MATCH!
        #   - `r = 0`: `a` == `p @ (1 \/ k) = p @ 1 = a`! MATCH!
        #   - `r = 1`: `p @ k` == `p @ (0 \/ k) = p @ k`! MATCH!
        # Check boundary at `s = 1`!
        #   - `k = 0`: `bool_not_not_path (p @ ~r) @ 0 = not (not (p @ ~r)) = not (q(r))`! MATCH!
        #   - `k = 1`: `a`! MATCH!
        #   - `r = 0`: `a` == `refl a @ k`! (Wait: need `center.snd = refl a`, which holds once we split `a` by `bool_rec`!)
        #   - `r = 1`: `p @ k`! MATCH!
        # Check pairwise overlaps in the 4-branch system!
        #   - `k=0 /\ r=0`: `bool_not_not_path (p @ 1) @ ~s = bool_not_not_path a @ ~s` == `a` (when `a` is split to `false`/`true`, `bool_not_not_path a = refl a`!)
        #   - `k=0 /\ r=1`: `bool_not_not_path (p @ 0) @ ~s = bool_not_not_path (not t) @ ~s` == `not t = p @ 0` (when `t` is split to `false`/`true`!)
        #   - `k=1 /\ r=0`: `a == a`!
        #   - `k=1 /\ r=1`: `a == p @ 1 = a`!
        #   - `k=0 /\ k=1` and `r=0 /\ r=1`: Bot!
        # THAT'S 100% EXACT AND CONSTRUCTIVE BY SPLITTING `a` AND `t` WITH `bool_rec`!!
        def _contr_for_a(a_lit: Expr) -> Expr:
            fty_a = fiber(bt, bt, nf, a_lit)
            na_lit = B.app(nf, a_lit)
            ctr_a = B.pair(fty_a, na_lit, refl_path(bt, a_lit))

            def _contr_for_t(t_lit: Expr) -> Expr:
                return B.lam(
                    "p",
                    path_const(bt, B.app(nf, t_lit), a_lit),
                    lambda p: plam(
                        "r",
                        fty_a,
                        lambda r: B.pair(
                            fty_a,
                            B.app(nf, papp(p, irev(r))),
                            plam(
                                "k",
                                bt,
                                lambda k: hcomp(
                                    bt,
                                    for_(for_(feq0(k), feq1(k)), for_(feq0(r), feq1(r))),
                                    "s",
                                    lambda s: sys_(
                                        bt,
                                        (
                                            (feq0(k), papp(bool_not_not_path(papp(p, irev(r))), irev(s))),
                                            (feq1(k), a_lit),
                                            (feq0(r), a_lit),
                                            (feq1(r), papp(p, k)),
                                        ),
                                    ),
                                    papp(p, imax(irev(r), k)),
                                ),
                            ),
                        ),
                    ),
                )

            mot_t = B.lam(
                "t",
                bt,
                lambda t: B.pi(
                    "p",
                    path_const(bt, B.app(nf, t), a_lit),
                    lambda p: path_const(fty_a, ctr_a, B.pair(fty_a, t, p)),
                ),
            )
            contr_a = B.lam(
                "fib",
                fty_a,
                lambda fib: B.app(
                    B.bool_rec(mot_t, _contr_for_t(B.false_v()), _contr_for_t(B.true_v()), B.fst(fib)),
                    B.snd(fib),
                ),
            )
            return B.pair(is_contr(fty_a), ctr_a, contr_a)

        mot_a = B.lam("x", bt, lambda x: is_contr(fiber(bt, bt, nf, x)))
        return B.bool_rec(mot_a, _contr_for_a(B.false_v()), _contr_for_a(B.true_v()), a)

    return B.pair(equiv(bt, bt), nf, B.lam("a", bt, _mk_contr))


def sym_path(ty: Expr, a: Expr, b: Expr, p: Expr) -> Expr:
    return plam("i", ty, lambda i: papp(p, irev(i)))


def comp_path(ty: Expr, a: Expr, b: Expr, c: Expr, p: Expr, q: Expr) -> Expr:
    return plam(
        "i",
        ty,
        lambda i: hcomp(
            ty,
            for_(feq0(i), feq1(i)),
            "j",
            lambda j: sys_(ty, ((feq0(i), a), (feq1(i), papp(q, j)))),
            papp(p, i),
        ),
    )


def funext_term(a_ty: Expr, b_fam: Expr, f: Expr, g: Expr, h: Expr) -> Expr:
    """Constructive `FunExt`: `(Π x, Path (B x) (f x) (g x)) -> Path (Π x, B x) f g`."""
    pi_ty = B.pi("x", a_ty, lambda x: B.app(b_fam, x))
    return plam("i", pi_ty, lambda i: B.lam("x", a_ty, lambda x: papp(B.app(h, x), i)))


def s1_type() -> Expr:
    """Circle `S^1` as Pushout of `Unit <- Bool -> Unit` (with `inl tt = base`, `inr tt = south`,
    or `Pushout Unit Unit Bool (_. tt) (_. tt)` where `loop = push false · (push true)^-1`)."""
    const_tt = B.lam("_", B.bool_t(), lambda _: B.tt())
    return pushout(B.unit(), B.unit(), B.bool_t(), const_tt, const_tt)


def s1_base() -> Expr:
    return po_inl(s1_type(), B.tt())


def s1_loop() -> Expr:
    """Non-trivial loop `Path S^1 base base := push false · (push true)^-1`."""
    s1 = s1_type()
    p_false = plam("i", s1, lambda i: po_push(s1, B.false_v(), i))
    p_true_inv = plam("i", s1, lambda i: po_push(s1, B.true_v(), irev(i)))
    return comp_path(s1, s1_base(), po_inr(s1, B.tt()), s1_base(), p_false, p_true_inv)


def stream_type(a_ty: Expr) -> Expr:
    """Infinite Stream of `A` as `IM(Unit, _. A, _. _. Unit, _. _. _. tt, tt)`."""
    return im(
        B.unit(),
        B.lam("_", B.unit(), lambda _: a_ty),
        B.lam("_", B.unit(), lambda _: B.lam("_", a_ty, lambda _: B.unit())),
        B.lam("_", B.unit(), lambda _: B.lam("_", a_ty, lambda _: B.lam("_", B.unit(), lambda _: B.tt()))),
        B.tt(),
    )


# ---------------------------------------------------------------------------
# Deduplicating Cubical DAG Compiler & `CubicalSlabBuilder`
# ---------------------------------------------------------------------------

def _compile_cubical_dag(
    root_exprs: Sequence[Expr],
    slice_interner: B._SliceArenaInterner,
    *,
    use_inline: bool = True,
) -> Tuple[Tuple[M.DagNode, ...], Tuple[int, ...]]:
    """Compile Module A + B Expr roots into a deduplicated topological DagNode tuple."""
    nodes: List[M.DagNode] = []
    intern_map: Dict[M.DagNode, int] = {}

    def _emit_local(dag_node: M.DagNode) -> int:
        idx = intern_map.get(dag_node)
        if idx is not None:
            return idx
        idx = len(nodes)
        nodes.append(dag_node)
        intern_map[dag_node] = idx
        return idx

    def _compile_ref(
        e: Expr,
        depth_map: Dict[int, int],
        depth: int,
        idepth_map: Dict[int, int],
        idepth: int,
        *,
        force_local: bool,
    ) -> M.TermRef:
        if e.kind == "bvar":
            if e.binder_id not in depth_map:
                raise ValueError(f"Escaping bound term var {e.binder_name!r} (id={e.binder_id})")
            db_idx = depth - 1 - depth_map[e.binder_id]
            if use_inline and not force_local and db_idx < M.INLINE_VAR_MAX:
                return M.TermRef.inline_var(db_idx)
            return M.TermRef.local(_emit_local(M.DagNode(M.OP_VAR, (), db_idx)))

        if e.kind == "ibvar":
            if e.binder_id not in idepth_map:
                raise ValueError(f"Escaping bound ivar {e.binder_name!r} (id={e.binder_id})")
            dim_idx = idepth - 1 - idepth_map[e.binder_id]
            return M.TermRef.local(_emit_local(M.DagNode(MC.OP_IVAR, (), dim_idx)))

        if e.kind == "raw_var":
            db_idx = int(e.payload)
            if use_inline and not force_local and db_idx < M.INLINE_VAR_MAX:
                return M.TermRef.inline_var(db_idx)
            return M.TermRef.local(_emit_local(M.DagNode(M.OP_VAR, (), db_idx)))

        if e.kind == "raw_ivar":
            return M.TermRef.local(_emit_local(M.DagNode(MC.OP_IVAR, (), int(e.payload))))

        if e.kind == "const":
            imp_idx, levels = e.payload
            if use_inline and not force_local and len(levels) == 0:
                return M.TermRef.imp(imp_idx)
            return M.TermRef.local(_emit_local(M.DagNode(M.OP_CONST, (), (imp_idx, levels))))

        if e.kind == "slice_words":
            w_off, w_len = slice_interner.intern(e.payload)
            return M.TermRef.local(_emit_local(M.DagNode(M.OP_WORD_SLICE_LIT, (), (w_off, w_len))))

        if use_inline and not force_local and not e.args and e.op in M.OPCODE_TO_INLINE_PRIM:
            return M.TermRef.inline_prim(M.OPCODE_TO_INLINE_PRIM[e.op])

        sp = MC.CUBICAL_OP_SPECS[e.op]
        child_refs: List[M.TermRef] = []
        for c_idx, ch in enumerate(e.args):
            dmap = depth_map
            d = depth
            idmap = idepth_map
            id_d = idepth
            if c_idx in sp.bind_slots:
                dmap = dict(depth_map)
                dmap[e.binder_id] = depth
                d = depth + 1
            if c_idx in sp.ivar_bind_slots:
                idmap = dict(idepth_map)
                idmap[e.binder_id] = idepth
                id_d = idepth + 1
            child_refs.append(_compile_ref(ch, dmap, d, idmap, id_d, force_local=False))

        nd = M.DagNode(e.op, tuple(child_refs), e.payload)
        return M.TermRef.local(_emit_local(nd))

    root_indices: List[int] = []
    for rexp in root_exprs:
        ref = _compile_ref(rexp, {}, 0, {}, 0, force_local=True)
        assert ref.tag == M.REF_LOCAL
        root_indices.append(ref.val)
    return (tuple(nodes), tuple(root_indices))


class CubicalSlabBuilder:
    """High-level builder for SLIR v3.4 Module A + Module B (`CAP_CUBICAL_I`) `.slab` artifacts."""

    def __init__(
        self,
        *,
        use_inline: bool = True,
        slab_caps: int = MC.CAP_CUBICAL_I,
        default_item_caps: Optional[int] = None,
    ) -> None:
        self._use_inline = use_inline
        self._slab_caps = slab_caps
        self._default_item_caps = slab_caps if default_item_caps is None else default_item_caps
        self._slices = B._SliceArenaInterner()
        self._imports: List[M.ImportSigSpec] = []
        self._import_handles: List[ImportHandle] = []
        self._items: List[M.ItemSpec] = []
        self._item_names: List[str] = []

    def add_import_thm(
        self,
        type_expr: Expr,
        *,
        univ_arity: int = 0,
        max_rank: Optional[int] = None,
        prelude_tier0: bool = False,
        caps: Optional[int] = None,
        axiom_mask: int = 0,
        validate_dag: bool = True,
    ) -> ImportHandle:
        use_caps = self._default_item_caps if caps is None else caps
        nodes, (troot,) = _compile_cubical_dag((type_expr,), self._slices, use_inline=self._use_inline)
        imp_refs = (
            MC.validate_cubical_dag(nodes, (troot,), len(self._imports))
            if validate_dag
            else set()
        )
        min_rank = M.compute_item_rank(imp_refs, self._imports)
        rank = min_rank if max_rank is None else max_rank
        cids = [im.cid for im in self._imports]
        hashes = MC.compute_cubical_canon_hashes(nodes, cids, self._slices.words_tuple())
        cid = M.compute_claim_cid(use_caps, axiom_mask, univ_arity, hashes[troot])
        kf = M.KIND_THM | (M.KIND_FLAG_PRELUDE_TIER0 if prelude_tier0 else 0)
        idx = len(self._imports)
        self._imports.append(
            M.ImportSigSpec(cid, use_caps, axiom_mask, rank, univ_arity, kf, nodes, troot, None)
        )
        handle = ImportHandle(idx, cid, M.KIND_THM, univ_arity, rank)
        self._import_handles.append(handle)
        return handle

    def add_import_def(
        self,
        type_expr: Expr,
        body_expr: Expr,
        *,
        univ_arity: int = 0,
        max_rank: Optional[int] = None,
        prelude_tier0: bool = False,
        caps: Optional[int] = None,
        axiom_mask: int = 0,
        validate_dag: bool = True,
    ) -> ImportHandle:
        use_caps = self._default_item_caps if caps is None else caps
        nodes, (troot, broot) = _compile_cubical_dag(
            (type_expr, body_expr), self._slices, use_inline=self._use_inline
        )
        imp_refs = (
            MC.validate_cubical_dag(nodes, (troot, broot), len(self._imports))
            if validate_dag
            else set()
        )
        min_rank = M.compute_item_rank(imp_refs, self._imports)
        rank = min_rank if max_rank is None else max_rank
        cids = [im.cid for im in self._imports]
        hashes = MC.compute_cubical_canon_hashes(nodes, cids, self._slices.words_tuple())
        cid = M.compute_def_cid(use_caps, axiom_mask, univ_arity, hashes[troot], hashes[broot])
        kf = M.KIND_DEF | (M.KIND_FLAG_PRELUDE_TIER0 if prelude_tier0 else 0)
        idx = len(self._imports)
        self._imports.append(
            M.ImportSigSpec(cid, use_caps, axiom_mask, rank, univ_arity, kf, nodes, troot, broot)
        )
        handle = ImportHandle(idx, cid, M.KIND_DEF, univ_arity, rank)
        self._import_handles.append(handle)
        return handle

    def add_thm(
        self,
        type_expr: Expr,
        proof_expr: Expr,
        *,
        univ_arity: int = 0,
        name: str = "",
        caps: Optional[int] = None,
        axiom_mask: int = 0,
        use_inline: Optional[bool] = None,
    ) -> int:
        use_caps = self._default_item_caps if caps is None else caps
        inline_flag = self._use_inline if use_inline is None else use_inline
        nodes, (troot, broot) = _compile_cubical_dag(
            (type_expr, proof_expr), self._slices, use_inline=inline_flag
        )
        idx = len(self._items)
        self._items.append(
            M.ItemSpec(M.KIND_THM, univ_arity, use_caps, axiom_mask, nodes, troot, broot)
        )
        self._item_names.append(name or f"thm_{idx}")
        return idx

    def add_def(
        self,
        type_expr: Expr,
        body_expr: Expr,
        *,
        univ_arity: int = 0,
        name: str = "",
        caps: Optional[int] = None,
        axiom_mask: int = 0,
        use_inline: Optional[bool] = None,
    ) -> int:
        use_caps = self._default_item_caps if caps is None else caps
        inline_flag = self._use_inline if use_inline is None else use_inline
        nodes, (troot, broot) = _compile_cubical_dag(
            (type_expr, body_expr), self._slices, use_inline=inline_flag
        )
        idx = len(self._items)
        self._items.append(
            M.ItemSpec(M.KIND_DEF, univ_arity, use_caps, axiom_mask, nodes, troot, broot)
        )
        self._item_names.append(name or f"def_{idx}")
        return idx

    def build(
        self,
        *,
        validate_dags: bool = True,
        allow_open_ivar: bool = False,
        raw_item_dags: Optional[Sequence[Optional[bytes]]] = None,
    ) -> BuiltSlab:
        ws = self._slices.words_tuple()
        zone_a, merkle = MC.encode_cubical_zone_a(
            self._items,
            self._imports,
            ws,
            slab_caps=self._slab_caps,
            raw_item_dags=raw_item_dags,
        )
        cids = [im.cid for im in self._imports]
        item_infos: List[BuiltItemInfo] = []
        for idx, m in enumerate(self._items):
            if validate_dags:
                imp_refs = MC.validate_cubical_dag(
                    m.nodes, (m.type_root, m.body_root), idx, allow_open_ivar=allow_open_ivar
                )
                rank = M.compute_item_rank(imp_refs, self._imports)
                hashes = MC.compute_cubical_canon_hashes(m.nodes, cids, ws)
                if m.kind_flags == M.KIND_THM:
                    cid = M.compute_claim_cid(m.caps, m.axiom_mask, m.univ_arity, hashes[m.type_root])
                    pcid: Optional[bytes] = M.compute_proof_cid(cid, rank, hashes[m.body_root])
                else:
                    cid = M.compute_def_cid(
                        m.caps, m.axiom_mask, m.univ_arity, hashes[m.type_root], hashes[m.body_root]
                    )
                    pcid = None
            else:
                rank = 0
                cid = b"\x00" * 32
                pcid = None
            item_infos.append(
                BuiltItemInfo(
                    item_idx=idx,
                    kind=m.kind_flags,
                    name=self._item_names[idx],
                    cid=cid,
                    proof_cid=pcid,
                    rank=rank,
                    univ_arity=m.univ_arity,
                    node_count=len(m.nodes),
                )
            )
        return BuiltSlab(
            slab_bytes=zone_a,
            zone_a_len=len(zone_a),
            content_merkle_root=merkle,
            imports=tuple(self._import_handles),
            items=tuple(item_infos),
        )
