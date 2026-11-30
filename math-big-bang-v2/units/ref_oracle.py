"""Independent Clean-Room Semantic Reference Oracle (`v3-ref-oracle`) for Module A.

Clean-Sheet Master Plan v3.3 (`2LTT-Silicon` x `SILICON-GENESIS`), Phase 1B.
Implements all 140 `R-*` rules of `spec/2LTT-SILICON-A.md` and `spec/SLIR-v3.md` via:
1. Python arbitrary-precision big-`int` arithmetic (zero fixed-width 64-bit wraparound).
2. Locally-nameless capture-avoiding small-step syntactic substitution & WHNF reduction
   (zero closure NbE, zero `ClosLamCod` environments, zero `SilVM-0` ground fast-path loops:
   `silvm_exec` and `silvm_step` reduce purely via binary halving + branch-free symbolic ISA).
3. 100% zero-float Cert-Plane AST compliance (no `float`, no `/`, no negative `pow`, no timers).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

try:
    from units import slir_v3 as _w
except ImportError:
    import slir_v3 as _w  # type: ignore[no-redef]

Level, TermRef, DagNode = _w.Level, _w.TermRef, _w.DagNode
W64_MOD, W64_MASK, IMM38_MASK, SLICE_CAP = 1 << 64, (1 << 64) - 1, (1 << 38) - 1, 1 << 21
CAP_NBE_STEPS, CAP_ARENA_SLOTS, CAP_STACK_DEPTH = 1 << 24, 1 << 22, 4096
CAP_LIVE_SLICE_WORDS, CAP_SLAB_VM_STEPS = 1 << 23, 1 << 30
STAGE_F, STAGE_S = 0, 1

SILVM_UNUSED_MASKS: Tuple[int, ...] = (
    0x0000003FFFFFFFFF, 0x0000003FFFFFFFFF, 0x000003FFFFFFFFFF, 0x000003FFFFFFFFFF,
    0x003C3FFFFFFFFFFF, 0x003C03FFFFFFFFFF, 0x003C03FFFFFFFFFF, 0x003C03FFFFFFFFFF,
    0x003C03FFFFFFFFFF, 0x003C03FFFFFFFFFF, 0x003C003FFFFFFFFF, 0x003C03FFFFFFFFFF,
    0x003C03FFFFFFFFFF, 0x003C3FFFFFFFFFFF, 0x003C3FFFFFFFFFFF, 0x03FC03FFFFFFFFFF,
    0x003FFFFFFFFFFFFF, 0x003FFFFFFFFFFFFF, 0x003FFFC000000000, 0x03FC3FC000000000,
    0x03FFFFFFFFFFFFFF,
)
PRIM0_OPS: Set[int] = {
    _w.OP_EMPTY, _w.OP_UNIT, _w.OP_TT, _w.OP_BOOL, _w.OP_FALSE, _w.OP_TRUE,
    _w.OP_NAT, _w.OP_ZERO, _w.OP_WORD64, _w.OP_WORD_SLICE, _w.OP_VM_STATE,
}
ALU_BOOL_OPS: Set[int] = {_w.OP_W64_EQ, _w.OP_W64_LT, _w.OP_W64_BIT}
BIND1_TAGS: Set[str] = {"Pi", "Lam", "Sigma"}
CANON_HEAD_TAGS: Set[str] = {
    "Sort", "Pi", "Lam", "Sigma", "Pair", "Lift", "LiftIntro", "Prim0", "Succ",
    "IW", "Sup", "IdF", "ReflF", "EqS", "ReflS", "W64Lit", "SliceLit", "MkVMState",
}
INLINE_ARENA_TAGS: Set[str] = {"BVar", "Prim0", "W64Lit", "SliceLit"}


class OracleError(Exception):
    def __init__(self, phase: str, code_id: int, item_idx: int, node_idx: int, detail: str = "") -> None:
        super().__init__(f"ERR {phase} {code_id} {item_idx} {node_idx}: {detail}")
        self.phase, self.code_id, self.item_idx, self.node_idx, self.detail = phase, code_id, item_idx, node_idx, detail

    @property
    def exit_code(self) -> int:
        return 3 if self.phase == "IO" else (2 if self.phase == "BUDGET" else 1)


def _req(cond: bool, phase: str, code: int, m: int = 0, n: int = 0, msg: str = "") -> None:
    if not cond:
        raise OracleError(phase, code, m, n, msg)


class Term:
    __slots__ = ("tag", "args", "extra", "_whnf_lazy", "_whnf_full")

    def __init__(self, tag: str, args: Tuple["Term", ...] = (), extra: Any = None) -> None:
        self.tag, self.args, self.extra = tag, args, extra
        self._whnf_lazy: Optional["Term"] = None
        self._whnf_full: Optional["Term"] = None


T_EMPTY, T_UNIT, T_TT = Term("Prim0", (), _w.OP_EMPTY), Term("Prim0", (), _w.OP_UNIT), Term("Prim0", (), _w.OP_TT)
T_BOOL, T_FALSE, T_TRUE = Term("Prim0", (), _w.OP_BOOL), Term("Prim0", (), _w.OP_FALSE), Term("Prim0", (), _w.OP_TRUE)
T_NAT, T_ZERO = Term("Prim0", (), _w.OP_NAT), Term("Prim0", (), _w.OP_ZERO)
T_WORD64, T_WORD_SLICE, T_VM_STATE = Term("Prim0", (), _w.OP_WORD64), Term("Prim0", (), _w.OP_WORD_SLICE), Term("Prim0", (), _w.OP_VM_STATE)
L_ZERO = Level.const(0)
T_SORT_F0, T_SORT_S0 = Term("Sort", (), (STAGE_F, L_ZERO)), Term("Sort", (), (STAGE_S, L_ZERO))
PRIM0_SINGLETONS: Dict[int, Term] = {
    _w.OP_EMPTY: T_EMPTY, _w.OP_UNIT: T_UNIT, _w.OP_TT: T_TT, _w.OP_BOOL: T_BOOL,
    _w.OP_FALSE: T_FALSE, _w.OP_TRUE: T_TRUE, _w.OP_NAT: T_NAT, _w.OP_ZERO: T_ZERO,
    _w.OP_WORD64: T_WORD64, _w.OP_WORD_SLICE: T_WORD_SLICE, _w.OP_VM_STATE: T_VM_STATE,
}
SLICE_SIGS: Dict[int, Tuple[Tuple[Term, ...], Term]] = {
    _w.OP_SLICE_LEN: ((T_WORD_SLICE,), T_WORD64),
    _w.OP_SLICE_GET: ((T_WORD_SLICE, T_WORD64), T_WORD64),
    _w.OP_SLICE_SET: ((T_WORD_SLICE, T_WORD64, T_WORD64), T_WORD_SLICE),
    _w.OP_SLICE_ZERO: ((T_WORD64,), T_WORD_SLICE),
}


def _is_prim0(t: Term, op: int) -> bool:
    return t.tag == "Prim0" and t.extra == op


def _prim0_type(op: int) -> Term:
    return T_UNIT if op == _w.OP_TT else (T_BOOL if op in (_w.OP_FALSE, _w.OP_TRUE) else (T_NAT if op == _w.OP_ZERO else T_SORT_F0))


class VerifiedImport:
    __slots__ = ("kind", "univ_arity", "caps", "axiom_mask", "max_rank", "cid", "type_term", "body_term")

    def __init__(self, kind: int, ua: int, caps: int, ax: int, max_rank: int, cid: bytes, ty: Term, body: Optional[Term]) -> None:
        self.kind, self.univ_arity, self.caps, self.axiom_mask = kind, ua, caps, ax
        self.max_rank, self.cid, self.type_term, self.body_term = max_rank, cid, ty, body


class EvalCtx:
    __slots__ = (
        "imports", "word_slices", "ictx_len", "item_idx", "cur_node_idx", "nbe_steps",
        "arena_slots", "stack_depth", "live_slice_words", "slab_vm_steps",
        "tmp_fvar_seq", "in_ground_exec", "exec_mutated_mem", "closed_vm_res",
    )

    def __init__(self, imports: Sequence[VerifiedImport], word_slices: Tuple[int, ...], ictx_len: int = 0) -> None:
        self.imports, self.word_slices, self.ictx_len = imports, word_slices, ictx_len
        self.item_idx = self.cur_node_idx = 0
        self.nbe_steps = self.arena_slots = self.stack_depth = self.live_slice_words = self.slab_vm_steps = 0
        self.tmp_fvar_seq = -1
        self.in_ground_exec = self.exec_mutated_mem = False
        self.closed_vm_res: Dict[int, Tuple[Term, Tuple[int, int, Tuple[int, ...], Tuple[int, ...]]]] = {}

    def reset_for_unit(self, unit_idx: int) -> None:
        self.item_idx, self.cur_node_idx = unit_idx, 0
        self.nbe_steps = self.arena_slots = self.stack_depth = self.live_slice_words = 0
        self.in_ground_exec = self.exec_mutated_mem = False
        self.closed_vm_res.clear()

    def step(self, n: int = 1) -> None:
        self.nbe_steps += n
        _req(self.nbe_steps <= CAP_NBE_STEPS, "BUDGET", 801, self.item_idx, self.cur_node_idx)

    def alloc(self, n: int = 1) -> None:
        self.arena_slots += n
        _req(self.arena_slots <= CAP_ARENA_SLOTS, "BUDGET", 802, self.item_idx, self.cur_node_idx)

    def push_stack(self) -> None:
        self.stack_depth += 1
        _req(self.stack_depth <= CAP_STACK_DEPTH, "BUDGET", 803, self.item_idx, self.cur_node_idx)

    def pop_stack(self) -> None:
        self.stack_depth -= 1

    def charge_slice_words(self, words: int) -> None:
        self.live_slice_words += words
        _req(self.live_slice_words <= CAP_LIVE_SLICE_WORDS, "BUDGET", 804, self.item_idx, self.cur_node_idx)

    def charge_vm_step(self) -> None:
        self.slab_vm_steps += 1
        _req(self.slab_vm_steps <= CAP_SLAB_VM_STEPS, "BUDGET", 805, self.item_idx, self.cur_node_idx)

    def mk(self, tag: str, args: Tuple[Term, ...] = (), extra: Any = None) -> Term:
        if tag == "Prim0":
            return PRIM0_SINGLETONS[extra]
        if tag not in INLINE_ARENA_TAGS:
            self.alloc(1)
        return Term(tag, args, extra)

    def fresh_fvar(self, lvl_id: int, ty: Term) -> Term:
        self.alloc(1)
        return Term("FVar", (), (lvl_id, ty))

    def fresh_tmp_fvar(self, ty: Term) -> Tuple[int, Term]:
        fid = self.tmp_fvar_seq
        self.tmp_fvar_seq -= 1
        return fid, self.fresh_fvar(fid, ty)


def open_term(ctx: EvalCtx, t: Term, sub: Term, depth: int = 0) -> Term:
    if t.tag == "BVar":
        return sub if t.extra == depth else t
    if not t.args:
        return t
    is_b = t.tag in BIND1_TAGS
    na = tuple(open_term(ctx, ch, sub, depth + 1 if (is_b and i == 1) else depth) for i, ch in enumerate(t.args))
    return t if all(a is b for a, b in zip(na, t.args)) else ctx.mk(t.tag, na, None if t.tag in ("SilvmStep", "SilvmExec") else t.extra)


def close_fvar(ctx: EvalCtx, t: Term, target_fid: int, depth: int = 0) -> Term:
    if t.tag == "FVar":
        return Term("BVar", (), depth) if t.extra[0] == target_fid else t
    if not t.args:
        return t
    is_b = t.tag in BIND1_TAGS
    na = tuple(close_fvar(ctx, ch, target_fid, depth + 1 if (is_b and i == 1) else depth) for i, ch in enumerate(t.args))
    return t if all(a is b for a, b in zip(na, t.args)) else ctx.mk(t.tag, na, None if t.tag in ("SilvmStep", "SilvmExec") else t.extra)


def _lvl_op(ctx: EvalCtx, fn: Callable[[], Level]) -> Level:
    try:
        return fn()
    except ValueError as exc:
        raise OracleError("INFER", 601, ctx.item_idx, ctx.cur_node_idx, str(exc)) from exc


def subst_levels_term(ctx: EvalCtx, t: Term, env_levels: Sequence[Level]) -> Term:
    na = tuple(subst_levels_term(ctx, ch, env_levels) for ch in t.args)
    tag, ex, new_ex = t.tag, t.extra, t.extra
    sub = lambda lv: _lvl_op(ctx, lambda: lv.subst(env_levels))
    if tag in ("ConstDef", "ConstThm"):
        new_ex = (ex[0], tuple(sub(lv) for lv in ex[1]))
    elif tag == "Sort":
        new_ex = (ex[0], sub(ex[1]))
    elif tag in ("Lift", "LiftIntro"):
        new_ex = (sub(ex[0]), sub(ex[1]))
    elif tag in ("IW", "IWRec", "IWMapIH", "IWMapInf"):
        new_ex = (ex[0],) + tuple(sub(lv) for lv in ex[1:])
    elif tag in ("SilvmStep", "SilvmExec"):
        new_ex = None
    return t if (all(a is b for a, b in zip(na, t.args)) and new_ex == ex) else ctx.mk(tag, na, new_ex)


def _mk_b(ctx: EvalCtx, tag: str, dom: Term, fn: Callable[[Term], Term]) -> Term:
    fid, fv = ctx.fresh_tmp_fvar(dom)
    return ctx.mk(tag, (dom, close_fvar(ctx, fn(fv), fid)))


def _mk_pi(ctx: EvalCtx, dom: Term, fn: Callable[[Term], Term]) -> Term:
    return _mk_b(ctx, "Pi", dom, fn)


def _mk_lam(ctx: EvalCtx, dom: Term, fn: Callable[[Term], Term]) -> Term:
    return _mk_b(ctx, "Lam", dom, fn)


def _mk_sigma(ctx: EvalCtx, dom: Term, fn: Callable[[Term], Term]) -> Term:
    return _mk_b(ctx, "Sigma", dom, fn)


def _app(ctx: EvalCtx, f: Term, *xs: Term) -> Term:
    for x in xs:
        f = ctx.mk("App", (f, x))
    return f


def _w64(v: int) -> Term:
    assert 0 <= v < W64_MOD
    return Term("W64Lit", (), v)


def _bool_rec_c(ctx: EvalCtx, out_ty: Term, f_br: Term, t_br: Term, cond: Term) -> Term:
    return ctx.mk("BoolRec", (_mk_lam(ctx, T_BOOL, lambda _: out_ty), f_br, t_br, cond))


# ---------------------------------------------------------------------------
# Big-Int 64-Bit ALU & Hybrid `IW` Syntactic Macros
# ---------------------------------------------------------------------------

def _clmul_128(a: int, b: int) -> int:
    prod, x, s = 0, a, 0
    while x:
        if x & 1:
            prod ^= b << s
        x >>= 1
        s += 1
    return prod


def _eval_alu_bigint(op: int, v: Sequence[int]) -> Term:
    if op == _w.OP_W64_CLZ:
        return _w64(64 if v[0] == 0 else 64 - v[0].bit_length())
    a, b = v[0], v[1]
    c = v[2] if len(v) > 2 else 0
    if op in ALU_BOOL_OPS:
        ok = (a == b) if op == _w.OP_W64_EQ else ((a < b) if op == _w.OP_W64_LT else (b < 64 and ((a >> b) & 1) == 1))
        return T_TRUE if ok else T_FALSE
    tbl: Dict[int, int] = {
        _w.OP_W64_ADD_LO: (a + b + (c & 1)) & W64_MASK,
        _w.OP_W64_ADD_COUT: 1 if (a + b + (c & 1)) >= W64_MOD else 0,
        _w.OP_W64_SUB_LO: (a - b - (c & 1)) & W64_MASK,
        _w.OP_W64_SUB_BOUT: 1 if a < (b + (c & 1)) else 0,
        _w.OP_W64_MUL_LO: (a * b) & W64_MASK,
        _w.OP_W64_MUL_HI: (a * b) >> 64,
        _w.OP_W64_CLMUL_LO: _clmul_128(a, b) & W64_MASK,
        _w.OP_W64_CLMUL_HI: _clmul_128(a, b) >> 64,
        _w.OP_W64_SHL: 0 if b >= 64 else ((a << b) & W64_MASK),
        _w.OP_W64_SHR: 0 if b >= 64 else (a >> b),
        _w.OP_W64_AND: a & b,
        _w.OP_W64_OR: a | b,
        _w.OP_W64_XOR: a ^ b,
        _w.OP_W64_CMOV: b if a != 0 else c,
    }
    return _w64(tbl[op])


def _unit_at(ctx: EvalCtx, stage: int, u: Level) -> Term:
    return ctx.mk("Lift", (T_UNIT if stage == STAGE_F else ctx.mk("EqS", (T_UNIT, T_TT, T_TT)),), (L_ZERO, u))


def _tt_at(ctx: EvalCtx, stage: int, u: Level) -> Term:
    return ctx.mk("LiftIntro", (T_UNIT, T_TT) if stage == STAGE_F else (ctx.mk("EqS", (T_UNIT, T_TT, T_TT)), ctx.mk("ReflS", (T_UNIT, T_TT))), (L_ZERO, u))


def _children_fin_at(ctx: EvalCtx, iw_m: Tuple[Any, ...], w_t: Tuple[Term, ...], r_fn: Term, n_t: Term) -> Term:
    stage, _ua, _ub, u_w = iw_m
    wn = whnf_full(ctx, n_t)
    if _is_prim0(wn, _w.OP_ZERO):
        return _unit_at(ctx, stage, u_w)
    if wn.tag == "Succ":
        m = wn.args[0]
        rest = _children_fin_at(ctx, iw_m, w_t, r_fn, m)
        return _mk_sigma(ctx, ctx.mk("IW", w_t + (_app(ctx, r_fn, m),), iw_m), lambda _: rest)
    _lvl_op(ctx, u_w.succ)
    sw = ctx.mk("Sort", (), (stage, u_w))
    st = _mk_lam(ctx, T_NAT, lambda m: _mk_lam(ctx, sw, lambda acc: _mk_sigma(ctx, ctx.mk("IW", w_t + (_app(ctx, r_fn, m),), iw_m), lambda _: acc)))
    return ctx.mk("NatRec", (_mk_lam(ctx, T_NAT, lambda _: sw), _unit_at(ctx, stage, u_w), st, wn))


def _children_fin(ctx: EvalCtx, iw_m: Tuple[Any, ...], w_t: Tuple[Term, ...], i_t: Term, a_t: Term) -> Term:
    return _children_fin_at(ctx, iw_m, w_t, _app(ctx, w_t[3], i_t, a_t), _app(ctx, w_t[2], i_t, a_t))


def _children_inf_m(ctx: EvalCtx, iw_m: Tuple[Any, ...], w_t: Tuple[Term, ...], i_t: Term, a_t: Term, b0: Term) -> Term:
    stage, _ua, _ub, u_w = iw_m
    wb = whnf_full(ctx, b0)
    if _is_prim0(wb, _w.OP_FALSE):
        return _unit_at(ctx, stage, u_w)
    t_br = _mk_pi(ctx, _app(ctx, w_t[5], i_t, a_t), lambda b: ctx.mk("IW", w_t + (_app(ctx, w_t[6], i_t, a_t, b),), iw_m))
    if _is_prim0(wb, _w.OP_TRUE):
        return t_br
    _lvl_op(ctx, u_w.succ)
    return _bool_rec_c(ctx, ctx.mk("Sort", (), (stage, u_w)), _unit_at(ctx, stage, u_w), t_br, wb)


def _children_inf(ctx: EvalCtx, iw_m: Tuple[Any, ...], w_t: Tuple[Term, ...], i_t: Term, a_t: Term) -> Term:
    return _children_inf_m(ctx, iw_m, w_t, i_t, a_t, _app(ctx, w_t[4], i_t, a_t))


def _ih_fin_at(ctx: EvalCtx, iw_m: Tuple[Any, ...], w_t: Tuple[Term, ...], P: Term, w_l: Level, r_fn: Term, n_t: Term, cf: Term) -> Term:
    stage, _ua, _ub, u_w = iw_m
    wn = whnf_full(ctx, n_t)
    if _is_prim0(wn, _w.OP_ZERO):
        return _unit_at(ctx, stage, w_l)
    if wn.tag == "Succ":
        m = wn.args[0]
        tl = _ih_fin_at(ctx, iw_m, w_t, P, w_l, r_fn, m, ctx.mk("Snd", (cf,)))
        return _mk_sigma(ctx, _app(ctx, P, _app(ctx, r_fn, m), ctx.mk("Fst", (cf,))), lambda _: tl)
    _lvl_op(ctx, u_w.succ)
    _lvl_op(ctx, w_l.succ)
    sp = ctx.mk("Sort", (), (stage, w_l))
    mot = _mk_lam(ctx, T_NAT, lambda m: _mk_pi(ctx, _children_fin_at(ctx, iw_m, w_t, r_fn, m), lambda _: sp))
    zb = _mk_lam(ctx, _unit_at(ctx, stage, u_w), lambda _: _unit_at(ctx, stage, w_l))
    sb = _mk_lam(ctx, T_NAT, lambda m: _mk_lam(ctx, _mk_pi(ctx, _children_fin_at(ctx, iw_m, w_t, r_fn, m), lambda _: sp), lambda ih: _mk_lam(
        ctx, _children_fin_at(ctx, iw_m, w_t, r_fn, ctx.mk("Succ", (m,))),
        lambda c: _mk_sigma(ctx, _app(ctx, P, _app(ctx, r_fn, m), ctx.mk("Fst", (c,))), lambda _: _app(ctx, ih, ctx.mk("Snd", (c,)))),
    )))
    return _app(ctx, ctx.mk("NatRec", (mot, zb, sb, wn)), cf)


def _ih_inf_h(ctx: EvalCtx, iw_m: Tuple[Any, ...], w_t: Tuple[Term, ...], P: Term, wi_l: Level, i_t: Term, a_t: Term, hi: Term, ci: Term) -> Term:
    stage, _ua, _ub, u_w = iw_m
    wh = whnf_full(ctx, hi)
    if _is_prim0(wh, _w.OP_FALSE):
        return _unit_at(ctx, stage, wi_l)
    b_ia = _app(ctx, w_t[5], i_t, a_t)
    if _is_prim0(wh, _w.OP_TRUE):
        return _mk_pi(ctx, b_ia, lambda b: _app(ctx, P, _app(ctx, w_t[6], i_t, a_t, b), _app(ctx, ci, b)))
    _lvl_op(ctx, u_w.succ)
    _lvl_op(ctx, wi_l.succ)
    swi = ctx.mk("Sort", (), (stage, wi_l))
    mot = _mk_lam(ctx, T_BOOL, lambda b0: _mk_pi(ctx, _children_inf_m(ctx, iw_m, w_t, i_t, a_t, b0), lambda _: swi))
    fb = _mk_lam(ctx, _unit_at(ctx, stage, u_w), lambda _: _unit_at(ctx, stage, wi_l))
    tb = _mk_lam(ctx, _children_inf_m(ctx, iw_m, w_t, i_t, a_t, T_TRUE), lambda f: _mk_pi(ctx, b_ia, lambda b: _app(ctx, P, _app(ctx, w_t[6], i_t, a_t, b), _app(ctx, f, b))))
    return _app(ctx, ctx.mk("BoolRec", (mot, fb, tb, wh)), ci)


def _iw_step_ty(ctx: EvalCtx, iw_m: Tuple[Any, ...], w_t: Tuple[Term, ...], P: Term, w_l: Level, wi_l: Level) -> Term:
    return _mk_pi(ctx, w_t[0], lambda iv: _mk_pi(ctx, _app(ctx, w_t[1], iv), lambda av: _mk_pi(
        ctx, _children_fin(ctx, iw_m, w_t, iv, av), lambda cf: _mk_pi(
            ctx, _children_inf(ctx, iw_m, w_t, iv, av), lambda ci: _mk_pi(
                ctx, _ih_fin_at(ctx, iw_m, w_t, P, w_l, _app(ctx, w_t[3], iv, av), _app(ctx, w_t[2], iv, av), cf), lambda _: _mk_pi(
                    ctx, _ih_inf_h(ctx, iw_m, w_t, P, wi_l, iv, av, _app(ctx, w_t[4], iv, av), ci),
                    lambda _: _app(ctx, P, iv, ctx.mk("Sup", (ctx.mk("IW", w_t + (iv,), iw_m), av, cf, ci))),
                ),
            ),
        ),
    )))


# ---------------------------------------------------------------------------
# Small-Step Syntactic WHNF Reducer & Pure Symbolic SilVM-0
# ---------------------------------------------------------------------------

def _as_def_spine(t: Term) -> Optional[Tuple[int, Tuple[Level, ...], List[Term]]]:
    sp: List[Term] = []
    while t.tag == "App":
        sp.append(t.args[1])
        t = t.args[0]
    if t.tag == "ConstDef":
        sp.reverse()
        return t.extra[0], t.extra[1], sp
    return None


def _unfold_def(ctx: EvalCtx, imp_idx: int, lvls: Tuple[Level, ...], sp: Sequence[Term]) -> Term:
    ctx.step(1)
    body = ctx.imports[imp_idx].body_term
    assert body is not None
    return _app(ctx, subst_levels_term(ctx, body, lvls), *sp)


def _ground_vm_state(ctx: EvalCtx, st_t: Term) -> Optional[Tuple[int, int, Tuple[int, ...], Tuple[int, ...]]]:
    wst = whnf_full(ctx, st_t)
    if wst.tag != "MkVMState":
        return None
    w_mem = whnf_full(ctx, wst.args[18])
    if w_mem.tag != "SliceLit":
        return None
    w18: List[int] = []
    for k in range(18):
        wk = whnf_full(ctx, wst.args[k])
        if wk.tag != "W64Lit":
            return None
        w18.append(wk.extra)
    return w18[0], w18[1], tuple(w18[2:18]), w_mem.extra


def _reduce_silvm_step(ctx: EvalCtx, node: Term) -> Optional[Term]:
    cid: Optional[int] = node.extra
    if cid is not None and cid in ctx.closed_vm_res:
        return ctx.closed_vm_res[cid][0]
    prog, inp, st = node.args
    w_st = whnf_full(ctx, ctx.mk("VmProj", (st,), (_w.OP_VM_STATUS, 0)))
    if w_st.tag == "W64Lit" and w_st.extra != 0:
        if cid is not None and ctx.ictx_len == 0:
            wp, wi, gst = whnf_full(ctx, prog), whnf_full(ctx, inp), _ground_vm_state(ctx, st)
            if wp.tag == "SliceLit" and wi.tag == "SliceLit" and gst is not None:
                res_s = whnf_full(ctx, st)
                ctx.closed_vm_res[cid] = (res_s, gst)
                return res_s
        return st
    w_p, w_pc = whnf_full(ctx, prog), whnf_full(ctx, ctx.mk("VmProj", (st,), (_w.OP_VM_PC, 0)))
    if not (w_p.tag == "SliceLit" and w_pc.tag == "W64Lit" and w_st.tag == "W64Lit" and w_st.extra == 0):
        return None
    p_words, pc_val = w_p.extra, w_pc.extra
    ground = ctx.ictx_len == 0 and whnf_full(ctx, inp).tag == "SliceLit" and _ground_vm_state(ctx, st) is not None
    if ground:
        ctx.charge_vm_step()

    regs = [ctx.mk("VmProj", (st,), (_w.OP_VM_REG, k)) for k in range(16)]
    mem = ctx.mk("VmProj", (st,), (_w.OP_VM_MEM, 0))
    b2w = lambda b: _bool_rec_c(ctx, T_WORD64, _w64(0), _w64(1), b)

    if pc_val >= len(p_words):
        sym = ctx.mk("MkVMState", (_w64(pc_val), _w64(2), *regs, mem))
    else:
        ins = p_words[pc_val]
        op = (ins >> 58) & 0x3F
        if op >= 21 or (ins & SILVM_UNUSED_MASKS[op]) != 0:
            sym = ctx.mk("MkVMState", (_w64(pc_val), _w64(2), *regs, mem))
        else:
            rd1, rd2 = (ins >> 54) & 0xF, (ins >> 50) & 0xF
            rs1, rs2, rs3, imm = (ins >> 46) & 0xF, (ins >> 42) & 0xF, (ins >> 38) & 0xF, ins & IMM38_MASK
            v1, v2, v3, r_o = regs[rs1], regs[rs2], regs[rs3], list(regs)
            pc_o, st_o, mem_o = _w64(pc_val + 1), _w64(0), mem
            if op in (0, 1):
                r_o[rd1] = ctx.mk("Alu", (v1, v2, v3), _w.OP_W64_ADD_LO if op == 0 else _w.OP_W64_SUB_LO)
                r_o[rd2] = ctx.mk("Alu", (v1, v2, v3), _w.OP_W64_ADD_COUT if op == 0 else _w.OP_W64_SUB_BOUT)
            elif op in (2, 3):
                r_o[rd1] = ctx.mk("Alu", (v1, v2), _w.OP_W64_MUL_LO if op == 2 else _w.OP_W64_CLMUL_LO)
                r_o[rd2] = ctx.mk("Alu", (v1, v2), _w.OP_W64_MUL_HI if op == 2 else _w.OP_W64_CLMUL_HI)
            elif op == 4:
                r_o[rd1] = ctx.mk("Alu", (v1,), _w.OP_W64_CLZ)
            elif 5 <= op <= 9:
                r_o[rd1] = ctx.mk("Alu", (v1, v2), (_w.OP_W64_SHL, _w.OP_W64_SHR, _w.OP_W64_AND, _w.OP_W64_OR, _w.OP_W64_XOR)[op - 5])
            elif op == 10:
                r_o[rd1] = ctx.mk("Alu", (v1, v2, v3), _w.OP_W64_CMOV)
            elif op in (11, 12):
                r_o[rd1] = b2w(ctx.mk("Alu", (v1, v2), _w.OP_W64_EQ if op == 11 else _w.OP_W64_LT))
            elif op in (13, 14):
                src = inp if op == 13 else mem
                ok = b2w(ctx.mk("Alu", (v1, ctx.mk("SliceOp", (src,), _w.OP_SLICE_LEN)), _w.OP_W64_LT))
                pc_o = ctx.mk("Alu", (ok, _w64(pc_val + 1), _w64(pc_val)), _w.OP_W64_CMOV)
                st_o = ctx.mk("Alu", (ok, _w64(0), _w64(2)), _w.OP_W64_CMOV)
                r_o[rd1] = ctx.mk("Alu", (ok, ctx.mk("SliceOp", (src, v1), _w.OP_SLICE_GET), regs[rd1]), _w.OP_W64_CMOV)
            elif op == 15:
                ok = b2w(ctx.mk("Alu", (v1, ctx.mk("SliceOp", (mem,), _w.OP_SLICE_LEN)), _w.OP_W64_LT))
                pc_o = ctx.mk("Alu", (ok, _w64(pc_val + 1), _w64(pc_val)), _w.OP_W64_CMOV)
                st_o = ctx.mk("Alu", (ok, _w64(0), _w64(2)), _w.OP_W64_CMOV)
                mem_o = ctx.mk("SliceOp", (mem, v1, v2), _w.OP_SLICE_SET)
            elif op in (16, 17):
                r_o[rd1] = ctx.mk("SliceOp", (inp if op == 16 else mem,), _w.OP_SLICE_LEN)
            elif op == 18:
                r_o[rd1] = _w64(imm)
            elif op == 19:
                pc_o = ctx.mk("Alu", (v1, _w64(imm), _w64(pc_val + 1)), _w.OP_W64_CMOV)
            elif op == 20:
                pc_o, st_o = _w64(pc_val), _w64(1)
            sym = ctx.mk("MkVMState", (pc_o, st_o, *r_o, mem_o))

    if ground:
        sym = ctx.mk("MkVMState", tuple(whnf_full(ctx, f) for f in sym.args))
        if cid is not None:
            gst_a = _ground_vm_state(ctx, sym)
            assert gst_a is not None
            ctx.closed_vm_res[cid] = (sym, gst_a)
    return sym


def _reduce_silvm_exec(ctx: EvalCtx, node: Term) -> Optional[Term]:
    cid: Optional[int] = node.extra
    if cid is not None and cid in ctx.closed_vm_res:
        return ctx.closed_vm_res[cid][0]
    prog, inp, st, gas = node.args
    w_gas = whnf_full(ctx, gas)
    if w_gas.tag == "W64Lit" and w_gas.extra == 0:
        if cid is not None and ctx.ictx_len == 0:
            wp, wi, gst = whnf_full(ctx, prog), whnf_full(ctx, inp), _ground_vm_state(ctx, st)
            if wp.tag == "SliceLit" and wi.tag == "SliceLit" and gst is not None:
                res_s = whnf_full(ctx, st)
                ctx.closed_vm_res[cid] = (res_s, gst)
                return res_s
        return st
    w_st = whnf_full(ctx, ctx.mk("VmProj", (st,), (_w.OP_VM_STATUS, 0)))
    if w_st.tag == "W64Lit" and w_st.extra != 0:
        if cid is not None and ctx.ictx_len == 0 and w_gas.tag == "W64Lit":
            wp, wi, gst = whnf_full(ctx, prog), whnf_full(ctx, inp), _ground_vm_state(ctx, st)
            if wp.tag == "SliceLit" and wi.tag == "SliceLit" and gst is not None:
                res_s = whnf_full(ctx, st)
                ctx.closed_vm_res[cid] = (res_s, gst)
                return res_s
        return st
    if w_gas.tag != "W64Lit":
        return None

    g_val, top_g, mlen = w_gas.extra, False, 0
    if not ctx.in_ground_exec and ctx.ictx_len == 0:
        wp, wi, gst0 = whnf_full(ctx, prog), whnf_full(ctx, inp), _ground_vm_state(ctx, st)
        if wp.tag == "SliceLit" and wi.tag == "SliceLit" and gst0 is not None:
            top_g, mlen = True, len(gst0[3])
            ctx.in_ground_exec, ctx.exec_mutated_mem = True, False
    try:
        half = _w64(g_val >> 1)
        s1 = whnf_full(ctx, ctx.mk("SilvmExec", (prog, inp, st, half)))
        s2 = whnf_full(ctx, ctx.mk("SilvmExec", (prog, inp, s1, half)))
        res = whnf_full(ctx, ctx.mk("SilvmStep", (prog, inp, s2))) if (g_val & 1) == 1 else s2
    finally:
        if top_g:
            mut = ctx.exec_mutated_mem
            ctx.in_ground_exec = ctx.exec_mutated_mem = False
            if mut:
                ctx.charge_slice_words(mlen)
    if top_g and cid is not None:
        gst_e = _ground_vm_state(ctx, res)
        assert gst_e is not None
        ctx.closed_vm_res[cid] = (res, gst_e)
    return res


def whnf_lazy(ctx: EvalCtx, term: Term) -> Term:
    if term._whnf_lazy is not None:
        return term._whnf_lazy
    ctx.push_stack()
    orig = cur = term
    try:
        while True:
            if cur._whnf_lazy is not None:
                cur = cur._whnf_lazy
                break
            tag = cur.tag
            if tag in CANON_HEAD_TAGS or tag in ("FVar", "ConstDef", "ConstThm", "Ax"):
                break
            ctx.step(1)
            if tag == "App":
                fn = whnf_lazy(ctx, cur.args[0])
                if fn.tag == "Lam":
                    cur = open_term(ctx, fn.args[1], cur.args[1])
                    continue
                cur = cur if fn is cur.args[0] else ctx.mk("App", (fn, cur.args[1]))
                break
            if tag in ("Fst", "Snd"):
                wp = whnf_full(ctx, cur.args[0])
                if wp.tag == "Pair":
                    cur = wp.args[1 if tag == "Fst" else 2]
                    continue
                cur = cur if wp is cur.args[0] else ctx.mk(tag, (wp,))
                break
            if tag == "Lower":
                we = whnf_full(ctx, cur.args[0])
                if we.tag == "LiftIntro":
                    cur = we.args[1]
                    continue
                cur = cur if we is cur.args[0] else ctx.mk("Lower", (we,))
                break
            if tag == "EmptyRec":
                we = whnf_full(ctx, cur.args[1])
                cur = cur if we is cur.args[1] else ctx.mk("EmptyRec", (cur.args[0], we))
                break
            if tag == "BoolRec":
                wb = whnf_full(ctx, cur.args[3])
                if _is_prim0(wb, _w.OP_FALSE) or _is_prim0(wb, _w.OP_TRUE):
                    cur = cur.args[1 if wb.extra == _w.OP_FALSE else 2]
                    continue
                cur = cur if wb is cur.args[3] else ctx.mk("BoolRec", (*cur.args[:3], wb))
                break
            if tag == "NatRec":
                wn = whnf_full(ctx, cur.args[3])
                if _is_prim0(wn, _w.OP_ZERO):
                    cur = cur.args[1]
                    continue
                if wn.tag == "Succ":
                    k = wn.args[0]
                    cur = _app(ctx, cur.args[2], k, ctx.mk("NatRec", (*cur.args[:3], k)))
                    continue
                cur = cur if wn is cur.args[3] else ctx.mk("NatRec", (*cur.args[:3], wn))
                break
            if tag == "IWRec":
                ww = whnf_full(ctx, cur.args[9])
                if ww.tag == "Sup":
                    w_t, p_t, step_t = cur.args[:7], cur.args[7], cur.args[8]
                    iw_s, a_v, cf_v, ci_v = ww.args
                    idx_v = whnf_full(ctx, iw_s).args[7]
                    ih_f = ctx.mk("IWMapIH", (*w_t, p_t, step_t, _app(ctx, w_t[3], idx_v, a_v), _app(ctx, w_t[2], idx_v, a_v), cf_v), cur.extra)
                    ih_i = ctx.mk("IWMapInf", (*w_t, p_t, step_t, idx_v, a_v, _app(ctx, w_t[4], idx_v, a_v), ci_v), cur.extra)
                    cur = _app(ctx, step_t, idx_v, a_v, cf_v, ci_v, ih_f, ih_i)
                    continue
                cur = cur if ww is cur.args[9] else ctx.mk("IWRec", (*cur.args[:9], ww), cur.extra)
                break
            if tag == "IWMapIH":
                wn = whnf_full(ctx, cur.args[10])
                st_g, _ua, _ub, _uw, w_l, _wil = cur.extra
                if _is_prim0(wn, _w.OP_ZERO):
                    cur = _tt_at(ctx, st_g, w_l)
                    continue
                if wn.tag == "Succ":
                    m, w_t, (p_t, step_t, r_fn, _n, cf_v) = wn.args[0], cur.args[:7], cur.args[7:]
                    sty = _ih_fin_at(ctx, cur.extra[:4], w_t, p_t, w_l, r_fn, wn, cf_v)
                    cur = ctx.mk("Pair", (sty, ctx.mk("IWRec", (*w_t, p_t, step_t, ctx.mk("Fst", (cf_v,))), cur.extra), ctx.mk("IWMapIH", (*w_t, p_t, step_t, r_fn, m, ctx.mk("Snd", (cf_v,))), cur.extra)))
                    continue
                cur = cur if wn is cur.args[10] else ctx.mk("IWMapIH", (*cur.args[:10], wn, cur.args[11]), cur.extra)
                break
            if tag == "IWMapInf":
                wh = whnf_full(ctx, cur.args[11])
                st_g, _ua, _ub, _uw, _wl, wi_l = cur.extra
                if _is_prim0(wh, _w.OP_FALSE):
                    cur = _tt_at(ctx, st_g, wi_l)
                    continue
                if _is_prim0(wh, _w.OP_TRUE):
                    w_t, (p_t, step_t, i_v, a_v, _h, ci_v) = cur.args[:7], cur.args[7:]
                    cur = _mk_lam(ctx, _app(ctx, w_t[5], i_v, a_v), lambda b: ctx.mk("IWRec", (*w_t, p_t, step_t, _app(ctx, ci_v, b)), cur.extra))
                    continue
                cur = cur if wh is cur.args[11] else ctx.mk("IWMapInf", (*cur.args[:11], wh, cur.args[12]), cur.extra)
                break
            if tag in ("JF", "JS", "KS"):
                p_idx = 4 if tag == "KS" else 5
                wp = whnf_full(ctx, cur.args[p_idx])
                if wp.tag == ("ReflF" if tag == "JF" else "ReflS"):
                    cur = cur.args[3]
                    continue
                cur = cur if wp is cur.args[p_idx] else ctx.mk(tag, (*cur.args[:p_idx], wp))
                break
            if tag == "W64BinRec":
                wg = whnf_full(ctx, cur.args[3])
                if wg.tag == "W64Lit":
                    cur = cur.args[1] if wg.extra == 0 else _app(ctx, cur.args[2], _w64(wg.extra), ctx.mk("ReflF", (T_BOOL, T_FALSE)), ctx.mk("W64BinRec", (*cur.args[:3], _w64(wg.extra >> 1))))
                    continue
                cur = cur if wg is cur.args[3] else ctx.mk("W64BinRec", (*cur.args[:3], wg))
                break
            if tag == "VmProj":
                ws = whnf_full(ctx, cur.args[0])
                if ws.tag == "MkVMState":
                    op_p, reg_k = cur.extra
                    cur = ws.args[0 if op_p == _w.OP_VM_PC else (1 if op_p == _w.OP_VM_STATUS else (18 if op_p == _w.OP_VM_MEM else 2 + reg_k))]
                    continue
                cur = cur if ws is cur.args[0] else ctx.mk("VmProj", (ws,), cur.extra)
                break
            if tag == "Alu":
                w_ops = tuple(whnf_full(ctx, a) for a in cur.args)
                if all(x.tag == "W64Lit" for x in w_ops):
                    cur = _eval_alu_bigint(cur.extra, [x.extra for x in w_ops])
                    break
                cur = cur if all(a is b for a, b in zip(w_ops, cur.args)) else ctx.mk("Alu", w_ops, cur.extra)
                break
            if tag == "SliceOp":
                sop, w_ops = cur.extra, tuple(whnf_full(ctx, a) for a in cur.args)
                if sop == _w.OP_SLICE_LEN and w_ops[0].tag == "SliceLit":
                    cur = _w64(len(w_ops[0].extra))
                    break
                if sop == _w.OP_SLICE_GET and w_ops[0].tag == "SliceLit" and w_ops[1].tag == "W64Lit":
                    words, idx = w_ops[0].extra, w_ops[1].extra
                    cur = _w64(words[idx] if idx < len(words) else 0)
                    break
                if sop == _w.OP_SLICE_SET and w_ops[0].tag == "SliceLit" and w_ops[1].tag == "W64Lit" and w_ops[2].tag == "W64Lit":
                    words, idx, val = w_ops[0].extra, w_ops[1].extra, w_ops[2].extra
                    if idx < len(words):
                        if ctx.in_ground_exec:
                            ctx.exec_mutated_mem = True
                        else:
                            ctx.charge_slice_words(len(words))
                        upd = list(words)
                        upd[idx] = val
                        cur = Term("SliceLit", (), tuple(upd))
                    else:
                        cur = w_ops[0]
                    break
                if sop == _w.OP_SLICE_ZERO and w_ops[0].tag == "W64Lit":
                    m = w_ops[0].extra if w_ops[0].extra <= SLICE_CAP else SLICE_CAP
                    ctx.charge_slice_words(m)
                    cur = Term("SliceLit", (), (0,) * m)
                    break
                cur = cur if all(a is b for a, b in zip(w_ops, cur.args)) else ctx.mk("SliceOp", w_ops, sop)
                break
            if tag in ("SilvmStep", "SilvmExec"):
                nxt = _reduce_silvm_step(ctx, cur) if tag == "SilvmStep" else _reduce_silvm_exec(ctx, cur)
                if nxt is not None:
                    cur = nxt
                    continue
                break
            raise AssertionError(f"Unexpected tag in whnf_lazy: {tag}")
        orig._whnf_lazy = cur._whnf_lazy = cur
        return cur
    finally:
        ctx.pop_stack()


def whnf_full(ctx: EvalCtx, term: Term) -> Term:
    if term._whnf_full is not None:
        return term._whnf_full
    ctx.push_stack()
    orig = term
    try:
        cur = whnf_lazy(ctx, term)
        while True:
            sp = _as_def_spine(cur)
            if sp is None:
                break
            cur = whnf_lazy(ctx, _unfold_def(ctx, sp[0], sp[1], sp[2]))
        orig._whnf_full = cur._whnf_full = cur
        return cur
    finally:
        ctx.pop_stack()


# ---------------------------------------------------------------------------
# Unified Spec of All 30 `OP_AX_*` Laws (`0x53..0x70`) + `conv` / `conv_neutral`
# ---------------------------------------------------------------------------

def _binrec_step_ty(ctx: EvalCtx, p_t: Term) -> Term:
    return _mk_pi(ctx, T_WORD64, lambda x: _mk_pi(ctx, ctx.mk("IdF", (T_BOOL, ctx.mk("Alu", (x, _w64(0)), _w.OP_W64_EQ), T_FALSE)), lambda _: _mk_pi(ctx, _app(ctx, p_t, ctx.mk("Alu", (x, _w64(1)), _w.OP_W64_SHR)), lambda _: _app(ctx, p_t, x))))


def _ax_spec(ctx: EvalCtx, op: int, tms: Sequence[Term]) -> Tuple[Optional[int], List[Term], Term]:
    alu = lambda aop, *xs: ctx.mk("Alu", xs, aop)
    slp = lambda sop, *xs: ctx.mk("SliceOp", xs, sop)
    idf = lambda a, x, y: ctx.mk("IdF", (a, x, y))

    if op in (_w.OP_AX_W64_BIN_REC_STEP_F, _w.OP_AX_W64_BIN_REC_STEP_S):
        req_s = STAGE_F if op == _w.OP_AX_W64_BIN_REC_STEP_F else STAGE_S
        prem = [_app(ctx, tms[0], _w64(0)), _binrec_step_ty(ctx, tms[0]), T_WORD64, idf(T_BOOL, alu(_w.OP_W64_EQ, tms[3], _w64(0)), T_FALSE)]
        lhs = ctx.mk("W64BinRec", (tms[0], tms[1], tms[2], tms[3]))
        rhs = _app(ctx, tms[2], tms[3], tms[4], ctx.mk("W64BinRec", (tms[0], tms[1], tms[2], alu(_w.OP_W64_SHR, tms[3], _w64(1)))))
        return req_s, prem, ctx.mk("IdF" if req_s == STAGE_F else "EqS", (_app(ctx, tms[0], tms[3]), lhs, rhs))
    if op == _w.OP_AX_SILVM_EXEC_STEP:
        gh = alu(_w.OP_W64_SHR, tms[3], _w64(1))
        s2 = ctx.mk("SilvmExec", (tms[0], tms[1], ctx.mk("SilvmExec", (tms[0], tms[1], tms[2], gh)), gh))
        rhs = _bool_rec_c(ctx, T_VM_STATE, s2, ctx.mk("SilvmStep", (tms[0], tms[1], s2)), alu(_w.OP_W64_BIT, tms[3], _w64(0)))
        return None, [T_WORD_SLICE, T_WORD_SLICE, T_VM_STATE, T_WORD64, idf(T_BOOL, alu(_w.OP_W64_EQ, tms[3], _w64(0)), T_FALSE)], idf(T_VM_STATE, ctx.mk("SilvmExec", (tms[0], tms[1], tms[2], tms[3])), rhs)
    if op == _w.OP_AX_VM_STATE_ETA:
        s = tms[0]
        flds = (ctx.mk("VmProj", (s,), (_w.OP_VM_PC, 0)), ctx.mk("VmProj", (s,), (_w.OP_VM_STATUS, 0)), *(ctx.mk("VmProj", (s,), (_w.OP_VM_REG, k)) for k in range(16)), ctx.mk("VmProj", (s,), (_w.OP_VM_MEM, 0)))
        return None, [T_VM_STATE], idf(T_VM_STATE, ctx.mk("MkVMState", flds), s)
    if op == _w.OP_AX_W64_EXT:
        h_ty = _mk_pi(ctx, T_WORD64, lambda k: _mk_pi(ctx, idf(T_BOOL, alu(_w.OP_W64_LT, k, _w64(64)), T_TRUE), lambda _: idf(T_BOOL, alu(_w.OP_W64_BIT, tms[0], k), alu(_w.OP_W64_BIT, tms[1], k))))
        return None, [T_WORD64, T_WORD64, h_ty], idf(T_WORD64, tms[0], tms[1])
    if op == _w.OP_AX_SLICE_LEN_SET:
        return None, [T_WORD_SLICE, T_WORD64, T_WORD64], idf(T_WORD64, slp(_w.OP_SLICE_LEN, slp(_w.OP_SLICE_SET, tms[0], tms[1], tms[2])), slp(_w.OP_SLICE_LEN, tms[0]))
    if op == _w.OP_AX_SLICE_GET_SET_EQ:
        return None, [T_WORD_SLICE, T_WORD64, T_WORD64, idf(T_BOOL, alu(_w.OP_W64_LT, tms[1], slp(_w.OP_SLICE_LEN, tms[0])), T_TRUE)], idf(T_WORD64, slp(_w.OP_SLICE_GET, slp(_w.OP_SLICE_SET, tms[0], tms[1], tms[2]), tms[1]), tms[2])
    if op == _w.OP_AX_SLICE_GET_SET_NE:
        return None, [T_WORD_SLICE, T_WORD64, T_WORD64, T_WORD64, idf(T_BOOL, alu(_w.OP_W64_EQ, tms[1], tms[2]), T_FALSE)], idf(T_WORD64, slp(_w.OP_SLICE_GET, slp(_w.OP_SLICE_SET, tms[0], tms[1], tms[3]), tms[2]), slp(_w.OP_SLICE_GET, tms[0], tms[2]))
    if op == _w.OP_AX_SLICE_GET_OOB:
        return None, [T_WORD_SLICE, T_WORD64, idf(T_BOOL, alu(_w.OP_W64_LT, tms[1], slp(_w.OP_SLICE_LEN, tms[0])), T_FALSE)], idf(T_WORD64, slp(_w.OP_SLICE_GET, tms[0], tms[1]), _w64(0))
    if op == _w.OP_AX_SLICE_SET_OOB:
        return None, [T_WORD_SLICE, T_WORD64, T_WORD64, idf(T_BOOL, alu(_w.OP_W64_LT, tms[1], slp(_w.OP_SLICE_LEN, tms[0])), T_FALSE)], idf(T_WORD_SLICE, slp(_w.OP_SLICE_SET, tms[0], tms[1], tms[2]), tms[0])
    if op == _w.OP_AX_SLICE_LEN_ZERO:
        cap = _w64(SLICE_CAP)
        return None, [T_WORD64], idf(T_WORD64, slp(_w.OP_SLICE_LEN, slp(_w.OP_SLICE_ZERO, tms[0])), _bool_rec_c(ctx, T_WORD64, cap, tms[0], alu(_w.OP_W64_LT, tms[0], cap)))
    if op == _w.OP_AX_SLICE_GET_ZERO:
        return None, [T_WORD64, T_WORD64], idf(T_WORD64, slp(_w.OP_SLICE_GET, slp(_w.OP_SLICE_ZERO, tms[0]), tms[1]), _w64(0))
    if op == _w.OP_AX_W64_EQ_SOUND:
        return None, [T_WORD64, T_WORD64, idf(T_BOOL, alu(_w.OP_W64_EQ, tms[0], tms[1]), T_TRUE)], idf(T_WORD64, tms[0], tms[1])

    pw = [T_WORD64] * len(tms)
    if op == _w.OP_AX_W64_AND_BIT:
        a, b, k = tms
        return None, pw, idf(T_BOOL, alu(_w.OP_W64_BIT, alu(_w.OP_W64_AND, a, b), k), _bool_rec_c(ctx, T_BOOL, T_FALSE, alu(_w.OP_W64_BIT, b, k), alu(_w.OP_W64_BIT, a, k)))
    if op == _w.OP_AX_W64_OR_BIT:
        a, b, k = tms
        return None, pw, idf(T_BOOL, alu(_w.OP_W64_BIT, alu(_w.OP_W64_OR, a, b), k), _bool_rec_c(ctx, T_BOOL, alu(_w.OP_W64_BIT, b, k), T_TRUE, alu(_w.OP_W64_BIT, a, k)))
    if op == _w.OP_AX_W64_XOR_BIT:
        a, b, k = tms
        bk = alu(_w.OP_W64_BIT, b, k)
        return None, pw, idf(T_BOOL, alu(_w.OP_W64_BIT, alu(_w.OP_W64_XOR, a, b), k), _bool_rec_c(ctx, T_BOOL, bk, _bool_rec_c(ctx, T_BOOL, T_TRUE, T_FALSE, bk), alu(_w.OP_W64_BIT, a, k)))
    if op in (_w.OP_AX_W64_SHL_BIT, _w.OP_AX_W64_SHR_BIT):
        a, s, k = tms
        in_b = _bool_rec_c(ctx, T_BOOL, alu(_w.OP_W64_BIT, a, alu(_w.OP_W64_SUB_LO, k, s, _w64(0))), T_FALSE, alu(_w.OP_W64_LT, k, s)) if op == _w.OP_AX_W64_SHL_BIT else _bool_rec_c(ctx, T_BOOL, T_FALSE, alu(_w.OP_W64_BIT, a, alu(_w.OP_W64_ADD_LO, k, s, _w64(0))), alu(_w.OP_W64_LT, s, _w64(64)))
        return None, pw, idf(T_BOOL, alu(_w.OP_W64_BIT, alu(_w.OP_W64_SHL if op == _w.OP_AX_W64_SHL_BIT else _w.OP_W64_SHR, a, s), k), _bool_rec_c(ctx, T_BOOL, T_FALSE, in_b, alu(_w.OP_W64_LT, k, _w64(64))))
    if op == _w.OP_AX_W64_CMOV_SPEC:
        c, nz, z = tms
        return None, pw, idf(T_WORD64, alu(_w.OP_W64_CMOV, c, nz, z), _bool_rec_c(ctx, T_WORD64, nz, z, alu(_w.OP_W64_EQ, c, _w64(0))))
    if op == _w.OP_AX_W64_EQ_REFL:
        return None, pw, idf(T_BOOL, alu(_w.OP_W64_EQ, tms[0], tms[0]), T_TRUE)
    if op == _w.OP_AX_W64_LT_SPEC:
        a, b = tms
        sa, sb = alu(_w.OP_W64_SHR, a, _w64(1)), alu(_w.OP_W64_SHR, b, _w64(1))
        lsb = _bool_rec_c(ctx, T_BOOL, alu(_w.OP_W64_BIT, b, _w64(0)), T_FALSE, alu(_w.OP_W64_BIT, a, _w64(0)))
        return None, pw, idf(T_BOOL, alu(_w.OP_W64_LT, a, b), _bool_rec_c(ctx, T_BOOL, _bool_rec_c(ctx, T_BOOL, T_FALSE, lsb, alu(_w.OP_W64_EQ, sa, sb)), T_TRUE, alu(_w.OP_W64_LT, sa, sb)))
    if op == _w.OP_AX_W64_CLZ_SPEC:
        a = tms[0]
        return None, pw, idf(T_WORD64, alu(_w.OP_W64_CLZ, a), _bool_rec_c(ctx, T_WORD64, alu(_w.OP_W64_SUB_LO, alu(_w.OP_W64_CLZ, alu(_w.OP_W64_SHR, a, _w64(1))), _w64(1), _w64(0)), _w64(64), alu(_w.OP_W64_EQ, a, _w64(0))))
    if op in (_w.OP_AX_W64_ADD_LO_SPEC, _w.OP_AX_W64_ADD_COUT_SPEC):
        a, b, cin = tms
        a0, b0, c0 = alu(_w.OP_W64_AND, a, _w64(1)), alu(_w.OP_W64_AND, b, _w64(1)), alu(_w.OP_W64_AND, cin, _w64(1))
        abx = alu(_w.OP_W64_XOR, a0, b0)
        s0, c1 = alu(_w.OP_W64_XOR, abx, c0), alu(_w.OP_W64_OR, alu(_w.OP_W64_AND, a0, b0), alu(_w.OP_W64_AND, c0, abx))
        big_s = alu(_w.OP_W64_ADD_LO, alu(_w.OP_W64_SHR, a, _w64(1)), alu(_w.OP_W64_SHR, b, _w64(1)), c1)
        return None, pw, idf(T_WORD64, alu(_w.OP_W64_ADD_LO, a, b, cin), alu(_w.OP_W64_OR, alu(_w.OP_W64_SHL, big_s, _w64(1)), s0)) if op == _w.OP_AX_W64_ADD_LO_SPEC else idf(T_WORD64, alu(_w.OP_W64_ADD_COUT, a, b, cin), alu(_w.OP_W64_SHR, big_s, _w64(63)))
    if op in (_w.OP_AX_W64_SUB_LO_SPEC, _w.OP_AX_W64_SUB_BOUT_SPEC):
        a, b, bin_t = tms
        nb, nc = alu(_w.OP_W64_XOR, b, _w64(W64_MASK)), alu(_w.OP_W64_XOR, alu(_w.OP_W64_AND, bin_t, _w64(1)), _w64(1))
        return None, pw, idf(T_WORD64, alu(_w.OP_W64_SUB_LO, a, b, bin_t), alu(_w.OP_W64_ADD_LO, a, nb, nc)) if op == _w.OP_AX_W64_SUB_LO_SPEC else idf(T_WORD64, alu(_w.OP_W64_SUB_BOUT, a, b, bin_t), alu(_w.OP_W64_XOR, alu(_w.OP_W64_ADD_COUT, a, nb, nc), _w64(1)))
    if op in (_w.OP_AX_W64_MUL_LO_SPEC, _w.OP_AX_W64_MUL_HI_SPEC):
        a, b = tms
        ah = alu(_w.OP_W64_SHR, a, _w64(1))
        p_lo, term = alu(_w.OP_W64_MUL_LO, ah, b), alu(_w.OP_W64_CMOV, alu(_w.OP_W64_AND, a, _w64(1)), b, _w64(0))
        nz_b = alu(_w.OP_W64_ADD_LO, alu(_w.OP_W64_SHL, p_lo, _w64(1)), term, _w64(0)) if op == _w.OP_AX_W64_MUL_LO_SPEC else alu(_w.OP_W64_ADD_LO, alu(_w.OP_W64_OR, alu(_w.OP_W64_SHL, alu(_w.OP_W64_MUL_HI, ah, b), _w64(1)), alu(_w.OP_W64_SHR, p_lo, _w64(63))), alu(_w.OP_W64_ADD_COUT, alu(_w.OP_W64_SHL, p_lo, _w64(1)), term, _w64(0)), _w64(0))
        return None, pw, idf(T_WORD64, alu( _w.OP_W64_MUL_LO if op == _w.OP_AX_W64_MUL_LO_SPEC else _w.OP_W64_MUL_HI, a, b), _bool_rec_c(ctx, T_WORD64, nz_b, _w64(0), alu(_w.OP_W64_EQ, a, _w64(0))))
    a, b = tms
    ah = alu(_w.OP_W64_SHR, a, _w64(1))
    p_lo = alu(_w.OP_W64_CLMUL_LO, ah, b)
    nz_b = alu(_w.OP_W64_XOR, alu(_w.OP_W64_SHL, p_lo, _w64(1)), alu(_w.OP_W64_CMOV, alu(_w.OP_W64_AND, a, _w64(1)), b, _w64(0))) if op == _w.OP_AX_W64_CLMUL_LO_SPEC else alu(_w.OP_W64_OR, alu(_w.OP_W64_SHL, alu(_w.OP_W64_CLMUL_HI, ah, b), _w64(1)), alu(_w.OP_W64_SHR, p_lo, _w64(63)))
    return None, pw, idf(T_WORD64, alu(_w.OP_W64_CLMUL_LO if op == _w.OP_AX_W64_CLMUL_LO_SPEC else _w.OP_W64_CLMUL_HI, a, b), _bool_rec_c(ctx, T_WORD64, nz_b, _w64(0), alu(_w.OP_W64_EQ, a, _w64(0))))


def _conv_iw_params(ctx: EvalCtx, cl: int, m1: Tuple[Any, ...], w1: Tuple[Term, ...], m2: Tuple[Any, ...], w2: Tuple[Term, ...]) -> bool:
    if m1[0] != m2[0]:
        return False
    i1, a1, kf1, rf1, hi1, b1, ri1 = w1
    i2, a2, kf2, rf2, hi2, b2, ri2 = w2
    tys = (
        T_SORT_S0,
        _mk_pi(ctx, i1, lambda _: T_SORT_S0),
        _mk_pi(ctx, i1, lambda iv: _mk_pi(ctx, _app(ctx, a1, iv), lambda _: T_NAT)),
        _mk_pi(ctx, i1, lambda iv: _mk_pi(ctx, _app(ctx, a1, iv), lambda _: _mk_pi(ctx, T_NAT, lambda _: i1))),
        _mk_pi(ctx, i1, lambda iv: _mk_pi(ctx, _app(ctx, a1, iv), lambda _: T_BOOL)),
        _mk_pi(ctx, i1, lambda iv: _mk_pi(ctx, _app(ctx, a1, iv), lambda _: T_SORT_S0)),
        _mk_pi(ctx, i1, lambda iv: _mk_pi(ctx, _app(ctx, a1, iv), lambda av: _mk_pi(ctx, _app(ctx, b1, iv, av), lambda _: i1))),
    )
    return all(conv(ctx, cl, ty, x, y) for ty, x, y in zip(tys, (i1, a1, kf1, rf1, hi1, b1, ri1), (i2, a2, kf2, rf2, hi2, b2, ri2)))


def conv_neutral(ctx: EvalCtx, cl: int, n1: Term, n2: Term) -> Optional[Term]:
    ctx.step(1)
    ctx.push_stack()
    try:
        if n1.tag != n2.tag:
            return None
        tag = n1.tag
        if tag == "FVar":
            return n1.extra[1] if n1.extra[0] == n2.extra[0] else None
        if tag == "ConstThm":
            return subst_levels_term(ctx, ctx.imports[n1.extra[0]].type_term, n1.extra[1]) if n1.extra == n2.extra else None
        if tag == "App":
            fty = conv_neutral(ctx, cl, n1.args[0], n2.args[0])
            w_f = whnf_full(ctx, fty) if fty is not None else None
            return open_term(ctx, w_f.args[1], n1.args[1]) if (w_f is not None and w_f.tag == "Pi" and conv(ctx, cl, w_f.args[0], n1.args[1], n2.args[1])) else None
        if tag in ("Fst", "Snd"):
            pty = conv_neutral(ctx, cl, n1.args[0], n2.args[0])
            w_p = whnf_full(ctx, pty) if pty is not None else None
            if w_p is None or w_p.tag != "Sigma":
                return None
            return w_p.args[0] if tag == "Fst" else open_term(ctx, w_p.args[1], ctx.mk("Fst", (n1.args[0],)))
        if tag == "Lower":
            ety = conv_neutral(ctx, cl, n1.args[0], n2.args[0])
            w_e = whnf_full(ctx, ety) if ety is not None else None
            return w_e.args[0] if (w_e is not None and w_e.tag == "Lift") else None
        if tag == "EmptyRec":
            ety = conv_neutral(ctx, cl, n1.args[1], n2.args[1])
            return _app(ctx, n1.args[0], n1.args[1]) if (ety is not None and _is_prim0(whnf_full(ctx, ety), _w.OP_EMPTY) and conv(ctx, cl, _mk_pi(ctx, T_EMPTY, lambda _: T_SORT_S0), n1.args[0], n2.args[0])) else None
        if tag == "BoolRec":
            bty = conv_neutral(ctx, cl, n1.args[3], n2.args[3])
            ok = bty is not None and _is_prim0(whnf_full(ctx, bty), _w.OP_BOOL) and conv(ctx, cl, _mk_pi(ctx, T_BOOL, lambda _: T_SORT_S0), n1.args[0], n2.args[0]) and conv(ctx, cl, _app(ctx, n1.args[0], T_FALSE), n1.args[1], n2.args[1]) and conv(ctx, cl, _app(ctx, n1.args[0], T_TRUE), n1.args[2], n2.args[2])
            return _app(ctx, n1.args[0], n1.args[3]) if ok else None
        if tag == "NatRec":
            nty = conv_neutral(ctx, cl, n1.args[3], n2.args[3])
            s_ty = _mk_pi(ctx, T_NAT, lambda k: _mk_pi(ctx, _app(ctx, n1.args[0], k), lambda _: _app(ctx, n1.args[0], ctx.mk("Succ", (k,)))))
            ok = nty is not None and _is_prim0(whnf_full(ctx, nty), _w.OP_NAT) and conv(ctx, cl, _mk_pi(ctx, T_NAT, lambda _: T_SORT_S0), n1.args[0], n2.args[0]) and conv(ctx, cl, _app(ctx, n1.args[0], T_ZERO), n1.args[1], n2.args[1]) and conv(ctx, cl, s_ty, n1.args[2], n2.args[2])
            return _app(ctx, n1.args[0], n1.args[3]) if ok else None
        if tag in ("IWRec", "IWMapIH", "IWMapInf"):
            s_idx = 9 if tag == "IWRec" else (10 if tag == "IWMapIH" else 11)
            sty = conv_neutral(ctx, cl, n1.args[s_idx], n2.args[s_idx])
            ws = whnf_full(ctx, sty) if sty is not None else None
            if ws is None:
                return None
            st_g, _ua, _ub, _uw, w_l1, wi_l1 = n1.extra
            if tag == "IWRec":
                if ws.tag != "IW" or n1.extra[4] != n2.extra[4]:
                    return None
                m1, w1_t, idx = ws.extra, ws.args[:7], ws.args[7]
            else:
                if not _is_prim0(ws, _w.OP_NAT if tag == "IWMapIH" else _w.OP_BOOL):
                    return None
                m1, m2, w1_t, w2_t = n1.extra[:4], n2.extra[:4], n1.args[:7], n2.args[:7]
                if n1.extra[4 if tag == "IWMapIH" else 5] != n2.extra[4 if tag == "IWMapIH" else 5] or not _conv_iw_params(ctx, cl, m1, w1_t, m2, w2_t):
                    return None
                idx = n1.args[9]
            p_ty = _mk_pi(ctx, w1_t[0], lambda iv: _mk_pi(ctx, ctx.mk("IW", w1_t + (iv,), m1), lambda _: ctx.mk("Sort", (), (st_g, L_ZERO))))
            if not (conv(ctx, cl, p_ty, n1.args[7], n2.args[7]) and conv(ctx, cl, _iw_step_ty(ctx, m1, w1_t, n1.args[7], w_l1, wi_l1), n1.args[8], n2.args[8])):
                return None
            if tag == "IWRec":
                return _app(ctx, n1.args[7], idx, n1.args[9])
            if tag == "IWMapIH":
                ok = conv(ctx, cl, _mk_pi(ctx, T_NAT, lambda _: w1_t[0]), n1.args[9], n2.args[9]) and conv(ctx, cl, _children_fin_at(ctx, m1, w1_t, n1.args[9], n1.args[10]), n1.args[11], n2.args[11])
                return _ih_fin_at(ctx, m1, w1_t, n1.args[7], w_l1, n1.args[9], n1.args[10], n1.args[11]) if ok else None
            ok = conv(ctx, cl, w1_t[0], n1.args[9], n2.args[9]) and conv(ctx, cl, _app(ctx, w1_t[1], n1.args[9]), n1.args[10], n2.args[10]) and conv(ctx, cl, _children_inf_m(ctx, m1, w1_t, n1.args[9], n1.args[10], n1.args[11]), n1.args[12], n2.args[12])
            return _ih_inf_h(ctx, m1, w1_t, n1.args[7], wi_l1, n1.args[9], n1.args[10], n1.args[11], n1.args[12]) if ok else None
        if tag in ("JF", "JS"):
            pty = conv_neutral(ctx, cl, n1.args[5], n2.args[5])
            w_p = whnf_full(ctx, pty) if pty is not None else None
            eq_t = "IdF" if tag == "JF" else "EqS"
            if w_p is None or w_p.tag != eq_t:
                return None
            a_ty, a_v, y_v = w_p.args
            m_ty = _mk_pi(ctx, a_ty, lambda y: _mk_pi(ctx, ctx.mk(eq_t, (a_ty, a_v, y)), lambda _: ctx.mk("Sort", (), (STAGE_F if tag == "JF" else STAGE_S, L_ZERO))))
            ok = conv(ctx, cl, m_ty, n1.args[2], n2.args[2]) and conv(ctx, cl, _app(ctx, n1.args[2], a_v, ctx.mk("ReflF" if tag == "JF" else "ReflS", (a_ty, a_v))), n1.args[3], n2.args[3])
            return _app(ctx, n1.args[2], y_v, n1.args[5]) if ok else None
        if tag == "KS":
            ety = conv_neutral(ctx, cl, n1.args[4], n2.args[4])
            w_e = whnf_full(ctx, ety) if ety is not None else None
            if w_e is None or w_e.tag != "EqS":
                return None
            a_ty, a_v, _ = w_e.args
            ok = conv(ctx, cl, _mk_pi(ctx, ctx.mk("EqS", (a_ty, a_v, a_v)), lambda _: T_SORT_S0), n1.args[2], n2.args[2]) and conv(ctx, cl, _app(ctx, n1.args[2], ctx.mk("ReflS", (a_ty, a_v))), n1.args[3], n2.args[3])
            return _app(ctx, n1.args[2], n1.args[4]) if ok else None
        if tag == "W64BinRec":
            gty = conv_neutral(ctx, cl, n1.args[3], n2.args[3])
            ok = gty is not None and _is_prim0(whnf_full(ctx, gty), _w.OP_WORD64) and conv(ctx, cl, _mk_pi(ctx, T_WORD64, lambda _: T_SORT_S0), n1.args[0], n2.args[0]) and conv(ctx, cl, _app(ctx, n1.args[0], _w64(0)), n1.args[1], n2.args[1]) and conv(ctx, cl, _binrec_step_ty(ctx, n1.args[0]), n1.args[2], n2.args[2])
            return _app(ctx, n1.args[0], n1.args[3]) if ok else None
        if tag == "Alu":
            return (T_BOOL if n1.extra in ALU_BOOL_OPS else T_WORD64) if (n1.extra == n2.extra and all(conv(ctx, cl, T_WORD64, x, y) for x, y in zip(n1.args, n2.args))) else None
        if tag == "SliceOp":
            if n1.extra != n2.extra:
                return None
            exp_s, out_ty = SLICE_SIGS[n1.extra]
            return out_ty if all(conv(ctx, cl, et, x, y) for et, x, y in zip(exp_s, n1.args, n2.args)) else None
        if tag == "VmProj":
            return (T_WORD_SLICE if n1.extra[0] == _w.OP_VM_MEM else T_WORD64) if (n1.extra == n2.extra and conv(ctx, cl, T_VM_STATE, n1.args[0], n2.args[0])) else None
        if tag in ("SilvmStep", "SilvmExec"):
            exp_v = (T_WORD_SLICE, T_WORD_SLICE, T_VM_STATE) if tag == "SilvmStep" else (T_WORD_SLICE, T_WORD_SLICE, T_VM_STATE, T_WORD64)
            return T_VM_STATE if all(conv(ctx, cl, et, x, y) for et, x, y in zip(exp_v, n1.args, n2.args)) else None
        if tag == "Ax":
            if n1.extra != n2.extra:
                return None
            a1, a2 = n1.args[:-1], n2.args[:-1]
            req_ms, prem, _ = _ax_spec(ctx, n1.extra, a1)
            if req_ms is not None:
                ok = conv(ctx, cl, _mk_pi(ctx, T_WORD64, lambda _: ctx.mk("Sort", (), (req_ms, L_ZERO))), a1[0], a2[0]) and all(conv(ctx, cl, et, x, y) for et, x, y in zip(prem, a1[1:], a2[1:]))
            else:
                ok = all(conv(ctx, cl, et, x, y) for et, x, y in zip(prem, a1, a2))
            return n1.args[-1] if ok else None
        return None
    finally:
        ctx.pop_stack()


def conv(ctx: EvalCtx, cl: int, ty: Term, t1: Term, t2: Term) -> bool:
    ctx.step(1)
    ctx.push_stack()
    try:
        w_ty = whnf_full(ctx, ty)
        if _is_prim0(w_ty, _w.OP_UNIT):
            return True
        if w_ty.tag == "Pi":
            fv = ctx.fresh_fvar(cl, w_ty.args[0])
            return conv(ctx, cl + 1, open_term(ctx, w_ty.args[1], fv), _app(ctx, t1, fv), _app(ctx, t2, fv))
        if w_ty.tag == "Sigma":
            f1, f2 = ctx.mk("Fst", (t1,)), ctx.mk("Fst", (t2,))
            return conv(ctx, cl, w_ty.args[0], f1, f2) and conv(ctx, cl, open_term(ctx, w_ty.args[1], f1), ctx.mk("Snd", (t1,)), ctx.mk("Snd", (t2,)))
        if w_ty.tag == "Lift":
            return conv(ctx, cl, w_ty.args[0], ctx.mk("Lower", (t1,)), ctx.mk("Lower", (t2,)))

        v1, v2 = whnf_lazy(ctx, t1), whnf_lazy(ctx, t2)
        while True:
            sp1, sp2 = _as_def_spine(v1), _as_def_spine(v2)
            if sp1 is None and sp2 is None:
                break
            if sp1 is not None and sp2 is not None:
                imp1, lv1, a1 = sp1
                imp2, lv2, a2 = sp2
                if imp1 == imp2 and len(a1) == len(a2) and lv1 == lv2:
                    ct, ok = subst_levels_term(ctx, ctx.imports[imp1].type_term, lv1), True
                    for x, y in zip(a1, a2):
                        w_ct = whnf_full(ctx, ct)
                        if w_ct.tag != "Pi" or not conv(ctx, cl, w_ct.args[0], x, y):
                            ok = False
                            break
                        ct = open_term(ctx, w_ct.args[1], x)
                    if ok:
                        return True
                if imp1 >= imp2:
                    v1 = whnf_lazy(ctx, _unfold_def(ctx, imp1, lv1, a1))
                if imp2 >= imp1:
                    v2 = whnf_lazy(ctx, _unfold_def(ctx, imp2, lv2, a2))
            elif sp1 is not None:
                v1 = whnf_lazy(ctx, _unfold_def(ctx, sp1[0], sp1[1], sp1[2]))
            else:
                assert sp2 is not None
                v2 = whnf_lazy(ctx, _unfold_def(ctx, sp2[0], sp2[1], sp2[2]))

        c1, c2 = v1.tag in CANON_HEAD_TAGS, v2.tag in CANON_HEAD_TAGS
        if c1 and c2:
            if v1.tag != v2.tag:
                return False
            tg = v1.tag
            if tg in ("Sort", "Prim0", "W64Lit", "SliceLit"):
                return v1.extra == v2.extra
            if tg in ("Pi", "Sigma"):
                fv = ctx.fresh_fvar(cl, v1.args[0])
                return conv(ctx, cl, T_SORT_S0, v1.args[0], v2.args[0]) and conv(ctx, cl + 1, T_SORT_S0, open_term(ctx, v1.args[1], fv), open_term(ctx, v2.args[1], fv))
            if tg == "Lift":
                u1, vl1 = v1.extra
                u2, vl2 = v2.extra
                return u1 == u2 and u1.max_with(vl1) == u2.max_with(vl2) and conv(ctx, cl, ctx.mk("Sort", (), (STAGE_S, u1)), v1.args[0], v2.args[0])
            if tg == "Succ":
                return conv(ctx, cl, T_NAT, v1.args[0], v2.args[0])
            if tg == "IW":
                return _conv_iw_params(ctx, cl, v1.extra, v1.args[:7], v2.extra, v2.args[:7]) and conv(ctx, cl, v1.args[0], v1.args[7], v2.args[7])
            if tg == "Sup":
                m_w, w_t, i_v = w_ty.extra, w_ty.args[:7], w_ty.args[7]
                return conv(ctx, cl, _app(ctx, w_t[1], i_v), v1.args[1], v2.args[1]) and conv(ctx, cl, _children_fin(ctx, m_w, w_t, i_v, v1.args[1]), v1.args[2], v2.args[2]) and conv(ctx, cl, _children_inf(ctx, m_w, w_t, i_v, v1.args[1]), v1.args[3], v2.args[3])
            if tg in ("IdF", "EqS"):
                return conv(ctx, cl, T_SORT_F0 if tg == "IdF" else T_SORT_S0, v1.args[0], v2.args[0]) and conv(ctx, cl, v1.args[0], v1.args[1], v2.args[1]) and conv(ctx, cl, v1.args[0], v1.args[2], v2.args[2])
            if tg in ("ReflF", "ReflS"):
                return True
            if tg == "MkVMState":
                return all(conv(ctx, cl, T_WORD64, v1.args[j], v2.args[j]) for j in range(18)) and conv(ctx, cl, T_WORD_SLICE, v1.args[18], v2.args[18])
            return False
        return conv_neutral(ctx, cl, v1, v2) is not None if (not c1 and not c2) else False
    finally:
        ctx.pop_stack()


# ---------------------------------------------------------------------------
# Bidirectional Typing & Single-Pass DAG FrameChecker (`R-CLOSED-MEMO`)
# ---------------------------------------------------------------------------

def check_le(ctx: EvalCtx, cl: int, t1: Term, t2: Term) -> None:
    w1, w2 = whnf_full(ctx, t1), whnf_full(ctx, t2)
    if w1.tag == "Sort" and w2.tag == "Sort":
        (s1, u1), (s2, u2) = w1.extra, w2.extra
        if s1 == STAGE_F and s2 == STAGE_S:
            _req(u1 == u2, "CONV", 701, ctx.item_idx, ctx.cur_node_idx)
            return
        _req(not (s1 == STAGE_S and s2 == STAGE_F), "INFER", 607, ctx.item_idx, ctx.cur_node_idx)
    _req(conv(ctx, cl, T_SORT_S0, w1, w2), "CONV", 701, ctx.item_idx, ctx.cur_node_idx)


def _expect_sort(ctx: EvalCtx, ty: Term, req_stage: Optional[int] = None) -> Tuple[int, Level]:
    w = whnf_full(ctx, ty)
    _req(w.tag == "Sort", "INFER", 602, ctx.item_idx, ctx.cur_node_idx)
    _req(req_stage is None or w.extra[0] == req_stage, "INFER", 607, ctx.item_idx, ctx.cur_node_idx)
    return w.extra


def _check_motive_1(ctx: EvalCtx, cl: int, p_ty: Term, dom_exp: Term, req_stage: Optional[int] = None) -> Tuple[int, Level]:
    wp = whnf_full(ctx, p_ty)
    _req(wp.tag == "Pi", "INFER", 603, ctx.item_idx, ctx.cur_node_idx)
    _req(conv(ctx, cl, T_SORT_S0, wp.args[0], dom_exp), "CONV", 701, ctx.item_idx, ctx.cur_node_idx)
    w_cod = whnf_full(ctx, open_term(ctx, wp.args[1], ctx.fresh_fvar(cl, dom_exp)))
    _req(w_cod.tag == "Sort", "INFER", 609, ctx.item_idx, ctx.cur_node_idx)
    _req(req_stage is None or w_cod.extra[0] == req_stage, "INFER", 607, ctx.item_idx, ctx.cur_node_idx)
    return w_cod.extra


def _check_motive_2(ctx: EvalCtx, cl: int, p_ty: Term, d1: Term, d2_fn: Callable[[Term], Term], req_stage: int) -> Tuple[int, Level]:
    wp1 = whnf_full(ctx, p_ty)
    _req(wp1.tag == "Pi", "INFER", 603, ctx.item_idx, ctx.cur_node_idx)
    _req(conv(ctx, cl, T_SORT_S0, wp1.args[0], d1), "CONV", 701, ctx.item_idx, ctx.cur_node_idx)
    fv1 = ctx.fresh_fvar(cl, d1)
    d2 = d2_fn(fv1)
    wp2 = whnf_full(ctx, open_term(ctx, wp1.args[1], fv1))
    _req(wp2.tag == "Pi", "INFER", 609, ctx.item_idx, ctx.cur_node_idx)
    _req(conv(ctx, cl + 1, T_SORT_S0, wp2.args[0], d2), "CONV", 701, ctx.item_idx, ctx.cur_node_idx)
    w_cod = whnf_full(ctx, open_term(ctx, wp2.args[1], ctx.fresh_fvar(cl + 1, d2)))
    _req(w_cod.tag == "Sort", "INFER", 609, ctx.item_idx, ctx.cur_node_idx)
    _req(w_cod.extra[0] == req_stage, "INFER", 607, ctx.item_idx, ctx.cur_node_idx)
    return w_cod.extra


class FrameChecker:
    __slots__ = ("ctx", "nodes", "max_fv", "env_levels", "is_item_frame", "closed_memo")

    def __init__(self, ctx: EvalCtx, nodes: Sequence[DagNode], max_fv: Sequence[int], ua: int, is_item_frame: bool) -> None:
        self.ctx, self.nodes, self.max_fv, self.is_item_frame = ctx, nodes, max_fv, is_item_frame
        self.env_levels = tuple(Level.param(j) for j in range(ua))
        self.closed_memo: Dict[int, Tuple[Term, Term]] = {}

    def infer_ref(self, ref: TermRef, bvars: Tuple[Term, ...], parent_ni: int) -> Tuple[Term, Term]:
        ctx = self.ctx
        if ref.tag == _w.REF_LOCAL:
            return self.infer_node(ref.val, bvars)
        saved = ctx.cur_node_idx
        ctx.cur_node_idx = parent_ni
        try:
            ctx.step(1)
            if ref.tag == _w.REF_IMPORT:
                imp = ctx.imports[ref.val]
                return ctx.mk("ConstDef" if imp.kind == _w.KIND_DEF else "ConstThm", (), (ref.val, ())), imp.type_term
            if ref.val in _w.INLINE_PRIM_TO_OPCODE:
                pop = _w.INLINE_PRIM_TO_OPCODE[ref.val]
                return PRIM0_SINGLETONS[pop], _prim0_type(pop)
            db_idx = ref.val - _w.INLINE_VAR_BASE
            _req(db_idx < len(bvars), "INFER", 610, ctx.item_idx, parent_ni)
            fv = bvars[len(bvars) - 1 - db_idx]
            return fv, fv.extra[1]
        finally:
            ctx.cur_node_idx = saved

    def infer_node(self, ni: int, bvars: Tuple[Term, ...]) -> Tuple[Term, Term]:
        ctx = self.ctx
        ctx.step(1)
        ctx.push_stack()
        saved = ctx.cur_node_idx
        ctx.cur_node_idx = ni
        try:
            is_c = self.max_fv[ni] == 0
            if is_c and ni in self.closed_memo:
                return self.closed_memo[ni]
            eb = () if is_c else bvars
            cl = len(eb)
            nd = self.nodes[ni]
            op, ch = nd.op, nd.children
            sub_l = lambda lv: _lvl_op(ctx, lambda: lv.subst(self.env_levels))

            def inf_c(idx: int, exp_ty: Term) -> Term:
                ct, cty = self.infer_ref(ch[idx], eb, ni)
                check_le(ctx, cl, cty, exp_ty)
                return ct

            if op in PRIM0_OPS:
                res = (PRIM0_SINGLETONS[op], _prim0_type(op))
            elif op == _w.OP_VAR:
                k = int(nd.payload)
                _req(k < cl, "INFER", 610, ctx.item_idx, ni)
                fv = eb[cl - 1 - k]
                res = (fv, fv.extra[1])
            elif op == _w.OP_CONST:
                imp_idx, raw_lvls = nd.payload
                inst = tuple(sub_l(lv) for lv in raw_lvls)
                imp = ctx.imports[imp_idx]
                res = (ctx.mk("ConstDef" if imp.kind == _w.KIND_DEF else "ConstThm", (), (imp_idx, inst)), subst_levels_term(ctx, imp.type_term, inst) if inst else imp.type_term)
            elif op == _w.OP_SORT:
                st, lv = nd.payload
                iu = sub_l(lv)
                res = (ctx.mk("Sort", (), (st, iu)), ctx.mk("Sort", (), (st, _lvl_op(ctx, iu.succ))))
            elif op in (_w.OP_PI, _w.OP_SIGMA, _w.OP_LAM):
                dom_t, dom_ty = self.infer_ref(ch[0], eb, ni)
                s1, u1 = _expect_sort(ctx, dom_ty)
                fv = ctx.fresh_fvar(cl, dom_t)
                b_t, b_ty = self.infer_ref(ch[1], eb + (fv,), ni)
                if op == _w.OP_LAM:
                    res = (ctx.mk("Lam", (dom_t, close_fvar(ctx, b_t, cl))), ctx.mk("Pi", (dom_t, close_fvar(ctx, b_ty, cl))))
                else:
                    s2, u2 = _expect_sort(ctx, b_ty)
                    res = (ctx.mk("Pi" if op == _w.OP_PI else "Sigma", (dom_t, close_fvar(ctx, b_t, cl))), ctx.mk("Sort", (), (s1 | s2, u1.max_with(u2))))
            elif op == _w.OP_APP:
                fn_t, fn_ty = self.infer_ref(ch[0], eb, ni)
                wf = whnf_full(ctx, fn_ty)
                _req(wf.tag == "Pi", "INFER", 603, ctx.item_idx, ni)
                arg_t = inf_c(1, wf.args[0])
                res = (_app(ctx, fn_t, arg_t), open_term(ctx, wf.args[1], arg_t))
            elif op == _w.OP_PAIR:
                sty_t, sty_ty = self.infer_ref(ch[0], eb, ni)
                _expect_sort(ctx, sty_ty)
                ws = whnf_full(ctx, sty_t)
                _req(ws.tag == "Sigma", "INFER", 604, ctx.item_idx, ni)
                fv_t = inf_c(1, ws.args[0])
                res = (ctx.mk("Pair", (ws, fv_t, inf_c(2, open_term(ctx, ws.args[1], fv_t)))), ws)
            elif op in (_w.OP_FST, _w.OP_SND):
                p_t, p_ty = self.infer_ref(ch[0], eb, ni)
                wp = whnf_full(ctx, p_ty)
                _req(wp.tag == "Sigma", "INFER", 604, ctx.item_idx, ni)
                res = (ctx.mk("Fst", (p_t,)), wp.args[0]) if op == _w.OP_FST else (ctx.mk("Snd", (p_t,)), open_term(ctx, wp.args[1], ctx.mk("Fst", (p_t,))))
            elif op in (_w.OP_LIFT, _w.OP_LIFT_INTRO):
                u_r, v_r = nd.payload
                a_t, a_ty = self.infer_ref(ch[0], eb, ni)
                st_a, u_p = _expect_sort(ctx, a_ty)
                u_i, v_i = sub_l(u_r), sub_l(v_r)
                _req(u_p == u_i, "INFER", 608, ctx.item_idx, ni)
                res = (ctx.mk("Lift", (a_t,), (u_p, v_i)), ctx.mk("Sort", (), (st_a, u_p.max_with(v_i)))) if op == _w.OP_LIFT else (ctx.mk("LiftIntro", (a_t, inf_c(1, a_t)), (u_p, v_i)), ctx.mk("Lift", (a_t,), (u_p, v_i)))
            elif op == _w.OP_LIFT_LOWER:
                e_t, e_ty = self.infer_ref(ch[0], eb, ni)
                we = whnf_full(ctx, e_ty)
                _req(we.tag == "Lift", "INFER", 605, ctx.item_idx, ni)
                res = (ctx.mk("Lower", (e_t,)), we.args[0])
            elif op == _w.OP_EMPTY_REC:
                p_t, p_ty = self.infer_ref(ch[0], eb, ni)
                _check_motive_1(ctx, cl, p_ty, T_EMPTY)
                e_t = inf_c(1, T_EMPTY)
                res = (ctx.mk("EmptyRec", (p_t, e_t)), _app(ctx, p_t, e_t))
            elif op == _w.OP_BOOL_REC:
                p_t, p_ty = self.infer_ref(ch[0], eb, ni)
                _check_motive_1(ctx, cl, p_ty, T_BOOL)
                bf_t, bt_t, b_t = inf_c(1, _app(ctx, p_t, T_FALSE)), inf_c(2, _app(ctx, p_t, T_TRUE)), inf_c(3, T_BOOL)
                res = (ctx.mk("BoolRec", (p_t, bf_t, bt_t, b_t)), _app(ctx, p_t, b_t))
            elif op == _w.OP_SUCC:
                res = (ctx.mk("Succ", (inf_c(0, T_NAT),)), T_NAT)
            elif op == _w.OP_NAT_REC:
                p_t, p_ty = self.infer_ref(ch[0], eb, ni)
                _check_motive_1(ctx, cl, p_ty, T_NAT)
                z_t = inf_c(1, _app(ctx, p_t, T_ZERO))
                s_t = inf_c(2, _mk_pi(ctx, T_NAT, lambda k: _mk_pi(ctx, _app(ctx, p_t, k), lambda _: _app(ctx, p_t, ctx.mk("Succ", (k,))))))
                n_t = inf_c(3, T_NAT)
                res = (ctx.mk("NatRec", (p_t, z_t, s_t, n_t)), _app(ctx, p_t, n_t))
            elif op == _w.OP_IW:
                st_iw = int(nd.payload)
                req_f = STAGE_F if st_iw == STAGE_F else None
                i_t, i_ty = self.infer_ref(ch[0], eb, ni)
                _expect_sort(ctx, i_ty, req_f)
                a_t, a_ty = self.infer_ref(ch[1], eb, ni)
                wa = whnf_full(ctx, a_ty)
                _req(wa.tag == "Pi", "INFER", 603, ctx.item_idx, ni)
                _req(conv(ctx, cl, T_SORT_S0, wa.args[0], i_t), "CONV", 701, ctx.item_idx, ni)
                fv_i = ctx.fresh_fvar(cl, i_t)
                _sa, u_a = _expect_sort(ctx, open_term(ctx, wa.args[1], fv_i), req_f)
                kf_t = inf_c(2, _mk_pi(ctx, i_t, lambda iv: _mk_pi(ctx, _app(ctx, a_t, iv), lambda _: T_NAT)))
                rf_t = inf_c(3, _mk_pi(ctx, i_t, lambda iv: _mk_pi(ctx, _app(ctx, a_t, iv), lambda _: _mk_pi(ctx, T_NAT, lambda _: i_t))))
                hi_t = inf_c(4, _mk_pi(ctx, i_t, lambda iv: _mk_pi(ctx, _app(ctx, a_t, iv), lambda _: T_BOOL)))
                b_t, b_ty = self.infer_ref(ch[5], eb, ni)
                wb1 = whnf_full(ctx, b_ty)
                _req(wb1.tag == "Pi", "INFER", 603, ctx.item_idx, ni)
                _req(conv(ctx, cl, T_SORT_S0, wb1.args[0], i_t), "CONV", 701, ctx.item_idx, ni)
                wb2 = whnf_full(ctx, open_term(ctx, wb1.args[1], fv_i))
                _req(wb2.tag == "Pi", "INFER", 603, ctx.item_idx, ni)
                ai_fv = _app(ctx, a_t, fv_i)
                _req(conv(ctx, cl + 1, T_SORT_S0, wb2.args[0], ai_fv), "CONV", 701, ctx.item_idx, ni)
                _sb, u_b = _expect_sort(ctx, open_term(ctx, wb2.args[1], ctx.fresh_fvar(cl + 1, ai_fv)), req_f)
                ri_t = inf_c(6, _mk_pi(ctx, i_t, lambda iv: _mk_pi(ctx, _app(ctx, a_t, iv), lambda av: _mk_pi(ctx, _app(ctx, b_t, iv, av), lambda _: i_t))))
                idx_t = inf_c(7, i_t)
                u_w = u_a.max_with(u_b)
                res = (ctx.mk("IW", (i_t, a_t, kf_t, rf_t, hi_t, b_t, ri_t, idx_t), (st_iw, u_a, u_b, u_w)), ctx.mk("Sort", (), (st_iw, u_w)))
            elif op == _w.OP_SUP:
                iw_t, iw_ty = self.infer_ref(ch[0], eb, ni)
                _expect_sort(ctx, iw_ty)
                w_iw = whnf_full(ctx, iw_t)
                _req(w_iw.tag == "IW", "INFER", 606, ctx.item_idx, ni)
                iw_m, w_t, idx_v = w_iw.extra, w_iw.args[:7], w_iw.args[7]
                a_t = inf_c(1, _app(ctx, w_t[1], idx_v))
                res = (ctx.mk("Sup", (w_iw, a_t, inf_c(2, _children_fin(ctx, iw_m, w_t, idx_v, a_t)), inf_c(3, _children_inf(ctx, iw_m, w_t, idx_v, a_t)))), w_iw)
            elif op == _w.OP_IW_REC:
                w_tm, w_ty = self.infer_ref(ch[2], eb, ni)
                w_iw = whnf_full(ctx, w_ty)
                _req(w_iw.tag == "IW", "INFER", 606, ctx.item_idx, ni)
                iw_m, w_t, idx_v = w_iw.extra, w_iw.args[:7], w_iw.args[7]
                st_iw, u_a, u_b, u_w = iw_m
                p_t, p_ty = self.infer_ref(ch[0], eb, ni)
                _sp, w_l = _check_motive_2(ctx, cl, p_ty, w_t[0], lambda iv: ctx.mk("IW", w_t + (iv,), iw_m), st_iw)
                wi_l = u_b.max_with(w_l)
                step_t = inf_c(1, _iw_step_ty(ctx, iw_m, w_t, p_t, w_l, wi_l))
                res = (ctx.mk("IWRec", (*w_t, p_t, step_t, w_tm), (st_iw, u_a, u_b, u_w, w_l, wi_l)), _app(ctx, p_t, idx_v, w_tm))
            elif op in (_w.OP_IDF, _w.OP_EQS):
                a_t, a_ty = self.infer_ref(ch[0], eb, ni)
                _sa, u_a = _expect_sort(ctx, a_ty, STAGE_F if op == _w.OP_IDF else None)
                res = (ctx.mk("IdF" if op == _w.OP_IDF else "EqS", (a_t, inf_c(1, a_t), inf_c(2, a_t))), ctx.mk("Sort", (), (STAGE_F if op == _w.OP_IDF else STAGE_S, u_a)))
            elif op in (_w.OP_REFL_F, _w.OP_REFL_S):
                a_t, a_ty = self.infer_ref(ch[0], eb, ni)
                _expect_sort(ctx, a_ty, STAGE_F if op == _w.OP_REFL_F else None)
                x_t = inf_c(1, a_t)
                res = (ctx.mk("ReflF" if op == _w.OP_REFL_F else "ReflS", (a_t, x_t)), ctx.mk("IdF" if op == _w.OP_REFL_F else "EqS", (a_t, x_t, x_t)))
            elif op in (_w.OP_J_F, _w.OP_J_S):
                jf = op == _w.OP_J_F
                a_t, a_ty = self.infer_ref(ch[0], eb, ni)
                _expect_sort(ctx, a_ty, STAGE_F if jf else None)
                x_t = inf_c(1, a_t)
                etg, rtg = ("IdF", "ReflF") if jf else ("EqS", "ReflS")
                p_t, p_ty = self.infer_ref(ch[2], eb, ni)
                _check_motive_2(ctx, cl, p_ty, a_t, lambda yv: ctx.mk(etg, (a_t, x_t, yv)), STAGE_F if jf else STAGE_S)
                d_t, y_t = inf_c(3, _app(ctx, p_t, x_t, ctx.mk(rtg, (a_t, x_t)))), inf_c(4, a_t)
                pr_t = inf_c(5, ctx.mk(etg, (a_t, x_t, y_t)))
                res = (ctx.mk("JF" if jf else "JS", (a_t, x_t, p_t, d_t, y_t, pr_t)), _app(ctx, p_t, y_t, pr_t))
            elif op == _w.OP_K_S:
                a_t, a_ty = self.infer_ref(ch[0], eb, ni)
                _expect_sort(ctx, a_ty)
                x_t = inf_c(1, a_t)
                eq_xx = ctx.mk("EqS", (a_t, x_t, x_t))
                p_t, p_ty = self.infer_ref(ch[2], eb, ni)
                _check_motive_1(ctx, cl, p_ty, eq_xx, STAGE_S)
                d_t, e_t = inf_c(3, _app(ctx, p_t, ctx.mk("ReflS", (a_t, x_t)))), inf_c(4, eq_xx)
                res = (ctx.mk("KS", (a_t, x_t, p_t, d_t, e_t)), _app(ctx, p_t, e_t))
            elif op == _w.OP_W64_LIT:
                res = (_w64(int(nd.payload)), T_WORD64)
            elif op == _w.OP_WORD_SLICE_LIT:
                w_off, w_len = nd.payload
                res = (Term("SliceLit", (), ctx.word_slices[w_off : w_off + w_len]), T_WORD_SLICE)
            elif op == _w.OP_MK_VM_STATE:
                res = (ctx.mk("MkVMState", tuple(inf_c(j, T_WORD64 if j < 18 else T_WORD_SLICE) for j in range(19))), T_VM_STATE)
            elif op in (_w.OP_VM_PC, _w.OP_VM_STATUS, _w.OP_VM_REG, _w.OP_VM_MEM):
                res = (ctx.mk("VmProj", (inf_c(0, T_VM_STATE),), (op, int(nd.payload) if op == _w.OP_VM_REG else 0)), T_WORD_SLICE if op == _w.OP_VM_MEM else T_WORD64)
            elif _w.OP_W64_ADD_LO <= op <= _w.OP_W64_BIT:
                res = (ctx.mk("Alu", tuple(inf_c(j, T_WORD64) for j in range(len(ch))), op), T_BOOL if op in ALU_BOOL_OPS else T_WORD64)
            elif op == _w.OP_W64_BIN_REC:
                p_t, p_ty = self.infer_ref(ch[0], eb, ni)
                _check_motive_1(ctx, cl, p_ty, T_WORD64)
                base_t, step_t, g_t = inf_c(1, _app(ctx, p_t, _w64(0))), inf_c(2, _binrec_step_ty(ctx, p_t)), inf_c(3, T_WORD64)
                res = (ctx.mk("W64BinRec", (p_t, base_t, step_t, g_t)), _app(ctx, p_t, g_t))
            elif op in SLICE_SIGS:
                exp_s, out_ty = SLICE_SIGS[op]
                res = (ctx.mk("SliceOp", tuple(inf_c(j, et) for j, et in enumerate(exp_s)), op), out_ty)
            elif op in (_w.OP_SILVM_STEP, _w.OP_SILVM_EXEC):
                exp_v = (T_WORD_SLICE, T_WORD_SLICE, T_VM_STATE) if op == _w.OP_SILVM_STEP else (T_WORD_SLICE, T_WORD_SLICE, T_VM_STATE, T_WORD64)
                res = (ctx.mk("SilvmStep" if op == _w.OP_SILVM_STEP else "SilvmExec", tuple(inf_c(j, et) for j, et in enumerate(exp_v)), ni if (is_c and self.is_item_frame) else None), T_VM_STATE)
            elif _w.OP_AX_W64_BIN_REC_STEP_F <= op <= _w.OP_AX_W64_CLMUL_HI_SPEC:
                inferred = [self.infer_ref(c_ref, eb, ni) for c_ref in ch]
                tms, tys = [p[0] for p in inferred], [p[1] for p in inferred]
                req_ms, prem, ret_ty = _ax_spec(ctx, op, tms)
                if req_ms is not None:
                    _check_motive_1(ctx, cl, tys[0], T_WORD64, req_ms)
                    for ty_j, exp_j in zip(tys[1:], prem):
                        check_le(ctx, cl, ty_j, exp_j)
                else:
                    for ty_j, exp_j in zip(tys, prem):
                        check_le(ctx, cl, ty_j, exp_j)
                ctx.alloc(1)
                res = (ctx.mk("Ax", (*tms, ret_ty), op), ret_ty)
            else:
                raise OracleError("DAG", 505, ctx.item_idx, ni)

            if is_c:
                self.closed_memo[ni] = res
            return res
        finally:
            ctx.pop_stack()
            ctx.cur_node_idx = saved


# ---------------------------------------------------------------------------
# Full 6-Stage Sequential Verification Pipeline (`IO -> HDR -> TLV -> IMPORT -> DAG -> INFER`)
# ---------------------------------------------------------------------------

def _u16(b: bytes, o: int) -> int:
    return int.from_bytes(b[o : o + 2], "little")


def _u32(b: bytes, o: int) -> int:
    return int.from_bytes(b[o : o + 4], "little")


def _u64(b: bytes, o: int) -> int:
    return int.from_bytes(b[o : o + 8], "little")


def _compute_mfv_and_reach(nodes: Sequence[DagNode], roots: Sequence[int], owner: int) -> Tuple[Tuple[int, ...], List[Tuple[int, int]]]:
    n, max_fv, imp_uses = len(nodes), [0] * len(nodes), []
    for i, nd in enumerate(nodes):
        sp = _w.OP_SPECS[nd.op]
        fv = int(nd.payload) + 1 if sp.payload_kind == "var" else 0
        if sp.payload_kind == "const":
            imp_uses.append((int(nd.payload[0]), i))
        for c_idx, ref in enumerate(nd.children):
            c_fv = max_fv[ref.val] if ref.tag == _w.REF_LOCAL else ((ref.val - _w.INLINE_VAR_BASE) + 1 if (ref.tag == _w.REF_INLINE and ref.val >= _w.INLINE_VAR_BASE) else 0)
            if ref.tag == _w.REF_IMPORT:
                imp_uses.append((ref.val, i))
            if c_idx in sp.bind_slots and c_fv > 0:
                c_fv -= 1
            if c_fv > fv:
                fv = c_fv
        max_fv[i] = fv
    for r in roots:
        _req(r < n, "DAG", 506, owner, r)
        _req(max_fv[r] == 0, "DAG", 513, owner, r)
    reach = [False] * n
    for r in roots:
        reach[r] = True
    for i in range(n - 1, -1, -1):
        if reach[i]:
            for ref in nodes[i].children:
                if ref.tag == _w.REF_LOCAL:
                    reach[ref.val] = True
    for i in range(n):
        _req(reach[i], "DAG", 514, owner, i)
    return tuple(max_fv), imp_uses


def _verify_slab_core(raw: bytes, nonce: bytes, ictx_len: int = 0) -> Dict[str, Any]:
    _req(len(nonce) == 16, "IO", 101)
    _req(len(raw) >= 64, "IO", 103)
    _req(raw[0:8] == _w.MAGIC_ZONE_A, "HDR", 201)
    proto = _u32(raw, 8)
    _req(proto == _w.PROTO_V3_1, "HDR", 202)
    _req(_u32(raw, 12) == 0, "HDR", 203)
    slab_caps = _u64(raw, 16)
    _req(slab_caps == 0, "HDR", 204)
    zone_a_len, item_count, tlv_count = _u32(raw, 24), _u32(raw, 28), _u16(raw, 32)
    _req(_w.MIN_ZONE_A_LEN <= zone_a_len <= _w.MAX_ZONE_A_LEN and (zone_a_len & 4095) == 0 and len(raw) >= zone_a_len, "HDR", 205)
    _req(1 <= item_count <= _w.MAX_ITEM_COUNT, "HDR", 206)
    _req(1 <= tlv_count <= _w.MAX_TLV_COUNT, "HDR", 207)
    _req(all(b == 0 for b in raw[34:64]), "HDR", 208)

    zone_a = raw[:zone_a_len]
    merkle = _w.compute_content_merkle_root(zone_a)
    dir_end = 64 + 16 * tlv_count
    _req(dir_end <= zone_a_len, "TLV", 301)

    tlv_map: Dict[int, Tuple[int, bytes]] = {}
    gaps: List[Tuple[int, int]] = []
    prev_tag, prev_end, min_off = 0, dir_end, _w.align_up(dir_end, 64)
    for idx in range(tlv_count):
        d = 64 + 16 * idx
        tag, tflags, off, tlen, tpad = _u16(zone_a, d), _u16(zone_a, d + 2), _u32(zone_a, d + 4), _u32(zone_a, d + 8), _u32(zone_a, d + 12)
        _req(tflags == _w.TLV_FLAG_CRITICAL and tpad == 0, "TLV", 302, idx, 0)
        _req(tag in _w.VALID_ZONE_A_TAGS, "TLV", 303, idx, tag)
        _req(tag > prev_tag, "TLV", 304, idx, tag)
        _req((off & 63) == 0 and off >= min_off and off + tlen <= zone_a_len, "TLV", 305, idx, 0)
        gaps.append((prev_end, off))
        tlv_map[tag] = (idx, zone_a[off : off + tlen])
        prev_tag, prev_end = tag, off + tlen
        min_off = _w.align_up(prev_end, 64)

    gaps.append((prev_end, zone_a_len))
    _req(all(b == 0 for gs, ge in gaps for b in zone_a[gs:ge]), "TLV", 306)
    _req(_w.TLV_CRIT_ITEM_TABLE in tlv_map and _w.TLV_CRIT_ITEM_DAG_ARENA in tlv_map, "TLV", 307)
    if _w.TLV_CRIT_IMPORT_SIGS in tlv_map and len(tlv_map[_w.TLV_CRIT_IMPORT_SIGS][1]) >= 4 and _u32(tlv_map[_w.TLV_CRIT_IMPORT_SIGS][1], 0) > 0:
        _req(_w.TLV_CRIT_IMPORT_AST_ARENA in tlv_map, "TLV", 307)

    import_sig_count = 0
    raw_imps: List[Tuple[bytes, int, int, int, int, int, int, int]] = []
    if _w.TLV_CRIT_IMPORT_SIGS in tlv_map:
        t_idx, ib = tlv_map[_w.TLV_CRIT_IMPORT_SIGS]
        _req(len(ib) >= 8 and _u32(ib, 4) == 0, "TLV", 308, t_idx)
        import_sig_count = _u32(ib, 0)
        _req(len(ib) == 8 + 64 * import_sig_count, "TLV", 308, t_idx)
        for i in range(import_sig_count):
            e = ib[8 + 64 * i : 8 + 64 * (i + 1)]
            raw_imps.append((e[0:32], _u64(e, 32), _u64(e, 40), _u32(e, 48), _u16(e, 52), _u16(e, 54), _u32(e, 56), _u32(e, 60)))

    cut_counts: List[int] = []
    for cut_tag, stride in ((_w.TLV_CRIT_IMPORT_CUTS, 128), (_w.TLV_CRIT_EXPORT_CUTS, 64)):
        if cut_tag in tlv_map:
            t_idx, cb = tlv_map[cut_tag]
            _req(len(cb) >= 8 and _u32(cb, 4) == 0, "TLV", 308, t_idx)
            cnt = _u32(cb, 0)
            _req(len(cb) == 8 + cnt * stride, "TLV", 308, t_idx)
            cut_counts.append(cnt)

    imp_ast_arena = b""
    if _w.TLV_CRIT_IMPORT_AST_ARENA in tlv_map:
        t_idx4, imp_ast_arena = tlv_map[_w.TLV_CRIT_IMPORT_AST_ARENA]
        _req(import_sig_count > 0 or len(imp_ast_arena) == 0, "TLV", 308, t_idx4)

    word_slices: Tuple[int, ...] = ()
    if _w.TLV_CRIT_WORD_SLICES in tlv_map:
        t_idx5, wsb = tlv_map[_w.TLV_CRIT_WORD_SLICES]
        _req(len(wsb) % 8 == 0, "TLV", 308, t_idx5)
        word_slices = tuple(_u64(wsb, j) for j in range(0, len(wsb), 8))

    t_idx6, mtb = tlv_map[_w.TLV_CRIT_ITEM_TABLE]
    _req(len(mtb) == 64 * item_count, "TLV", 308, t_idx6)
    for cnt in cut_counts:
        _req(cnt == 0, "TLV", 309)
    _, dag_arena = tlv_map[_w.TLV_CRIT_ITEM_DAG_ARENA]

    raw_items: List[Tuple[int, int, int, int, int, int, int, int, int]] = []
    exp_dag_off = total_item_nodes = 0
    for k in range(item_count):
        e = mtb[64 * k : 64 * (k + 1)]
        kf, ua, pad0, mcaps, maxiom = _u32(e, 0), _u16(e, 4), _u16(e, 6), _u64(e, 8), _u64(e, 16)
        doff, dlen, ncnt, troot, broot = _u32(e, 24), _u32(e, 28), _u32(e, 32), _u32(e, 36), _u32(e, 40)
        _req(kf in (0, 1) and ua <= _w.MAX_UNIV_ARITY and pad0 == 0 and mcaps == 0 and maxiom == 0 and doff == exp_dag_off and dlen > 0 and doff + dlen <= len(dag_arena) and 1 <= ncnt <= _w.MAX_SLAB_NODES and troot < ncnt and broot < ncnt and all(b == 0 for b in e[44:64]), "TLV", 310, k)
        exp_dag_off += dlen
        total_item_nodes += ncnt
        raw_items.append((kf, ua, mcaps, maxiom, doff, dlen, ncnt, troot, broot))
    _req(exp_dag_off == len(dag_arena), "TLV", 310, item_count - 1)
    _req(import_sig_count <= _w.MAX_IMPORT_SIGS and total_item_nodes <= _w.MAX_SLAB_NODES, "TLV", 311)

    verified_imports: List[VerifiedImport] = []
    import_cids, import_arities = [], []
    ctx = EvalCtx(verified_imports, word_slices, ictx_len=ictx_len)

    exp_ast_off = total_imp_nodes = 0
    for i, (cid, icaps, iax, max_rank, ua, kf, aoff, alen) in enumerate(raw_imps):
        kind = kf & 0x3
        _req(kind in (0, 1) and (kf & ~0x7) == 0 and ua <= _w.MAX_UNIV_ARITY, "IMPORT", 401, i)
        _req(icaps == 0 and iax == 0, "IMPORT", 402, i)
        _req(aoff == exp_ast_off and alen >= 8 and aoff + alen <= len(imp_ast_arena) and (i < import_sig_count - 1 or aoff + alen == len(imp_ast_arena)), "IMPORT", 403, i)
        exp_ast_off += alen

        sl = imp_ast_arena[aoff : aoff + alen]
        ncnt, troot = _u32(sl, 0), _u32(sl, 4)
        if kind == _w.KIND_DEF:
            _req(len(sl) >= 12, "IMPORT", 404, i)
            broot, cur_off = _u32(sl, 8), 12
        else:
            broot, cur_off = None, 8
        _req(ncnt > 0 and troot < ncnt and (broot is None or broot < ncnt), "IMPORT", 404, i)
        total_imp_nodes += ncnt
        _req(total_item_nodes + total_imp_nodes <= _w.MAX_SLAB_NODES, "IMPORT", 404, i)

        imp_nodes: List[DagNode] = []
        for ni in range(ncnt):
            try:
                nd, cur_off = _w.decode_dag_node(sl, cur_off, ua, i, ni, i, import_arities, i, len(word_slices))
            except _w.WireError as we:
                raise OracleError("IMPORT", 404, i, we.node_idx, we.detail) from we
            imp_nodes.append(nd)
        _req(cur_off == len(sl), "IMPORT", 404, i, ncnt - 1)

        try:
            imp_mfv, imp_uses = _compute_mfv_and_reach(imp_nodes, [troot] if broot is None else [troot, broot], i)
        except OracleError as oe:
            raise OracleError("IMPORT", 404, i, oe.node_idx, oe.detail) from oe

        min_rank = 0
        for j_imp, use_ni in imp_uses:
            dep = verified_imports[j_imp]
            _req((dep.caps & ~icaps) == 0 and (dep.axiom_mask & ~iax) == 0, "IMPORT", 405, i, use_ni)
            _req(not (dep.kind == _w.KIND_THM and dep.max_rank == 0xFFFFFFFF), "IMPORT", 406, i)
            min_rank = max(min_rank, dep.max_rank + 1 if dep.kind == _w.KIND_THM else dep.max_rank)
        _req(max_rank >= min_rank, "IMPORT", 406, i)

        chashes = _w.compute_dag_canon_hashes(imp_nodes, import_cids, word_slices)
        recomp = _w.compute_claim_cid(icaps, iax, ua, chashes[troot]) if kind == _w.KIND_THM else _w.compute_def_cid(icaps, iax, ua, chashes[troot], chashes[broot if broot is not None else 0])
        _req(recomp == cid, "IMPORT", 407, i)

        ctx.reset_for_unit(i)
        fchk = FrameChecker(ctx, imp_nodes, imp_mfv, ua, is_item_frame=False)
        try:
            ctx.cur_node_idx = troot
            ty_term, ty_sort = fchk.infer_node(troot, ())
            ctx.cur_node_idx = troot
            _expect_sort(ctx, ty_sort)
            body_term: Optional[Term] = None
            if kind == _w.KIND_DEF:
                assert broot is not None
                ctx.cur_node_idx = broot
                b_tm, b_ty = fchk.infer_node(broot, ())
                ctx.cur_node_idx = broot
                check_le(ctx, 0, b_ty, ty_term)
                body_term = b_tm
        except OracleError as oe:
            if oe.phase == "BUDGET":
                raise
            raise OracleError("IMPORT", 408, i, oe.node_idx, oe.detail) from oe

        verified_imports.append(VerifiedImport(kind, ua, icaps, iax, max_rank, cid, ty_term, body_term))
        import_cids.append(cid)
        import_arities.append(ua)

    decoded_items: List[Tuple[int, int, int, int, Tuple[DagNode, ...], int, int, Tuple[int, ...], int]] = []
    for k, (kf, ua, mcaps, maxiom, doff, dlen, ncnt, troot, broot) in enumerate(raw_items):
        sl, cur_off, m_nodes = dag_arena[doff : doff + dlen], 0, []
        for ni in range(ncnt):
            try:
                nd, cur_off = _w.decode_dag_node(sl, cur_off, ua, k, ni, import_sig_count, import_arities, import_sig_count, len(word_slices))
            except _w.WireError as we:
                raise OracleError(we.phase, we.code_id, we.item_idx, we.node_idx, we.detail) from we
            m_nodes.append(nd)
        _req(cur_off == len(sl), "DAG", 502, k, ncnt - 1)
        m_mfv, m_imp_uses = _compute_mfv_and_reach(m_nodes, (troot, broot), k)
        m_rank = 0
        for j_imp, use_ni in m_imp_uses:
            dep = verified_imports[j_imp]
            _req((dep.caps & ~mcaps) == 0 and (dep.axiom_mask & ~maxiom) == 0, "DAG", 515, k, use_ni)
            _req(not (dep.kind == _w.KIND_THM and dep.max_rank == 0xFFFFFFFF), "DAG", 515, k, use_ni)
            m_rank = max(m_rank, dep.max_rank + 1 if dep.kind == _w.KIND_THM else dep.max_rank)
        decoded_items.append((kf, ua, mcaps, maxiom, tuple(m_nodes), troot, broot, m_mfv, m_rank))

    r_cur = _w.compute_r0(nonce, proto, slab_caps, merkle)
    item_results: List[Dict[str, Any]] = []
    for k, (kf, ua, mcaps, maxiom, m_nodes, troot, broot, m_mfv, m_rank) in enumerate(decoded_items):
        ctx.reset_for_unit(k)
        fchk = FrameChecker(ctx, m_nodes, m_mfv, ua, is_item_frame=True)
        ctx.cur_node_idx = troot
        ty_term, ty_sort = fchk.infer_node(troot, ())
        ctx.cur_node_idx = troot
        _expect_sort(ctx, ty_sort)
        ctx.cur_node_idx = broot
        _body_term, body_ty = fchk.infer_node(broot, ())
        ctx.cur_node_idx = broot
        check_le(ctx, 0, body_ty, ty_term)

        vm_records: List[Tuple[int, int, int, int, Sequence[int], Sequence[int]]] = []
        for ni, nd in enumerate(m_nodes):
            if m_mfv[ni] == 0 and nd.op in (_w.OP_SILVM_STEP, _w.OP_SILVM_EXEC):
                ctx.cur_node_idx = ni
                vm_tm, _ = fchk.closed_memo[ni]
                if ni in ctx.closed_vm_res:
                    gst_c = ctx.closed_vm_res[ni][1]
                    vm_records.append((ni, nd.op, gst_c[0], gst_c[1], gst_c[2], gst_c[3]))
                else:
                    wp, wi, gst_in = whnf_full(ctx, vm_tm.args[0]), whnf_full(ctx, vm_tm.args[1]), _ground_vm_state(ctx, vm_tm.args[2])
                    gas_ok = True if nd.op == _w.OP_SILVM_STEP else (whnf_full(ctx, vm_tm.args[3]).tag == "W64Lit")
                    if wp.tag == "SliceLit" and wi.tag == "SliceLit" and gst_in is not None and gas_ok:
                        gst_out = _ground_vm_state(ctx, whnf_full(ctx, vm_tm))
                        assert gst_out is not None
                        vm_records.append((ni, nd.op, gst_out[0], gst_out[1], gst_out[2], gst_out[3]))

        vm_summary = _w.compute_vm_summary(vm_records)
        m_hashes = _w.compute_dag_canon_hashes(m_nodes, import_cids, word_slices)
        m_cid = _w.compute_claim_cid(mcaps, maxiom, ua, m_hashes[troot]) if kf == _w.KIND_THM else _w.compute_def_cid(mcaps, maxiom, ua, m_hashes[troot], m_hashes[broot])
        r_cur = _w.compute_r_next(r_cur, k, kf, m_cid, m_rank, mcaps, maxiom, len(m_nodes), vm_summary)
        item_results.append({"item_idx": k, "kind": "THM" if kf == _w.KIND_THM else "DEF", "cid": m_cid.hex(), "rank": m_rank, "univ_arity": ua, "node_count": len(m_nodes), "vm_summary": vm_summary})

    r_hex = r_cur.hex()
    return {
        "ok": True, "status": "OK", "exit_code": 0, "r_n": r_hex, "r_n_bytes": r_cur,
        "item_count": item_count, "vm_steps": ctx.slab_vm_steps, "slab_vm_steps": ctx.slab_vm_steps,
        "content_merkle_root": merkle.hex(), "units": item_results, "line": f"OK {r_hex} {item_count} {ctx.slab_vm_steps}",
    }


def verify_slab_bytes(data: bytes, nonce: bytes, *, ictx_len: int = 0) -> Dict[str, Any]:
    """Public Python API for Step 1C 3-way differential fuzzing (`C99 == Rust == RefOracle`)."""
    prev_rec = sys.getrecursionlimit()
    if prev_rec < 16384:
        sys.setrecursionlimit(16384)
    try:
        return _verify_slab_core(data, nonce, ictx_len=ictx_len)
    except OracleError as oe:
        return {
            "ok": False, "status": "ERR", "exit_code": oe.exit_code, "phase": oe.phase, "code_id": oe.code_id,
            "item_idx": oe.item_idx, "node_idx": oe.node_idx, "detail": oe.detail,
            "line": f"ERR {oe.phase} {oe.code_id} {oe.item_idx} {oe.node_idx}",
        }
    finally:
        if prev_rec < 16384:
            sys.setrecursionlimit(prev_rec)


# ---------------------------------------------------------------------------
# Comprehensive `--self-test` (64/64 Goldens + `ictx_len=1` + 25 Negative Rejects)
# ---------------------------------------------------------------------------

def _build_thm(nodes: Sequence[DagNode], troot: int, broot: int, ws: Sequence[int] = ()) -> bytes:
    za, _ = _w.encode_zone_a((_w.ItemSpec(_w.KIND_THM, 0, 0, 0, tuple(nodes), troot, broot),), (), ws)
    return za


def _run_self_test() -> None:
    gdir = Path(__file__).resolve().parent.joinpath("golden")
    manifest = json.loads(gdir.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    nonce = bytes.fromhex("0123456789abcdef0123456789abcdef")
    fixtures = manifest["fixtures"]
    assert len(fixtures) == 64
    sample_rn: Dict[str, str] = {}
    total_items_checked = 0

    for fx in fixtures:
        gid = fx["id"]
        raw = gdir.joinpath(fx["file"]).read_bytes()
        res = verify_slab_bytes(raw, nonce, ictx_len=0)
        assert res["ok"] and res["exit_code"] == 0, f"{gid} failed: {res}"
        assert res["content_merkle_root"] == fx["content_merkle_root"] and res["item_count"] == fx["item_count"]
        for m_got, m_exp in zip(res["units"], fx["units"]):
            assert (m_got["kind"], m_got["cid"], m_got["rank"], m_got["node_count"]) == (m_exp["kind"], m_exp["cid"], m_exp["rank"], m_exp["node_count"])
            total_items_checked += 1
        res_sym = verify_slab_bytes(raw, nonce, ictx_len=1)
        assert res_sym["ok"] and res_sym["r_n"] == res["r_n"] and res_sym["vm_steps"] == 0, f"{gid} ictx_len=1 mismatch"
        sample_rn[gid] = res["r_n"]

    emp_pos = _build_thm((
        DagNode(_w.OP_LAM, (TermRef.inline_prim(1), TermRef.inline_prim(7))),
        DagNode(_w.OP_LAM, (TermRef.inline_prim(1), TermRef.inline_var(0))),
        DagNode(_w.OP_APP, (TermRef.local(1), TermRef.inline_var(0))),
        DagNode(_w.OP_EMPTY_REC, (TermRef.local(0), TermRef.local(2))),
        DagNode(_w.OP_EMPTY_REC, (TermRef.local(0), TermRef.inline_var(0))),
        DagNode(_w.OP_IDF, (TermRef.inline_prim(7), TermRef.local(3), TermRef.local(4))),
        DagNode(_w.OP_PI, (TermRef.inline_prim(1), TermRef.local(5))),
        DagNode(_w.OP_REFL_F, (TermRef.inline_prim(7), TermRef.local(4))),
        DagNode(_w.OP_LAM, (TermRef.inline_prim(1), TermRef.local(7))),
    ), 6, 8)
    assert verify_slab_bytes(emp_pos, nonce)["ok"]

    neg_checks = 0

    def _expect_err(slab_b: bytes, exp_phase: str, exp_code: int, exp_exit: int = 1) -> None:
        nonlocal neg_checks
        r = verify_slab_bytes(slab_b, nonce)
        assert not r["ok"] and r["phase"] == exp_phase and r["code_id"] == exp_code and r["exit_code"] == exp_exit, f"got {r}, expected {exp_phase} {exp_code}"
        neg_checks += 1

    _expect_err(_build_thm((DagNode(_w.OP_SORT, payload=(0, Level.const(1))), DagNode(_w.OP_SORT, payload=(1, L_ZERO))), 0, 1), "INFER", 607)
    _expect_err(_build_thm((DagNode(_w.OP_EQS, (TermRef.inline_prim(2), TermRef.inline_prim(3), TermRef.inline_prim(3))), DagNode(_w.OP_REFL_S, (TermRef.inline_prim(2), TermRef.inline_prim(3))), DagNode(_w.OP_IDF, (TermRef.local(0), TermRef.local(1), TermRef.local(1))), DagNode(_w.OP_REFL_F, (TermRef.local(0), TermRef.local(1)))), 2, 3), "INFER", 607)
    _expect_err(_build_thm((DagNode(_w.OP_IDF, (TermRef.inline_prim(4), TermRef.inline_prim(6), TermRef.inline_var(0))), DagNode(_w.OP_EQS, (TermRef.inline_prim(2), TermRef.inline_prim(3), TermRef.inline_prim(3))), DagNode(_w.OP_LAM, (TermRef.local(0), TermRef.local(1))), DagNode(_w.OP_LAM, (TermRef.inline_prim(4), TermRef.local(2))), DagNode(_w.OP_REFL_S, (TermRef.inline_prim(2), TermRef.inline_prim(3))), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(4), TermRef.inline_prim(6))), DagNode(_w.OP_J_F, (TermRef.inline_prim(4), TermRef.inline_prim(6), TermRef.local(3), TermRef.local(4), TermRef.inline_prim(6), TermRef.local(5)))), 1, 6), "INFER", 607)
    _expect_err(_build_thm((DagNode(_w.OP_EQS, (TermRef.inline_prim(4), TermRef.inline_prim(6), TermRef.inline_prim(6))), DagNode(_w.OP_LAM, (TermRef.local(0), TermRef.local(0))), DagNode(_w.OP_REFL_S, (TermRef.inline_prim(4), TermRef.inline_prim(6))), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(4), TermRef.inline_prim(6))), DagNode(_w.OP_K_S, (TermRef.inline_prim(4), TermRef.inline_prim(6), TermRef.local(1), TermRef.local(2), TermRef.local(3)))), 0, 4), "CONV", 701)
    _expect_err(_build_thm((DagNode(_w.OP_EQS, (TermRef.inline_prim(4), TermRef.inline_prim(6), TermRef.inline_prim(6))), DagNode(_w.OP_LAM, (TermRef.local(0), TermRef.inline_prim(2))), DagNode(_w.OP_REFL_S, (TermRef.inline_prim(4), TermRef.inline_prim(6))), DagNode(_w.OP_K_S, (TermRef.inline_prim(4), TermRef.inline_prim(6), TermRef.local(1), TermRef.inline_prim(3), TermRef.local(2)))), 0, 3), "INFER", 607)
    _expect_err(_build_thm((DagNode(_w.OP_EQS, (TermRef.inline_prim(4), TermRef.inline_prim(6), TermRef.inline_var(0))), DagNode(_w.OP_LAM, (TermRef.local(0), TermRef.inline_prim(2))), DagNode(_w.OP_LAM, (TermRef.inline_prim(4), TermRef.local(1))), DagNode(_w.OP_REFL_S, (TermRef.inline_prim(4), TermRef.inline_prim(6))), DagNode(_w.OP_J_S, (TermRef.inline_prim(4), TermRef.inline_prim(6), TermRef.local(2), TermRef.inline_prim(3), TermRef.inline_prim(6), TermRef.local(3))), DagNode(_w.OP_UNIT)), 5, 4), "INFER", 607)

    valid_za = bytearray(_build_thm((DagNode(_w.OP_SORT, payload=(0, Level.const(1))), DagNode(_w.OP_SORT, payload=(0, L_ZERO))), 0, 1))
    dag_off_7, m_tbl_off = _u32(valid_za, 84), _u32(valid_za, 68)
    raw_bad_node = bytes([_w.OP_SORT, 0]) + _w.encode_uleb32(65535) + bytes([0, _w.OP_SORT, 0, 0, 0])
    valid_za[88:92] = valid_za[m_tbl_off + 28 : m_tbl_off + 32] = len(raw_bad_node).to_bytes(4, "little")
    valid_za[dag_off_7 : dag_off_7 + len(raw_bad_node)] = raw_bad_node
    _expect_err(bytes(valid_za), "DAG", 510)

    _expect_err(_build_thm((DagNode(_w.OP_SORT, payload=(0, Level.const(65534))), DagNode(_w.OP_IDF, (TermRef.inline_prim(2), TermRef.inline_prim(3), TermRef.inline_prim(3))), DagNode(_w.OP_LAM, (TermRef.local(0), TermRef.inline_prim(3)))), 1, 2), "INFER", 601)
    imp_ov_n = (DagNode(_w.OP_SORT, payload=(0, Level.param(0, 32001))), DagNode(_w.OP_SORT, payload=(0, Level.param(0, 32000))))
    imp_ov_h = _w.compute_dag_canon_hashes(imp_ov_n, (), ())
    imp_ov = _w.ImportSigSpec(_w.compute_def_cid(0, 0, 1, imp_ov_h[0], imp_ov_h[1]), 0, 0, 0, 1, _w.KIND_DEF, imp_ov_n, 0, 1)
    za_ov, _ = _w.encode_zone_a((_w.ItemSpec(_w.KIND_THM, 0, 0, 0, (DagNode(_w.OP_SORT, payload=(0, L_ZERO)), DagNode(_w.OP_CONST, payload=(0, (Level.const(33535),)))), 0, 1),), (imp_ov,))
    _expect_err(za_ov, "INFER", 601)
    _expect_err(_build_thm((DagNode(_w.OP_SORT, payload=(0, Level.const(2))), DagNode(_w.OP_LIFT, (TermRef.inline_prim(7),), payload=(Level.const(1), Level.const(2)))), 0, 1), "INFER", 608)
    _expect_err(_build_thm((DagNode(_w.OP_SORT, payload=(0, Level.const(3))), DagNode(_w.OP_LIFT, (TermRef.inline_prim(7),), payload=(L_ZERO, Level.const(1))), DagNode(_w.OP_LIFT, (TermRef.inline_prim(7),), payload=(L_ZERO, Level.const(2))), DagNode(_w.OP_IDF, (TermRef.local(0), TermRef.local(1), TermRef.local(2))), DagNode(_w.OP_REFL_F, (TermRef.local(0), TermRef.local(1)))), 3, 4), "CONV", 701)

    z_r = TermRef.local(1)
    _expect_err(_build_thm((DagNode(_w.OP_WORD_SLICE_LIT, payload=(0, 1)), DagNode(_w.OP_W64_LIT, payload=0), DagNode(_w.OP_WORD_SLICE_LIT, payload=(1, 0)), DagNode(_w.OP_MK_VM_STATE, (z_r,) * 18 + (TermRef.local(2),)), DagNode(_w.OP_SILVM_STEP, (TermRef.local(0), TermRef.local(2), TermRef.local(3))), DagNode(_w.OP_VM_STATUS, (TermRef.local(4),)), DagNode(_w.OP_IDF, (TermRef.inline_prim(9), TermRef.local(5), z_r)), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(9), z_r))), 6, 7, ws=(15 << 58,)), "CONV", 701)
    _expect_err(_build_thm((DagNode(_w.OP_WORD_SLICE_LIT, payload=(0, 1)), DagNode(_w.OP_W64_LIT, payload=0), DagNode(_w.OP_W64_LIT, payload=1), DagNode(_w.OP_WORD_SLICE_LIT, payload=(1, 0)), DagNode(_w.OP_MK_VM_STATE, (TermRef.local(1),) * 18 + (TermRef.local(3),)), DagNode(_w.OP_SILVM_STEP, (TermRef.local(0), TermRef.local(3), TermRef.local(4))), DagNode(_w.OP_VM_STATUS, (TermRef.local(5),)), DagNode(_w.OP_IDF, (TermRef.inline_prim(9), TermRef.local(6), TermRef.local(2))), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(9), TermRef.local(2)))), 7, 8, ws=((20 << 58) | 1,)), "CONV", 701)
    _expect_err(_build_thm((DagNode(_w.OP_WORD_SLICE_LIT, payload=(0, 0)), DagNode(_w.OP_W64_LIT, payload=0), DagNode(_w.OP_MK_VM_STATE, (TermRef.local(1),) * 18 + (TermRef.local(0),)), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(4), TermRef.inline_prim(6))), DagNode(_w.OP_AX_SILVM_EXEC_STEP, (TermRef.local(0), TermRef.local(0), TermRef.local(2), TermRef.local(1), TermRef.local(3))), DagNode(_w.OP_IDF, (TermRef.inline_prim(11), TermRef.local(2), TermRef.local(2)))), 5, 4), "CONV", 701)
    _expect_err(_build_thm((DagNode(_w.OP_W64_LIT, payload=0), DagNode(_w.OP_W64_LIT, payload=1), DagNode(_w.OP_SLICE_ZERO, (TermRef.local(0),)), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(4), TermRef.inline_prim(5))), DagNode(_w.OP_AX_SLICE_GET_SET_EQ, (TermRef.local(2), TermRef.local(0), TermRef.local(1), TermRef.local(3))), DagNode(_w.OP_IDF, (TermRef.inline_prim(9), TermRef.local(0), TermRef.local(1)))), 5, 4), "CONV", 701)
    _expect_err(_build_thm((DagNode(_w.OP_W64_LIT, payload=SLICE_CAP + 9), DagNode(_w.OP_SLICE_ZERO, (TermRef.local(0),)), DagNode(_w.OP_SLICE_LEN, (TermRef.local(1),)), DagNode(_w.OP_IDF, (TermRef.inline_prim(9), TermRef.local(2), TermRef.local(0))), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(9), TermRef.local(0)))), 3, 4), "CONV", 701)
    _expect_err(_build_thm((DagNode(_w.OP_W64_LIT, payload=0), DagNode(_w.OP_W64_LIT, payload=W64_MASK), DagNode(_w.OP_W64_LIT, payload=1), DagNode(_w.OP_W64_SUB_BOUT, (TermRef.local(0), TermRef.local(1), TermRef.local(2))), DagNode(_w.OP_IDF, (TermRef.inline_prim(9), TermRef.local(3), TermRef.local(0))), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(9), TermRef.local(0)))), 4, 5), "CONV", 701)
    _expect_err(_build_thm((DagNode(_w.OP_EQS, (TermRef.inline_prim(2), TermRef.inline_prim(3), TermRef.inline_prim(3))), DagNode(_w.OP_LAM, (TermRef.inline_prim(9), TermRef.local(0))), DagNode(_w.OP_REFL_S, (TermRef.inline_prim(2), TermRef.inline_prim(3))), DagNode(_w.OP_W64_LIT, payload=1), DagNode(_w.OP_W64_EQ, (TermRef.inline_var(0), TermRef.local(3))), DagNode(_w.OP_IDF, (TermRef.inline_prim(4), TermRef.local(4), TermRef.inline_prim(5))), DagNode(_w.OP_LAM, (TermRef.local(0), TermRef.local(2))), DagNode(_w.OP_LAM, (TermRef.local(5), TermRef.local(6))), DagNode(_w.OP_LAM, (TermRef.inline_prim(9), TermRef.local(7))), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(4), TermRef.inline_prim(5))), DagNode(_w.OP_AX_W64_BIN_REC_STEP_F, (TermRef.local(1), TermRef.local(2), TermRef.local(8), TermRef.local(3), TermRef.local(9)))), 0, 10), "INFER", 607)
    _expect_err(_build_thm((DagNode(_w.OP_LAM, (TermRef.inline_prim(9), TermRef.inline_prim(2))), DagNode(_w.OP_W64_LIT, payload=1), DagNode(_w.OP_W64_EQ, (TermRef.inline_var(0), TermRef.local(1))), DagNode(_w.OP_IDF, (TermRef.inline_prim(4), TermRef.local(2), TermRef.inline_prim(5))), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.inline_prim(3))), DagNode(_w.OP_LAM, (TermRef.local(3), TermRef.local(4))), DagNode(_w.OP_LAM, (TermRef.inline_prim(9), TermRef.local(5))), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(4), TermRef.inline_prim(5))), DagNode(_w.OP_AX_W64_BIN_REC_STEP_S, (TermRef.local(0), TermRef.inline_prim(3), TermRef.local(6), TermRef.local(1), TermRef.local(7))), DagNode(_w.OP_UNIT)), 9, 8), "INFER", 607)
    _expect_err(_build_thm((DagNode(_w.OP_W64_LIT, payload=0), DagNode(_w.OP_AX_W64_EQ_REFL, (TermRef.local(0),)), DagNode(_w.OP_IDF, (TermRef.inline_prim(4), TermRef.inline_prim(6), TermRef.inline_var(0))), DagNode(_w.OP_LAM, (TermRef.local(2), TermRef.inline_prim(7))), DagNode(_w.OP_LAM, (TermRef.inline_prim(4), TermRef.local(3))), DagNode(_w.OP_J_F, (TermRef.inline_prim(4), TermRef.inline_prim(6), TermRef.local(4), TermRef.inline_prim(8), TermRef.inline_prim(6), TermRef.local(1))), DagNode(_w.OP_IDF, (TermRef.inline_prim(7), TermRef.local(5), TermRef.inline_prim(8))), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(7), TermRef.inline_prim(8)))), 6, 7), "CONV", 701)
    _expect_err(_build_thm((DagNode(_w.OP_SORT, payload=(0, L_ZERO)), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.inline_prim(2))), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.inline_prim(8))), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.local(2))), DagNode(_w.OP_LAM, (TermRef.inline_prim(7), TermRef.inline_prim(3))), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.local(4))), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.local(5))), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.inline_prim(5))), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.local(7))), DagNode(_w.OP_EQS, (TermRef.inline_prim(2), TermRef.inline_prim(3), TermRef.inline_prim(3))), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.local(9))), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.local(10))), DagNode(_w.OP_LAM, (TermRef.local(9), TermRef.inline_prim(3))), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.local(12))), DagNode(_w.OP_LAM, (TermRef.inline_prim(2), TermRef.local(13))), DagNode(_w.OP_IW, (TermRef.inline_prim(2), TermRef.local(1), TermRef.local(3), TermRef.local(6), TermRef.local(8), TermRef.local(11), TermRef.local(14), TermRef.inline_prim(3)), payload=0)), 0, 15), "INFER", 607)
    _expect_err(_build_thm((DagNode(_w.OP_LAM, (TermRef.inline_prim(4), TermRef.inline_prim(3))), DagNode(_w.OP_BOOL_REC, (TermRef.local(0), TermRef.inline_prim(3), TermRef.inline_prim(3), TermRef.inline_prim(6))), DagNode(_w.OP_UNIT)), 2, 1), "INFER", 609)

    bad_imp_n = (DagNode(_w.OP_TRUE),)
    bad_imp_h = _w.compute_dag_canon_hashes(bad_imp_n, (), ())
    za_408, _ = _w.encode_zone_a((_w.ItemSpec(_w.KIND_THM, 0, 0, 0, (DagNode(_w.OP_UNIT), DagNode(_w.OP_TT)), 0, 1),), (_w.ImportSigSpec(_w.compute_claim_cid(0, 0, 0, bad_imp_h[0]), 0, 0, 0, 0, _w.KIND_THM, bad_imp_n, 0, None),))
    _expect_err(za_408, "IMPORT", 408)

    za_308 = bytearray(_build_thm((DagNode(_w.OP_UNIT), DagNode(_w.OP_TT)), 0, 1, ws=(42,)))
    m1_off = _u32(za_308, 84)
    za_308[88:92] = (32).to_bytes(4, "little")
    za_308[m1_off + 32 : m1_off + 64] = b"\x00" * 32
    r_308 = verify_slab_bytes(bytes(za_308), nonce)
    assert not r_308["ok"] and (r_308["phase"], r_308["code_id"], r_308["item_idx"], r_308["node_idx"]) == ("TLV", 308, 1, 0)
    neg_checks += 1

    # Multi-fault TLV precedence: 308 (bad ITEM_TABLE len) beats 309 (non-empty IMPORT_CUTS)
    za_308_309 = bytearray(4096)
    za_308_309[0:8] = _w.MAGIC_ZONE_A
    za_308_309[8:12] = _w.PROTO_V3_1.to_bytes(4, "little")
    za_308_309[24:28] = (4096).to_bytes(4, "little")
    za_308_309[28:32] = (1).to_bytes(4, "little")
    za_308_309[32:34] = (3).to_bytes(2, "little")
    for idx_t, (tg_t, of_t, ln_t) in enumerate(((_w.TLV_CRIT_IMPORT_CUTS, 128, 136), (_w.TLV_CRIT_ITEM_TABLE, 320, 32), (_w.TLV_CRIT_ITEM_DAG_ARENA, 384, 2))):
        do_t = 64 + 16 * idx_t
        za_308_309[do_t : do_t + 12] = tg_t.to_bytes(2, "little") + (1).to_bytes(2, "little") + of_t.to_bytes(4, "little") + ln_t.to_bytes(4, "little")
    za_308_309[128:132] = (1).to_bytes(4, "little")
    _expect_err(bytes(za_308_309), "TLV", 308)

    # Multi-fault TLV precedence: 307 (missing 0x0004 when import_sig_count > 0) beats 308 (bad IMPORT_SIGS pad/len)
    za_307_308 = bytearray(za_308_309)
    za_307_308[64:66] = _w.TLV_CRIT_IMPORT_SIGS.to_bytes(2, "little")
    za_307_308[132:136] = (9).to_bytes(4, "little")
    _expect_err(bytes(za_307_308), "TLV", 307)

    # Single-item node_count > 2^24 -> TLV 310; two-item sum(node_count) > 2^24 -> TLV 311
    za_310_nc = bytearray(_build_thm((DagNode(_w.OP_UNIT), DagNode(_w.OP_TT)), 0, 1))
    mt_off_nc = _u32(za_310_nc, 68)
    za_310_nc[mt_off_nc + 32 : mt_off_nc + 36] = (_w.MAX_SLAB_NODES + 1).to_bytes(4, "little")
    _expect_err(bytes(za_310_nc), "TLV", 310)
    za_311_nc, _ = _w.encode_zone_a((_w.ItemSpec(_w.KIND_THM, 0, 0, 0, (DagNode(_w.OP_UNIT), DagNode(_w.OP_TT)), 0, 1), _w.ItemSpec(_w.KIND_THM, 0, 0, 0, (DagNode(_w.OP_UNIT), DagNode(_w.OP_TT)), 0, 1)))
    za_311_b = bytearray(za_311_nc)
    mt2_off = _u32(za_311_b, 68)
    za_311_b[mt2_off + 32 : mt2_off + 36] = (_w.MAX_SLAB_NODES).to_bytes(4, "little")
    _expect_err(bytes(za_311_b), "TLV", 311)

    _expect_err(_build_thm((DagNode(_w.OP_W64_LIT, payload=SLICE_CAP), DagNode(_w.OP_SLICE_ZERO, (TermRef.local(0),)), DagNode(_w.OP_W64_LIT, payload=0), DagNode(_w.OP_W64_LIT, payload=1), DagNode(_w.OP_SLICE_SET, (TermRef.local(1), TermRef.local(2), TermRef.local(3))), DagNode(_w.OP_SLICE_SET, (TermRef.local(4), TermRef.local(2), TermRef.local(2))), DagNode(_w.OP_SLICE_SET, (TermRef.local(5), TermRef.local(2), TermRef.local(3))), DagNode(_w.OP_SLICE_SET, (TermRef.local(6), TermRef.local(2), TermRef.local(2))), DagNode(_w.OP_IDF, (TermRef.inline_prim(10), TermRef.local(7), TermRef.local(1))), DagNode(_w.OP_REFL_F, (TermRef.inline_prim(10), TermRef.local(1)))), 8, 9), "BUDGET", 804, exp_exit=2)

    print(
        f"ref_oracle self-test PASS: 64/64 golden slabs ({total_items_checked} items) + ictx_len=1 confluence "
        f"+ {neg_checks} negative soundness rejects PASS."
    )
    for k_id in ("G001", "G029", "G056", "G060"):
        print(f"  {k_id} R_N (nonce=0123..ef): {sample_rn[k_id]}")


# ---------------------------------------------------------------------------
# Standalone CLI Entrypoint (`verify <slab> [--cas <dir>] --nonce <32hex>`)
# ---------------------------------------------------------------------------

def _parse_hex_nonce(s: str) -> Optional[bytes]:
    return bytes.fromhex(s) if (len(s) == 32 and all(ch in "0123456789abcdefABCDEF" for ch in s)) else None


def _cli_main(argv: Sequence[str]) -> int:
    if len(argv) == 2 and argv[1] == "--self-test":
        _run_self_test()
        return 0
    if len(argv) < 5 or argv[1] != "verify":
        print("ERR IO 101 0 0")
        return 3
    slab_arg, nonce_hex, i = argv[2], None, 3
    while i < len(argv):
        if argv[i] == "--nonce" and i + 1 < len(argv) and nonce_hex is None:
            nonce_hex = argv[i + 1]
            i += 2
        elif argv[i] == "--cas" and i + 1 < len(argv):
            i += 2
        else:
            print("ERR IO 101 0 0")
            return 3
    nonce_b = _parse_hex_nonce(nonce_hex) if nonce_hex is not None else None
    if nonce_b is None:
        print("ERR IO 101 0 0")
        return 3
    p = Path(slab_arg)
    try:
        st = p.stat()
    except OSError:
        print("ERR IO 102 0 0" if not p.exists() else "ERR IO 103 0 0")
        return 3
    if st.st_size < 64:
        print("ERR IO 103 0 0")
        return 3
    try:
        raw = p.read_bytes()
    except OSError:
        print("ERR IO 104 0 0")
        return 3
    res = verify_slab_bytes(raw, nonce_b)
    print(res["line"])
    return int(res["exit_code"])


if __name__ == "__main__":
    sys.exit(_cli_main(sys.argv))
