"""Ergonomic named-binder Python Proof Builder DSL for SLIR v3.3 / 2LTT-Silicon Module A.

Clean-Sheet Master Plan v3.3 (2LTT-Silicon x SILICON-GENESIS).
Provides automatic De Bruijn index resolution, Church-annotation helpers,
bottom-up DAG hash-consing deduplication, WordSliceArena interning, ImportSig
chaining, and verified `.slab` emission via `units/slir_v3.py`.

100% pure-integer, zero floats.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Any, Callable, Dict, Iterable, List, NamedTuple, Optional, Sequence, Set, Tuple, Union

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import slir_v3 as M  # type: ignore
    import silvm_asm as S  # type: ignore
else:
    from . import slir_v3 as M
    from . import silvm_asm as S


# ---------------------------------------------------------------------------
# Universe Level DSL Helpers
# ---------------------------------------------------------------------------

LevelLike = Union[int, M.Level]


def lvl(u: LevelLike) -> M.Level:
    if isinstance(u, M.Level):
        return u
    return M.Level.const(int(u))


def lparam(idx: int, off: int = 0) -> M.Level:
    return M.Level.param(idx, off)


def lsucc(u: LevelLike) -> M.Level:
    return lvl(u).succ()


def lmax(*levels: LevelLike) -> M.Level:
    if not levels:
        return M.Level.const(0)
    acc = lvl(levels[0])
    for item in levels[1:]:
        acc = acc.max_with(lvl(item))
    return acc


# ---------------------------------------------------------------------------
# Named-Binder AST Expression Tree (`Expr`)
# ---------------------------------------------------------------------------

_NEXT_BINDER_ID: List[int] = [1]


def _fresh_binder_id() -> int:
    bid = _NEXT_BINDER_ID[0]
    _NEXT_BINDER_ID[0] = bid + 1
    return bid


class ImportHandle(NamedTuple):
    index: int
    cid: bytes
    kind: int
    univ_arity: int
    rank: int


class Expr:
    """Immutable named-binder AST node compiled to a deduplicated SLIR v3.3 DAG."""

    __slots__ = ("kind", "op", "args", "payload", "binder_id", "binder_name")

    def __init__(
        self,
        kind: str,
        *,
        op: int = 0,
        args: Tuple["Expr", ...] = (),
        payload: Any = None,
        binder_id: int = 0,
        binder_name: str = "",
    ) -> None:
        self.kind = kind              # "bvar", "raw_var", "node", "slice_words", "const"
        self.op = op
        self.args = args
        self.payload = payload
        self.binder_id = binder_id
        self.binder_name = binder_name

    def __call__(self, *fn_args: "Expr") -> "Expr":
        return app(self, *fn_args)


def _node(op: int, *args: Expr, payload: Any = None, binder_id: int = 0, binder_name: str = "") -> Expr:
    return Expr("node", op=op, args=args, payload=payload, binder_id=binder_id, binder_name=binder_name)


def raw_var(db_idx: int) -> Expr:
    """Explicit De Bruijn variable (for low-level tests)."""
    return Expr("raw_var", op=M.OP_VAR, payload=int(db_idx))


def const(imp: Union[int, ImportHandle], levels: Sequence[LevelLike] = ()) -> Expr:
    """Reference an ImportSig entry with optional universe level arguments."""
    idx = imp.index if isinstance(imp, ImportHandle) else int(imp)
    lv_tuple = tuple(lvl(x) for x in levels)
    if isinstance(imp, ImportHandle) and len(lv_tuple) != imp.univ_arity:
        raise ValueError(f"Import {idx} expects {imp.univ_arity} universe args, got {len(lv_tuple)}")
    return Expr("const", op=M.OP_CONST, payload=(idx, lv_tuple))


# Core staged universes, Pi, Lam, App, Sigma, Pair, Fst, Snd, Lift
def sort(stage: int, u: LevelLike = 0) -> Expr:
    return _node(M.OP_SORT, payload=(int(stage), lvl(u)))


def sort_f(u: LevelLike = 0) -> Expr:
    return sort(M.STAGE_F, u)


def sort_s(u: LevelLike = 0) -> Expr:
    return sort(M.STAGE_S, u)


def pi(name: str, dom: Expr, cod_fn: Union[Callable[[Expr], Expr], Expr]) -> Expr:
    bid = _fresh_binder_id()
    if callable(cod_fn):
        v = Expr("bvar", binder_id=bid, binder_name=name)
        cod = cod_fn(v)
    else:
        cod = cod_fn
    return _node(M.OP_PI, dom, cod, binder_id=bid, binder_name=name)


def arrow(dom: Expr, cod: Expr) -> Expr:
    return pi("_", dom, lambda _: cod)


def pis(binders: Sequence[Tuple[str, Expr]], body_fn: Callable[..., Expr]) -> Expr:
    """Nested Pi telescope: pis([('x', A), ('y', B)], lambda x, y: body)."""
    def _build(idx: int, bound: List[Expr]) -> Expr:
        if idx == len(binders):
            return body_fn(*bound)
        nm, dom = binders[idx]
        return pi(nm, dom, lambda v: _build(idx + 1, bound + [v]))
    return _build(0, [])


def lam(name: str, dom: Expr, body_fn: Union[Callable[[Expr], Expr], Expr]) -> Expr:
    bid = _fresh_binder_id()
    if callable(body_fn):
        v = Expr("bvar", binder_id=bid, binder_name=name)
        body = body_fn(v)
    else:
        body = body_fn
    return _node(M.OP_LAM, dom, body, binder_id=bid, binder_name=name)


def lams(binders: Sequence[Tuple[str, Expr]], body_fn: Callable[..., Expr]) -> Expr:
    """Nested Lam telescope: lams([('x', A), ('y', B)], lambda x, y: body)."""
    def _build(idx: int, bound: List[Expr]) -> Expr:
        if idx == len(binders):
            return body_fn(*bound)
        nm, dom = binders[idx]
        return lam(nm, dom, lambda v: _build(idx + 1, bound + [v]))
    return _build(0, [])


def app(fn: Expr, *args: Expr) -> Expr:
    cur = fn
    for a in args:
        cur = _node(M.OP_APP, cur, a)
    return cur


def sigma(name: str, fst_ty: Expr, snd_fn: Union[Callable[[Expr], Expr], Expr]) -> Expr:
    bid = _fresh_binder_id()
    if callable(snd_fn):
        v = Expr("bvar", binder_id=bid, binder_name=name)
        snd_ty = snd_fn(v)
    else:
        snd_ty = snd_fn
    return _node(M.OP_SIGMA, fst_ty, snd_ty, binder_id=bid, binder_name=name)


def prod(a: Expr, b: Expr) -> Expr:
    return sigma("_", a, lambda _: b)


def pair(sigma_ty: Expr, fst_val: Expr, snd_val: Expr) -> Expr:
    return _node(M.OP_PAIR, sigma_ty, fst_val, snd_val)


def fst(p: Expr) -> Expr:
    return _node(M.OP_FST, p)


def snd(p: Expr) -> Expr:
    return _node(M.OP_SND, p)


def lift(u: LevelLike, v: LevelLike, a_ty: Expr) -> Expr:
    return _node(M.OP_LIFT, a_ty, payload=(lvl(u), lvl(v)))


def lift_intro(u: LevelLike, v: LevelLike, a_ty: Expr, x: Expr) -> Expr:
    return _node(M.OP_LIFT_INTRO, a_ty, x, payload=(lvl(u), lvl(v)))


def lift_lower(e: Expr) -> Expr:
    return _node(M.OP_LIFT_LOWER, e)


# Discrete Fibrant Bases (`Sort(F, 0)`)
def empty() -> Expr:
    return _node(M.OP_EMPTY)


def empty_rec(motive: Expr, e: Expr) -> Expr:
    return _node(M.OP_EMPTY_REC, motive, e)


def unit() -> Expr:
    return _node(M.OP_UNIT)


def tt() -> Expr:
    return _node(M.OP_TT)


def bool_t() -> Expr:
    return _node(M.OP_BOOL)


def false_v() -> Expr:
    return _node(M.OP_FALSE)


def true_v() -> Expr:
    return _node(M.OP_TRUE)


def bool_rec(motive: Expr, bf: Expr, bt: Expr, b: Expr) -> Expr:
    return _node(M.OP_BOOL_REC, motive, bf, bt, b)


def nat() -> Expr:
    return _node(M.OP_NAT)


def zero() -> Expr:
    return _node(M.OP_ZERO)


def succ(n: Expr) -> Expr:
    return _node(M.OP_SUCC, n)


def nat_lit(k: int) -> Expr:
    if k < 0:
        raise ValueError(f"nat_lit requires k >= 0, got {k}")
    cur = zero()
    for _ in range(k):
        cur = succ(cur)
    return cur


def nat_rec(motive: Expr, z: Expr, s_step: Expr, n: Expr) -> Expr:
    return _node(M.OP_NAT_REC, motive, z, s_step, n)


# Large-Index Hybrid IW
def iw(
    stage: int,
    idx_ty: Expr,
    a_fam: Expr,
    k_fin: Expr,
    r_fin: Expr,
    has_inf: Expr,
    b_fam: Expr,
    r_inf: Expr,
    idx_val: Expr,
) -> Expr:
    return _node(M.OP_IW, idx_ty, a_fam, k_fin, r_fin, has_inf, b_fam, r_inf, idx_val, payload=int(stage))


def iw_f(
    idx_ty: Expr, a_fam: Expr, k_fin: Expr, r_fin: Expr, has_inf: Expr, b_fam: Expr, r_inf: Expr, idx_val: Expr
) -> Expr:
    return iw(M.STAGE_F, idx_ty, a_fam, k_fin, r_fin, has_inf, b_fam, r_inf, idx_val)


def iw_s(
    idx_ty: Expr, a_fam: Expr, k_fin: Expr, r_fin: Expr, has_inf: Expr, b_fam: Expr, r_inf: Expr, idx_val: Expr
) -> Expr:
    return iw(M.STAGE_S, idx_ty, a_fam, k_fin, r_fin, has_inf, b_fam, r_inf, idx_val)


def sup(iw_ty: Expr, a: Expr, c_fin: Expr, c_inf: Expr) -> Expr:
    return _node(M.OP_SUP, iw_ty, a, c_fin, c_inf)


def iw_rec(motive: Expr, step: Expr, w: Expr) -> Expr:
    return _node(M.OP_IW_REC, motive, step, w)


def unit_at(stage: int, u: LevelLike = 0) -> Expr:
    """Canonical universe-polymorphic, stage-safe UnitAt(s, u) (`spec/2LTT-SILICON-A.md` §6.2)."""
    if stage == M.STAGE_F:
        return lift(0, u, unit())
    if stage == M.STAGE_S:
        return lift(0, u, eqs(unit(), tt(), tt()))
    raise ValueError(f"Invalid stage for unit_at: {stage}")


def tt_at(stage: int, u: LevelLike = 0) -> Expr:
    """Canonical universe-polymorphic, stage-safe ttAt(s, u) : UnitAt(s, u)."""
    if stage == M.STAGE_F:
        return lift_intro(0, u, unit(), tt())
    if stage == M.STAGE_S:
        return lift_intro(0, u, eqs(unit(), tt(), tt()), refl_s(unit(), tt()))
    raise ValueError(f"Invalid stage for tt_at: {stage}")


def fin_tuple(
    elem_tys: Sequence[Expr],
    elems: Sequence[Expr],
    *,
    stage: int = M.STAGE_F,
    u_w: LevelLike = 0,
) -> Expr:
    """Build Church-annotated right-nested Sigma(..., UnitAt(stage, u_w)) tuple matching `R-IW-CHFIN`."""
    if len(elem_tys) != len(elems):
        raise ValueError("elem_tys and elems must have equal length")
    base_ty = unit_at(stage, u_w)
    base_val = tt_at(stage, u_w)
    if not elems:
        return base_val
    # Right-nested: (e0, (e1, ..., ttAt(stage, u_w)))
    cur_ty = base_ty
    cur_val = base_val
    for t_i, e_i in zip(reversed(elem_tys), reversed(elems)):
        next_ty = prod(t_i, cur_ty)
        cur_val = pair(next_ty, e_i, cur_val)
        cur_ty = next_ty
    return cur_val


# Stratified Equality (`IdF` vs. `EqS`)
def idf(ty: Expr, a: Expr, b: Expr) -> Expr:
    return _node(M.OP_IDF, ty, a, b)


def refl_f(ty: Expr, a: Expr) -> Expr:
    return _node(M.OP_REFL_F, ty, a)


def j_f(ty: Expr, a: Expr, motive: Expr, d: Expr, y: Expr, p: Expr) -> Expr:
    return _node(M.OP_J_F, ty, a, motive, d, y, p)


def eqs(ty: Expr, a: Expr, b: Expr) -> Expr:
    return _node(M.OP_EQS, ty, a, b)


def refl_s(ty: Expr, a: Expr) -> Expr:
    return _node(M.OP_REFL_S, ty, a)


def j_s(ty: Expr, a: Expr, motive: Expr, d: Expr, y: Expr, p: Expr) -> Expr:
    return _node(M.OP_J_S, ty, a, motive, d, y, p)


def k_s(ty: Expr, a: Expr, motive: Expr, d: Expr, e: Expr) -> Expr:
    return _node(M.OP_K_S, ty, a, motive, d, e)


def idf_sym(ty: Expr, a: Expr, b: Expr, p: Expr) -> Expr:
    """Derive symmetry `IdF ty b a` from `p : IdF ty a b` via Paulin-Mohring J_f."""
    motive = lam("y", ty, lambda y: lam("_p", idf(ty, a, y), lambda _: idf(ty, y, a)))
    return j_f(ty, a, motive, refl_f(ty, a), b, p)


def idf_trans(ty: Expr, a: Expr, b: Expr, c: Expr, p: Expr, q: Expr) -> Expr:
    """Derive transitivity `IdF ty a c` from `p : IdF ty a b` and `q : IdF ty b c` via J_f."""
    motive = lam("y", ty, lambda y: lam("_q", idf(ty, b, y), lambda _: idf(ty, a, y)))
    return j_f(ty, b, motive, p, c, q)


def idf_cong(ty_a: Expr, ty_b: Expr, fn: Expr, a: Expr, b: Expr, p: Expr) -> Expr:
    """Derive congruence `IdF ty_b (fn a) (fn b)` from `p : IdF ty_a a b` via J_f."""
    motive = lam("y", ty_a, lambda y: lam("_p", idf(ty_a, a, y), lambda _: idf(ty_b, app(fn, a), app(fn, y))))
    return j_f(ty_a, a, motive, refl_f(ty_b, app(fn, a)), b, p)


# SilVM-0 Types, Literals, State, ALU, Slices, Binary Gas, Execution
def w64() -> Expr:
    return _node(M.OP_WORD64)


def w64_lit(val: int) -> Expr:
    return _node(M.OP_W64_LIT, payload=int(val) & ((1 << 64) - 1))


def word_slice() -> Expr:
    return _node(M.OP_WORD_SLICE)


def word_slice_lit(words: Sequence[int]) -> Expr:
    """Intern a WordSlice literal automatically into the slab's WordSliceArena."""
    tup = tuple(int(w) & ((1 << 64) - 1) for w in words)
    if len(tup) > M.MAX_SLICE_WORDS:
        raise ValueError(f"WordSlice literal len {len(tup)} > {M.MAX_SLICE_WORDS}")
    return Expr("slice_words", op=M.OP_WORD_SLICE_LIT, payload=tup)


def silvm_prog(prog_or_asm: Union[S.SilVMAssembler, Sequence[int]]) -> Expr:
    """Assemble a SilVMAssembler (or take raw u64 word sequence) into a WordSlice literal Expr."""
    if isinstance(prog_or_asm, S.SilVMAssembler):
        words = prog_or_asm.assemble()
    else:
        words = tuple(int(w) & ((1 << 64) - 1) for w in prog_or_asm)
    return word_slice_lit(words)


def vm_state() -> Expr:
    return _node(M.OP_VM_STATE)


def mk_vm_state(pc: Expr, status: Expr, regs16: Sequence[Expr], mem: Expr) -> Expr:
    if len(regs16) != 16:
        raise ValueError(f"mk_vm_state requires exactly 16 register Exprs, got {len(regs16)}")
    return _node(M.OP_MK_VM_STATE, pc, status, *regs16, mem)


def mk_ground_vm_state(
    mem_words: Sequence[int] = (),
    regs: Optional[Sequence[int]] = None,
    pc: int = 0,
    status: int = 0,
) -> Expr:
    """Convenience constructor for a ground literal VMState Expr."""
    rvals = (0,) * 16 if regs is None else tuple(regs)
    return mk_vm_state(w64_lit(pc), w64_lit(status), [w64_lit(r) for r in rvals], word_slice_lit(mem_words))


def vm_pc(s: Expr) -> Expr:
    return _node(M.OP_VM_PC, s)


def vm_status(s: Expr) -> Expr:
    return _node(M.OP_VM_STATUS, s)


def vm_reg(k: int, s: Expr) -> Expr:
    if not (0 <= k <= 15):
        raise ValueError(f"vm_reg index out of range 0..15: {k}")
    return _node(M.OP_VM_REG, s, payload=int(k))


def vm_mem(s: Expr) -> Expr:
    return _node(M.OP_VM_MEM, s)


def w64_add_lo(a: Expr, b: Expr, cin: Expr) -> Expr:
    return _node(M.OP_W64_ADD_LO, a, b, cin)


def w64_add_cout(a: Expr, b: Expr, cin: Expr) -> Expr:
    return _node(M.OP_W64_ADD_COUT, a, b, cin)


def w64_sub_lo(a: Expr, b: Expr, bin_v: Expr) -> Expr:
    return _node(M.OP_W64_SUB_LO, a, b, bin_v)


def w64_sub_bout(a: Expr, b: Expr, bin_v: Expr) -> Expr:
    return _node(M.OP_W64_SUB_BOUT, a, b, bin_v)


def w64_mul_lo(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_W64_MUL_LO, a, b)


def w64_mul_hi(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_W64_MUL_HI, a, b)


def w64_clmul_lo(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_W64_CLMUL_LO, a, b)


def w64_clmul_hi(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_W64_CLMUL_HI, a, b)


def w64_clz(a: Expr) -> Expr:
    return _node(M.OP_W64_CLZ, a)


def w64_shl(a: Expr, s: Expr) -> Expr:
    return _node(M.OP_W64_SHL, a, s)


def w64_shr(a: Expr, s: Expr) -> Expr:
    return _node(M.OP_W64_SHR, a, s)


def w64_and(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_W64_AND, a, b)


def w64_or(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_W64_OR, a, b)


def w64_xor(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_W64_XOR, a, b)


def w64_cmov(cond: Expr, if_nz: Expr, if_z: Expr) -> Expr:
    return _node(M.OP_W64_CMOV, cond, if_nz, if_z)


def w64_eq(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_W64_EQ, a, b)


def w64_lt(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_W64_LT, a, b)


def w64_bit(a: Expr, k: Expr) -> Expr:
    return _node(M.OP_W64_BIT, a, k)


def w64_bin_rec(motive: Expr, base: Expr, step: Expr, g: Expr) -> Expr:
    return _node(M.OP_W64_BIN_REC, motive, base, step, g)


def slice_len(s: Expr) -> Expr:
    return _node(M.OP_SLICE_LEN, s)


def slice_get(s: Expr, i: Expr) -> Expr:
    return _node(M.OP_SLICE_GET, s, i)


def slice_set(s: Expr, i: Expr, v: Expr) -> Expr:
    return _node(M.OP_SLICE_SET, s, i, v)


def slice_zero(n: Expr) -> Expr:
    return _node(M.OP_SLICE_ZERO, n)


def silvm_step(prog: Expr, inp: Expr, st: Expr) -> Expr:
    return _node(M.OP_SILVM_STEP, prog, inp, st)


def silvm_exec(prog: Expr, inp: Expr, st: Expr, gas: Expr) -> Expr:
    return _node(M.OP_SILVM_EXEC, prog, inp, st, gas)


# All 30 Primitive IdF / EqS Law Constructors (`0x53`..`0x70`, `axiom_mask = 0x0000`)
def ax_w64_bin_rec_step_f(p: Expr, base: Expr, step: Expr, g: Expr, nz: Expr) -> Expr:
    return _node(M.OP_AX_W64_BIN_REC_STEP_F, p, base, step, g, nz)


def ax_w64_bin_rec_step_s(p: Expr, base: Expr, step: Expr, g: Expr, nz: Expr) -> Expr:
    return _node(M.OP_AX_W64_BIN_REC_STEP_S, p, base, step, g, nz)


def ax_silvm_exec_step(prog: Expr, inp: Expr, st: Expr, g: Expr, nz: Expr) -> Expr:
    return _node(M.OP_AX_SILVM_EXEC_STEP, prog, inp, st, g, nz)


def ax_vm_state_eta(s: Expr) -> Expr:
    return _node(M.OP_AX_VM_STATE_ETA, s)


def ax_w64_ext(a: Expr, b: Expr, h: Expr) -> Expr:
    return _node(M.OP_AX_W64_EXT, a, b, h)


def ax_slice_len_set(s: Expr, i: Expr, v: Expr) -> Expr:
    return _node(M.OP_AX_SLICE_LEN_SET, s, i, v)


def ax_slice_get_set_eq(s: Expr, i: Expr, v: Expr, h_lt: Expr) -> Expr:
    return _node(M.OP_AX_SLICE_GET_SET_EQ, s, i, v, h_lt)


def ax_slice_get_set_ne(s: Expr, i: Expr, j: Expr, v: Expr, h_ne: Expr) -> Expr:
    return _node(M.OP_AX_SLICE_GET_SET_NE, s, i, j, v, h_ne)


def ax_slice_get_oob(s: Expr, i: Expr, h_oob: Expr) -> Expr:
    return _node(M.OP_AX_SLICE_GET_OOB, s, i, h_oob)


def ax_slice_set_oob(s: Expr, i: Expr, v: Expr, h_oob: Expr) -> Expr:
    return _node(M.OP_AX_SLICE_SET_OOB, s, i, v, h_oob)


def ax_slice_len_zero(n: Expr) -> Expr:
    return _node(M.OP_AX_SLICE_LEN_ZERO, n)


def ax_slice_get_zero(n: Expr, i: Expr) -> Expr:
    return _node(M.OP_AX_SLICE_GET_ZERO, n, i)


def ax_w64_and_bit(a: Expr, b: Expr, k: Expr) -> Expr:
    return _node(M.OP_AX_W64_AND_BIT, a, b, k)


def ax_w64_or_bit(a: Expr, b: Expr, k: Expr) -> Expr:
    return _node(M.OP_AX_W64_OR_BIT, a, b, k)


def ax_w64_xor_bit(a: Expr, b: Expr, k: Expr) -> Expr:
    return _node(M.OP_AX_W64_XOR_BIT, a, b, k)


def ax_w64_shl_bit(a: Expr, s: Expr, k: Expr) -> Expr:
    return _node(M.OP_AX_W64_SHL_BIT, a, s, k)


def ax_w64_shr_bit(a: Expr, s: Expr, k: Expr) -> Expr:
    return _node(M.OP_AX_W64_SHR_BIT, a, s, k)


def ax_w64_cmov_spec(cond: Expr, if_nz: Expr, if_z: Expr) -> Expr:
    return _node(M.OP_AX_W64_CMOV_SPEC, cond, if_nz, if_z)


def ax_w64_eq_refl(a: Expr) -> Expr:
    return _node(M.OP_AX_W64_EQ_REFL, a)


def ax_w64_eq_sound(a: Expr, b: Expr, h_eq: Expr) -> Expr:
    return _node(M.OP_AX_W64_EQ_SOUND, a, b, h_eq)


def ax_w64_lt_spec(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_AX_W64_LT_SPEC, a, b)


def ax_w64_clz_spec(a: Expr) -> Expr:
    return _node(M.OP_AX_W64_CLZ_SPEC, a)


def ax_w64_add_lo_spec(a: Expr, b: Expr, cin: Expr) -> Expr:
    return _node(M.OP_AX_W64_ADD_LO_SPEC, a, b, cin)


def ax_w64_add_cout_spec(a: Expr, b: Expr, cin: Expr) -> Expr:
    return _node(M.OP_AX_W64_ADD_COUT_SPEC, a, b, cin)


def ax_w64_sub_lo_spec(a: Expr, b: Expr, bin_v: Expr) -> Expr:
    return _node(M.OP_AX_W64_SUB_LO_SPEC, a, b, bin_v)


def ax_w64_sub_bout_spec(a: Expr, b: Expr, bin_v: Expr) -> Expr:
    return _node(M.OP_AX_W64_SUB_BOUT_SPEC, a, b, bin_v)


def ax_w64_mul_lo_spec(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_AX_W64_MUL_LO_SPEC, a, b)


def ax_w64_mul_hi_spec(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_AX_W64_MUL_HI_SPEC, a, b)


def ax_w64_clmul_lo_spec(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_AX_W64_CLMUL_LO_SPEC, a, b)


def ax_w64_clmul_hi_spec(a: Expr, b: Expr) -> Expr:
    return _node(M.OP_AX_W64_CLMUL_HI_SPEC, a, b)


# ---------------------------------------------------------------------------
# Named Context (`Ctx`) + Deduplicating DAG Compiler + `SlabBuilder`
# ---------------------------------------------------------------------------

class Ctx:
    """Ergonomic named-binder context supporting both lexical var lookup and HOAS."""

    def __init__(self, bindings: Optional[List[Tuple[str, int]]] = None) -> None:
        self._bindings: List[Tuple[str, int]] = [] if bindings is None else list(bindings)

    def var(self, name: str) -> Expr:
        for nm, bid in reversed(self._bindings):
            if nm == name:
                return Expr("bvar", binder_id=bid, binder_name=nm)
        raise KeyError(f"Unbound variable {name!r} in Ctx")

    def pi(self, name: str, dom: Expr, cod_fn: Callable[["Ctx"], Expr]) -> Expr:
        bid = _fresh_binder_id()
        child = Ctx(self._bindings + [(name, bid)])
        return _node(M.OP_PI, dom, cod_fn(child), binder_id=bid, binder_name=name)

    def lam(self, name: str, dom: Expr, body_fn: Callable[["Ctx"], Expr]) -> Expr:
        bid = _fresh_binder_id()
        child = Ctx(self._bindings + [(name, bid)])
        return _node(M.OP_LAM, dom, body_fn(child), binder_id=bid, binder_name=name)

    def sigma(self, name: str, fst_ty: Expr, snd_fn: Callable[["Ctx"], Expr]) -> Expr:
        bid = _fresh_binder_id()
        child = Ctx(self._bindings + [(name, bid)])
        return _node(M.OP_SIGMA, fst_ty, snd_fn(child), binder_id=bid, binder_name=name)


class _SliceArenaInterner:
    """Deduplicating interner for WordSlice literals within one `.slab`."""

    def __init__(self) -> None:
        self._words: List[int] = []
        self._cache: Dict[Tuple[int, ...], Tuple[int, int]] = {}

    def intern(self, words: Tuple[int, ...]) -> Tuple[int, int]:
        hit = self._cache.get(words)
        if hit is not None:
            return hit
        off = len(self._words)
        self._words.extend(words)
        res = (off, len(words))
        self._cache[words] = res
        return res

    def words_tuple(self) -> Tuple[int, ...]:
        return tuple(self._words)


def _compile_expr_dag(
    root_exprs: Sequence[Expr],
    slice_interner: _SliceArenaInterner,
    *,
    use_inline: bool = True,
) -> Tuple[Tuple[M.DagNode, ...], Tuple[int, ...]]:
    """Compile Expr roots into a deduplicated, zero-dead-node topological DagNode tuple."""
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

    def _compile_ref(e: Expr, depth_map: Dict[int, int], depth: int, *, force_local: bool) -> M.TermRef:
        if e.kind == "bvar":
            if e.binder_id not in depth_map:
                raise ValueError(f"Escaping bound variable {e.binder_name!r} (id={e.binder_id})")
            db_idx = depth - 1 - depth_map[e.binder_id]
            if use_inline and not force_local and db_idx < M.INLINE_VAR_MAX:
                return M.TermRef.inline_var(db_idx)
            return M.TermRef.local(_emit_local(M.DagNode(M.OP_VAR, (), db_idx)))

        if e.kind == "raw_var":
            db_idx = int(e.payload)
            if use_inline and not force_local and db_idx < M.INLINE_VAR_MAX:
                return M.TermRef.inline_var(db_idx)
            return M.TermRef.local(_emit_local(M.DagNode(M.OP_VAR, (), db_idx)))

        if e.kind == "const":
            imp_idx, levels = e.payload
            if use_inline and not force_local and len(levels) == 0:
                return M.TermRef.imp(imp_idx)
            return M.TermRef.local(_emit_local(M.DagNode(M.OP_CONST, (), (imp_idx, levels))))

        if e.kind == "slice_words":
            w_off, w_len = slice_interner.intern(e.payload)
            return M.TermRef.local(_emit_local(M.DagNode(M.OP_WORD_SLICE_LIT, (), (w_off, w_len))))

        # Standard AST node
        if use_inline and not force_local and not e.args and e.op in M.OPCODE_TO_INLINE_PRIM:
            return M.TermRef.inline_prim(M.OPCODE_TO_INLINE_PRIM[e.op])

        sp = M.OP_SPECS[e.op]
        child_refs: List[M.TermRef] = []
        for c_idx, ch in enumerate(e.args):
            if c_idx in sp.bind_slots:
                next_map = dict(depth_map)
                next_map[e.binder_id] = depth
                child_refs.append(_compile_ref(ch, next_map, depth + 1, force_local=False))
            else:
                child_refs.append(_compile_ref(ch, depth_map, depth, force_local=False))

        nd = M.DagNode(e.op, tuple(child_refs), e.payload)
        return M.TermRef.local(_emit_local(nd))

    root_indices: List[int] = []
    for rexp in root_exprs:
        ref = _compile_ref(rexp, {}, 0, force_local=True)
        assert ref.tag == M.REF_LOCAL
        root_indices.append(ref.val)
    return (tuple(nodes), tuple(root_indices))


class BuiltItemInfo(NamedTuple):
    item_idx: int
    kind: int
    name: str
    cid: bytes
    proof_cid: Optional[bytes]
    rank: int
    univ_arity: int
    node_count: int


class BuiltSlab(NamedTuple):
    slab_bytes: bytes
    zone_a_len: int
    content_merkle_root: bytes
    imports: Tuple[ImportHandle, ...]
    items: Tuple[BuiltItemInfo, ...]


class SlabBuilder:
    """High-level builder producing strictly verified SLIR v3.3 `.slab` artifacts."""

    def __init__(self, *, use_inline: bool = True, slab_caps: int = 0) -> None:
        self._use_inline = use_inline
        self._slab_caps = slab_caps
        self._slices = _SliceArenaInterner()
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
        caps: int = 0,
        axiom_mask: int = 0,
    ) -> ImportHandle:
        nodes, (troot,) = _compile_expr_dag((type_expr,), self._slices, use_inline=self._use_inline)
        _, imp_refs = M.validate_dag_reachability_and_closed(nodes, (troot,), len(self._imports))
        min_rank = M.compute_item_rank(imp_refs, self._imports)
        rank = min_rank if max_rank is None else max_rank
        cids = [im.cid for im in self._imports]
        hashes = M.compute_dag_canon_hashes(nodes, cids, self._slices.words_tuple())
        cid = M.compute_claim_cid(caps, axiom_mask, univ_arity, hashes[troot])
        kf = M.KIND_THM | (M.KIND_FLAG_PRELUDE_TIER0 if prelude_tier0 else 0)
        idx = len(self._imports)
        self._imports.append(
            M.ImportSigSpec(cid, caps, axiom_mask, rank, univ_arity, kf, nodes, troot, None)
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
        caps: int = 0,
        axiom_mask: int = 0,
    ) -> ImportHandle:
        nodes, (troot, broot) = _compile_expr_dag(
            (type_expr, body_expr), self._slices, use_inline=self._use_inline
        )
        _, imp_refs = M.validate_dag_reachability_and_closed(nodes, (troot, broot), len(self._imports))
        min_rank = M.compute_item_rank(imp_refs, self._imports)
        rank = min_rank if max_rank is None else max_rank
        cids = [im.cid for im in self._imports]
        hashes = M.compute_dag_canon_hashes(nodes, cids, self._slices.words_tuple())
        cid = M.compute_def_cid(caps, axiom_mask, univ_arity, hashes[troot], hashes[broot])
        kf = M.KIND_DEF | (M.KIND_FLAG_PRELUDE_TIER0 if prelude_tier0 else 0)
        idx = len(self._imports)
        self._imports.append(
            M.ImportSigSpec(cid, caps, axiom_mask, rank, univ_arity, kf, nodes, troot, broot)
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
        caps: int = 0,
        axiom_mask: int = 0,
        use_inline: Optional[bool] = None,
    ) -> int:
        inline_flag = self._use_inline if use_inline is None else use_inline
        nodes, (troot, broot) = _compile_expr_dag(
            (type_expr, proof_expr), self._slices, use_inline=inline_flag
        )
        idx = len(self._items)
        self._items.append(M.ItemSpec(M.KIND_THM, univ_arity, caps, axiom_mask, nodes, troot, broot))
        self._item_names.append(name or f"thm_{idx}")
        return idx

    def add_def(
        self,
        type_expr: Expr,
        body_expr: Expr,
        *,
        univ_arity: int = 0,
        name: str = "",
        caps: int = 0,
        axiom_mask: int = 0,
        use_inline: Optional[bool] = None,
    ) -> int:
        inline_flag = self._use_inline if use_inline is None else use_inline
        nodes, (troot, broot) = _compile_expr_dag(
            (type_expr, body_expr), self._slices, use_inline=inline_flag
        )
        idx = len(self._items)
        self._items.append(M.ItemSpec(M.KIND_DEF, univ_arity, caps, axiom_mask, nodes, troot, broot))
        self._item_names.append(name or f"def_{idx}")
        return idx

    def build(
        self,
        *,
        zone_b_tlvs: Sequence[Tuple[int, bytes]] = (),
        include_empty_cut_tlvs: bool = False,
        validate: bool = True,
    ) -> BuiltSlab:
        ws = self._slices.words_tuple()
        zone_a, merkle = M.encode_zone_a(
            self._items,
            self._imports,
            ws,
            slab_caps=self._slab_caps,
            include_empty_cut_tlvs=include_empty_cut_tlvs,
        )
        zone_b = M.encode_zone_b(merkle, zone_b_tlvs) if zone_b_tlvs else b""
        slab_bytes = zone_a + zone_b

        if validate:
            dec = M.decode_slab(slab_bytes)
            assert dec.content_merkle_root == merkle

        cids = [im.cid for im in self._imports]
        item_infos: List[BuiltItemInfo] = []
        for idx, m in enumerate(self._items):
            _, imp_refs = M.validate_dag_reachability_and_closed(m.nodes, (m.type_root, m.body_root), idx)
            rank = M.compute_item_rank(imp_refs, self._imports)
            hashes = M.compute_dag_canon_hashes(m.nodes, cids, ws)
            if m.kind_flags == M.KIND_THM:
                cid = M.compute_claim_cid(m.caps, m.axiom_mask, m.univ_arity, hashes[m.type_root])
                pcid: Optional[bytes] = M.compute_proof_cid(cid, rank, hashes[m.body_root])
            else:
                cid = M.compute_def_cid(
                    m.caps, m.axiom_mask, m.univ_arity, hashes[m.type_root], hashes[m.body_root]
                )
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
            slab_bytes=slab_bytes,
            zone_a_len=len(zone_a),
            content_merkle_root=merkle,
            imports=tuple(self._import_handles),
            items=tuple(item_infos),
        )


def _run_self_test() -> None:
    sb = SlabBuilder()
    # Polymorphic identity DEF imported: id.{u} : Π (A : Sort(F, u)), A -> A
    u0 = lparam(0)
    id_ty = pi("A", sort_f(u0), lambda a: arrow(a, a))
    id_body = lam("A", sort_f(u0), lambda a: lam("x", a, lambda x: x))
    imp_id = sb.add_import_def(id_ty, id_body, univ_arity=1)

    # Item 0: THM proving id.{0} Bool true == true via reflF
    thm_ty = idf(bool_t(), app(const(imp_id, (0,)), bool_t(), true_v()), true_v())
    thm_pf = refl_f(bool_t(), true_v())
    sb.add_thm(thm_ty, thm_pf, name="id_bool_true")

    # Item 1: SilVM-0 program assembled with SilVMAssembler & embedded as WordSliceLit
    asm = S.SilVMAssembler()
    asm.movi("r0", 42)
    asm.halt()
    p_expr = silvm_prog(asm)
    st0 = mk_ground_vm_state()
    st_res = silvm_exec(p_expr, word_slice_lit(()), st0, w64_lit(10))
    sb.add_thm(idf(w64(), vm_reg(0, st_res), w64_lit(42)), refl_f(w64(), w64_lit(42)), name="silvm_42")

    # Item 2: Ctx-style named binder check
    c = Ctx()
    ctx_ty = c.pi("x", nat(), lambda c1: idf(nat(), c1.var("x"), c1.var("x")))
    ctx_pf = c.lam("x", nat(), lambda c1: refl_f(nat(), c1.var("x")))
    sb.add_thm(ctx_ty, ctx_pf, name="ctx_nat_refl")

    # Item 3 & 4: UnitAt/ttAt + per-item use_inline=False canon_hash parity
    sb.add_thm(idf(unit_at(M.STAGE_F, 1), tt_at(M.STAGE_F, 1), tt_at(M.STAGE_F, 1)), refl_f(unit_at(M.STAGE_F, 1), tt_at(M.STAGE_F, 1)), name="unit_at_f1_inline", use_inline=True)
    sb.add_thm(idf(unit_at(M.STAGE_F, 1), tt_at(M.STAGE_F, 1), tt_at(M.STAGE_F, 1)), refl_f(unit_at(M.STAGE_F, 1), tt_at(M.STAGE_F, 1)), name="unit_at_f1_local", use_inline=False)

    built = sb.build()
    assert len(built.items) == 5
    assert built.items[3].cid == built.items[4].cid
    assert built.zone_a_len == 4096
    print(
        f"builder_v3 self-test PASS: 5 items, merkle={built.content_merkle_root.hex()[:16]}..., "
        f"nodes={[m.node_count for m in built.items]}"
    )


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        _run_self_test()
    else:
        print("Usage: python units/builder_v3.py --self-test")
