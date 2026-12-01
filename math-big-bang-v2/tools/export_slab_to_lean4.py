"""Certified Module-A (caps = 0) `.slab` -> Lean 4.36.0 Certificate Bridge (Upgrade 6).

Parses real binary SLIR-v3 `.slab` slabs via `units.slir_v3.decode_slab`, validates
Module-A constraints (`slab_caps == 0`, `item.caps == 0`, `axiom_mask == 0`,
`univ_arity == 0`), elaborates each item DAG into Church-style `Silicon2LTT.Tm` ASTs
with DAG-sharing `private def` emission (preventing exponential tree blow-up) and
explicit constructive `HasType [] body ty` derivations covering:
  - Core 2LTT types & terms (`Sort`, `Pi`, `Lam`, `App`, `Sigma`, `Pair`, `Fst`, `Snd`,
    `Lift`, `LiftIntro`, `LiftLower`, `EmptyRec`, `IdF`, `ReflF`, `EqS`, `ReflS`, `Const`),
  - Ground 64-bit ALU (`W64Lit`, `W64Alu1`, `W64Alu2`, `W64Alu3`),
  - `WordSlice` (`WordSliceLit`, `SliceZero`, `SliceLen`, `SliceGet`, `SliceSet`),
  - Full `SilVM-0` staged-by-evaluation lowering (`MkVmState`, `VmPc`, `VmStatus`, `VmReg`,
    `VmMem`, `SilVMStep`, `SilVMExec`) using `Conv.betaSilvmStepGround` & `Conv.betaSilvmExecHalf`.

Emits native Lean 4.36.0 theorems proved semantically valid via
`Silicon2LTT.Soundness.soundness_typing` (0 sorry, 0 warnings, 0 custom axioms).

100% pure-integer, zero-float compliant (`verify_v3.py` Tier-1 clean).
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path
from typing import Dict, List, NamedTuple, Optional, Sequence, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from units import silvm_asm as S  # noqa: E402
from units import slir_v3 as M  # noqa: E402

DEFAULT_SLABS: Tuple[str, ...] = (
    "G001.slab",
    "G003.slab",
    "G013.slab",
    "G014.slab",
    "G015.slab",
    "G024.slab",
    "G025.slab",
    "G046.slab",
)

SILVM_SLABS: Tuple[str, ...] = (
    "G049.slab",
    "G050.slab",
)

ALU1_MAP: Dict[int, str] = {
    M.OP_BY_NAME["OP_W64_CLZ"]: ".clz",
}

ALU2_MAP: Dict[int, Tuple[str, bool]] = {
    M.OP_BY_NAME["OP_W64_MUL_LO"]: (".mulLo", False),
    M.OP_BY_NAME["OP_W64_MUL_HI"]: (".mulHi", False),
    M.OP_BY_NAME["OP_W64_CLMUL_LO"]: (".clmulLo", False),
    M.OP_BY_NAME["OP_W64_CLMUL_HI"]: (".clmulHi", False),
    M.OP_BY_NAME["OP_W64_SHL"]: (".shl", False),
    M.OP_BY_NAME["OP_W64_SHR"]: (".shr", False),
    M.OP_BY_NAME["OP_W64_AND"]: (".and", False),
    M.OP_BY_NAME["OP_W64_OR"]: (".or", False),
    M.OP_BY_NAME["OP_W64_XOR"]: (".xor", False),
    M.OP_BY_NAME["OP_W64_EQ"]: (".eq", True),
    M.OP_BY_NAME["OP_W64_LT"]: (".lt", True),
    M.OP_BY_NAME["OP_W64_BIT"]: (".bit", True),
}

ALU3_MAP: Dict[int, str] = {
    M.OP_BY_NAME["OP_W64_ADD_LO"]: ".addLo",
    M.OP_BY_NAME["OP_W64_ADD_COUT"]: ".addCout",
    M.OP_BY_NAME["OP_W64_SUB_LO"]: ".subLo",
    M.OP_BY_NAME["OP_W64_SUB_BOUT"]: ".subBout",
    M.OP_BY_NAME["OP_W64_CMOV"]: ".cmov",
}


class Elab(NamedTuple):
    tm: str
    ty: str
    proof: str
    sort_stage: Optional[str] = None
    sort_lvl: Optional[int] = None
    ty_stage: Optional[str] = None
    ty_lvl: Optional[int] = None
    conv_kind: str = ""
    conv_data: Tuple[object, ...] = ()


class DagState:
    """Tracks shared closed DAG nodes so each multi-use node emits one Lean `private def`."""

    def __init__(
        self,
        slab: M.DecodedSlab,
        item: M.ItemSpec,
        prefix: str,
        use_counts: Dict[int, int],
        enable_sharing: bool = True,
    ) -> None:
        self.slab = slab
        self.item = item
        self.prefix = prefix
        self.use_counts = use_counts
        self.enable_sharing = enable_sharing
        self.defs: List[str] = []
        self.cache: Dict[int, Elab] = {}
        self.needs_silvm_helpers: bool = False

    def slice_words(self, off: int, ln: int) -> Tuple[int, ...]:
        return tuple(int(w) for w in self.slab.word_slices[off : off + ln])


def _count_node_uses(item: M.ItemSpec) -> Dict[int, int]:
    counts: Dict[int, int] = {}
    for n in item.nodes:
        for ch in n.children:
            if ch.tag == 0:
                idx = int(ch.val)
                counts[idx] = counts.get(idx, 0) + 1
    for root in (int(item.type_root), int(item.body_root)):
        counts[root] = counts.get(root, 0) + 1
    return counts


def _stage_str(s: int) -> str:
    return ".F" if s == 0 else ".S"


def _stage_join(s1: str, s2: str) -> str:
    return ".S" if (s1 == ".S" or s2 == ".S") else ".F"


def _ctx_ok_expr(ctx: Sequence[Tuple[str, str, int, str]]) -> str:
    if not ctx:
        return "CtxOk.nil"
    prev_ok = _ctx_ok_expr(ctx[:-1])
    _, _, _, ty_sort_pf = ctx[-1]
    return f"(CtxOk.cons {prev_ok} (by decide) {ty_sort_pf})"


def _ctx_get_expr(k: int) -> str:
    if k == 0:
        return "CtxGet.zero"
    return f"(CtxGet.succ {_ctx_get_expr(k - 1)})"


def _lift_stage_pf(pf: str, src_s: str, dst_s: str, lvl: int) -> str:
    if src_s == dst_s:
        return pf
    if src_s == ".F" and dst_s == ".S":
        return f"(HasType.subSort {pf} (SubSort.f_to_s {lvl}))"
    raise ValueError(f"Cannot lift stage {src_s} -> {dst_s} (2LTT forbids S <= F)")


def _words_lean_list(words: Sequence[int]) -> str:
    if not words:
        return "[]"
    inner = ", ".join(f"({int(w) & 0xFFFFFFFFFFFFFFFF} : BitVec 64)" for w in words)
    return f"[{inner}]"


def _regs_lean_fn(reg_tms: Sequence[str]) -> str:
    arms = " ".join(f"| ⟨{i}, _⟩ => {reg_tms[i]}" for i in range(16))
    return f"(fun k : Fin 16 => match k with {arms} | ⟨_ + 16, h⟩ => absurd h (by omega))"


def _regs_lean_val_fn(reg_vals: Sequence[int]) -> str:
    arms = " ".join(f"| ⟨{i}, _⟩ => ({int(reg_vals[i]) & 0xFFFFFFFFFFFFFFFF} : BitVec 64)" for i in range(16))
    return f"(fun k : Fin 16 => match k with {arms} | ⟨_ + 16, h⟩ => absurd h (by omega))"


def _elab_ref(
    ds: DagState,
    ref: M.TermRef,
    ctx: List[Tuple[str, str, int, str]],
) -> Elab:
    if ref.tag == 0:
        return _elab_node(ds, int(ref.val), ctx)
    if ref.tag == M.REF_INLINE:
        val = int(ref.val)
        if val >= M.INLINE_VAR_BASE:
            k = val - M.INLINE_VAR_BASE
            return _elab_var(k, ctx)
        op = M.INLINE_PRIM_TO_OPCODE.get(val)
        if op is None:
            raise ValueError(f"Unknown inline primitive tag val={val}")
        return _elab_prim_op(op, ctx)
    if ref.tag == 1:
        # Import reference (`OP_CONST` / direct import ref)
        imp_idx = int(ref.val)
        raise ValueError(f"Direct import reference #{imp_idx} requires import-def lowering")
    raise ValueError(f"Unsupported TermRef tag={ref.tag} val={ref.val}")


def _elab_var(k: int, ctx: List[Tuple[str, str, int, str]]) -> Elab:
    idx = len(ctx) - 1 - k
    if idx < 0:
        raise ValueError(f"Unbound De Bruijn variable Var {k} in ctx len {len(ctx)}")
    ty_tm, stg, lvl, _ = ctx[idx]
    ctx_ok = _ctx_ok_expr(ctx)
    pf = (
        f"(HasType.var {ctx_ok} (CtxGet.zero {ty_tm} []))"
        if k == 0 and len(ctx) == 1
        else f"(HasType.var {ctx_ok} {_ctx_get_expr(k)})"
    )
    return Elab(tm=f"(.Var {k})", ty=ty_tm, proof=pf, ty_stage=stg, ty_lvl=lvl)


def _elab_prim_op(op: int, ctx: List[Tuple[str, str, int, str]]) -> Elab:
    ctx_ok = _ctx_ok_expr(ctx)
    if op == M.OP_BY_NAME["OP_EMPTY"]:
        return Elab(".Empty", "(.Sort .F 0)", f"(HasType.empty {ctx_ok})", ".F", 0, ".F", 1)
    if op == M.OP_BY_NAME["OP_UNIT"]:
        return Elab(".Unit", "(.Sort .F 0)", f"(HasType.unit {ctx_ok})", ".F", 0, ".F", 1)
    if op == M.OP_BY_NAME["OP_TT"]:
        return Elab(".Tt", ".Unit", f"(HasType.tt {ctx_ok})", None, None, ".F", 0)
    if op == M.OP_BY_NAME["OP_BOOL"]:
        return Elab(".Bool", "(.Sort .F 0)", f"(HasType.bool {ctx_ok})", ".F", 0, ".F", 1)
    if op == M.OP_BY_NAME["OP_FALSE"]:
        return Elab(".BFalse", ".Bool", f"(HasType.bfalse {ctx_ok})", None, None, ".F", 0)
    if op == M.OP_BY_NAME["OP_TRUE"]:
        return Elab(".BTrue", ".Bool", f"(HasType.btrue {ctx_ok})", None, None, ".F", 0)
    if op == M.OP_BY_NAME["OP_NAT"]:
        return Elab(".Nat", "(.Sort .F 0)", f"(HasType.nat {ctx_ok})", ".F", 0, ".F", 1)
    if op == M.OP_BY_NAME["OP_ZERO"]:
        return Elab(".Zero", ".Nat", f"(HasType.zero {ctx_ok})", None, None, ".F", 0)
    if op == M.OP_BY_NAME["OP_WORD64"]:
        return Elab(".Word64", "(.Sort .F 0)", f"(HasType.word64 {ctx_ok})", ".F", 0, ".F", 1)
    if op == M.OP_BY_NAME["OP_WORD_SLICE"]:
        return Elab(".WordSlice", "(.Sort .F 0)", f"(HasType.wordSlice {ctx_ok})", ".F", 0, ".F", 1)
    if op == M.OP_BY_NAME["OP_VM_STATE"]:
        return Elab(".VmState", "(.Sort .F 0)", f"(HasType.vmState {ctx_ok})", ".F", 0, ".F", 1)
    raise ValueError(f"Unsupported primitive opcode 0x{op:02x}")


def _maybe_share_node(ds: DagState, idx: int, ctx: Sequence[object], res: Elab) -> Elab:
    """If closed (`ctx == []`) and shared (`use_counts[idx] >= 2`) or large, emit `private def`s."""
    if not ds.enable_sharing or ctx:
        return res
    is_heavy = res.conv_kind in ("word_slice_lit", "mk_vm_state", "silvm_exec", "silvm_step")
    if ds.use_counts.get(idx, 0) < 2 and not is_heavy:
        return res
    # Avoid wrapping trivial literals
    if len(res.tm) < 32 and len(res.proof) < 48 and not is_heavy:
        return res
    tm_name = f"{ds.prefix}_n{idx}_tm"
    pf_name = f"{ds.prefix}_n{idx}_pf"
    ds.defs.append(f"private def {tm_name} : Tm := {res.tm}")
    ds.defs.append(f"private def {pf_name} : HasType [] {tm_name} {res.ty} := {res.proof}")
    shared = Elab(
        tm=tm_name,
        ty=res.ty,
        proof=pf_name,
        sort_stage=res.sort_stage,
        sort_lvl=res.sort_lvl,
        ty_stage=res.ty_stage,
        ty_lvl=res.ty_lvl,
        conv_kind=res.conv_kind,
        conv_data=res.conv_data,
    )
    ds.cache[idx] = shared
    return shared


def _elab_node(
    ds: DagState,
    idx: int,
    ctx: List[Tuple[str, str, int, str]],
) -> Elab:
    if not ctx and idx in ds.cache:
        return ds.cache[idx]

    item = ds.item
    node = item.nodes[idx]
    op = node.op
    ctx_ok = _ctx_ok_expr(ctx)

    if op in (
        M.OP_BY_NAME["OP_EMPTY"],
        M.OP_BY_NAME["OP_UNIT"],
        M.OP_BY_NAME["OP_TT"],
        M.OP_BY_NAME["OP_BOOL"],
        M.OP_BY_NAME["OP_FALSE"],
        M.OP_BY_NAME["OP_TRUE"],
        M.OP_BY_NAME["OP_NAT"],
        M.OP_BY_NAME["OP_ZERO"],
        M.OP_BY_NAME["OP_WORD64"],
        M.OP_BY_NAME["OP_WORD_SLICE"],
        M.OP_BY_NAME["OP_VM_STATE"],
    ):
        return _elab_prim_op(op, ctx)

    if op == M.OP_BY_NAME["OP_VAR"]:
        return _elab_var(int(node.payload), ctx)

    if op == M.OP_BY_NAME["OP_SORT"]:
        stg_i, lvl_obj = node.payload
        stg = _stage_str(int(stg_i))
        u = int(lvl_obj.c_eff)
        return Elab(
            tm=f"(.Sort {stg} {u})",
            ty=f"(.Sort {stg} {u + 1})",
            proof=f"(HasType.sort {ctx_ok} (by decide))",
            sort_stage=stg,
            sort_lvl=u + 1,
            ty_stage=stg,
            ty_lvl=u + 2,
        )

    if op == M.OP_BY_NAME["OP_SUCC"]:
        n = _elab_ref(ds, node.children[0], ctx)
        return Elab(
            tm=f"(.Succ {n.tm})",
            ty=".Nat",
            proof=f"(HasType.succ {n.proof})",
            ty_stage=".F",
            ty_lvl=0,
        )

    if op == M.OP_BY_NAME["OP_W64_LIT"]:
        v = int(node.payload) & 0xFFFFFFFFFFFFFFFF
        return Elab(
            tm=f"(.W64Lit ({v} : BitVec 64))",
            ty=".Word64",
            proof=f"(HasType.w64Lit {ctx_ok})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="w64_lit",
            conv_data=(v,),
        )

    if op == M.OP_BY_NAME["OP_WORD_SLICE_LIT"]:
        off, ln = node.payload
        words = ds.slice_words(int(off), int(ln))
        ds.needs_silvm_helpers = True
        wlist = _words_lean_list(words)
        res = Elab(
            tm=f"(.WordSliceLit {wlist})",
            ty=".WordSlice",
            proof=f"(HasType.wordSliceLit {ctx_ok} (by decide))",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="word_slice_lit",
            conv_data=(words,),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op == M.OP_BY_NAME["OP_SLICE_ZERO"]:
        n_e = _elab_ref(ds, node.children[0], ctx)
        ds.needs_silvm_helpers = True
        res = Elab(
            tm=f"(.SliceZero {n_e.tm})",
            ty=".WordSlice",
            proof=f"(HasType.sliceZero {n_e.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="slice_zero",
            conv_data=(n_e,),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op == M.OP_BY_NAME["OP_SLICE_LEN"]:
        s_e = _elab_ref(ds, node.children[0], ctx)
        ds.needs_silvm_helpers = True
        res = Elab(
            tm=f"(.SliceLen {s_e.tm})",
            ty=".Word64",
            proof=f"(HasType.sliceLen {s_e.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="slice_len",
            conv_data=(s_e,),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op == M.OP_BY_NAME["OP_SLICE_GET"]:
        s_e = _elab_ref(ds, node.children[0], ctx)
        i_e = _elab_ref(ds, node.children[1], ctx)
        ds.needs_silvm_helpers = True
        res = Elab(
            tm=f"(.SliceGet {s_e.tm} {i_e.tm})",
            ty=".Word64",
            proof=f"(HasType.sliceGet {s_e.proof} {i_e.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="slice_get",
            conv_data=(s_e, i_e),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op == M.OP_BY_NAME["OP_SLICE_SET"]:
        s_e = _elab_ref(ds, node.children[0], ctx)
        i_e = _elab_ref(ds, node.children[1], ctx)
        v_e = _elab_ref(ds, node.children[2], ctx)
        ds.needs_silvm_helpers = True
        res = Elab(
            tm=f"(.SliceSet {s_e.tm} {i_e.tm} {v_e.tm})",
            ty=".WordSlice",
            proof=f"(HasType.sliceSet {s_e.proof} {i_e.proof} {v_e.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="slice_set",
            conv_data=(s_e, i_e, v_e),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op == M.OP_BY_NAME["OP_MK_VM_STATE"]:
        # children: pc, status, r0..r15, mem (19 children)
        pc_e = _elab_ref(ds, node.children[0], ctx)
        st_e = _elab_ref(ds, node.children[1], ctx)
        reg_es = [_elab_ref(ds, node.children[2 + i], ctx) for i in range(16)]
        mem_e = _elab_ref(ds, node.children[18], ctx)
        ds.needs_silvm_helpers = True
        if all(r.conv_kind == "w64_lit" for r in reg_es):
            reg_vals = [int(r.conv_data[0]) for r in reg_es]
            regs_tm = f"(fun k : Fin 16 => .W64Lit ({_regs_lean_val_fn(reg_vals)} k))"
            regs_pf = f"(fun _ : Fin 16 => HasType.w64Lit {ctx_ok})"
        else:
            regs_tm = _regs_lean_fn([r.tm for r in reg_es])
            regs_pf_arms = " ".join(f"| ⟨{i}, _⟩ => {reg_es[i].proof}" for i in range(16))
            regs_pf = f"(fun k : Fin 16 => match k with {regs_pf_arms} | ⟨_ + 16, h⟩ => absurd h (by omega))"
        res = Elab(
            tm=f"(.MkVmState {pc_e.tm} {st_e.tm} {regs_tm} {mem_e.tm})",
            ty=".VmState",
            proof=f"(HasType.mkVmState {pc_e.proof} {st_e.proof} {regs_pf} {mem_e.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="mk_vm_state",
            conv_data=(pc_e, st_e, tuple(reg_es), mem_e),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op == M.OP_BY_NAME["OP_VM_PC"]:
        s_e = _elab_ref(ds, node.children[0], ctx)
        ds.needs_silvm_helpers = True
        res = Elab(
            tm=f"(.VmPc {s_e.tm})",
            ty=".Word64",
            proof=f"(HasType.vmPc {s_e.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="vm_pc",
            conv_data=(s_e,),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op == M.OP_BY_NAME["OP_VM_STATUS"]:
        s_e = _elab_ref(ds, node.children[0], ctx)
        ds.needs_silvm_helpers = True
        res = Elab(
            tm=f"(.VmStatus {s_e.tm})",
            ty=".Word64",
            proof=f"(HasType.vmStatus {s_e.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="vm_status",
            conv_data=(s_e,),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op == M.OP_BY_NAME["OP_VM_REG"]:
        k = int(node.payload)
        s_e = _elab_ref(ds, node.children[0], ctx)
        ds.needs_silvm_helpers = True
        res = Elab(
            tm=f"(.VmReg ⟨{k}, by decide⟩ {s_e.tm})",
            ty=".Word64",
            proof=f"(HasType.vmReg {s_e.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="vm_reg",
            conv_data=(k, s_e),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op == M.OP_BY_NAME["OP_VM_MEM"]:
        s_e = _elab_ref(ds, node.children[0], ctx)
        ds.needs_silvm_helpers = True
        res = Elab(
            tm=f"(.VmMem {s_e.tm})",
            ty=".WordSlice",
            proof=f"(HasType.vmMem {s_e.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="vm_mem",
            conv_data=(s_e,),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op == M.OP_BY_NAME["OP_SILVM_STEP"]:
        p_e = _elab_ref(ds, node.children[0], ctx)
        i_e = _elab_ref(ds, node.children[1], ctx)
        s_e = _elab_ref(ds, node.children[2], ctx)
        ds.needs_silvm_helpers = True
        res = Elab(
            tm=f"(.SilVMStep {p_e.tm} {i_e.tm} {s_e.tm})",
            ty=".VmState",
            proof=f"(HasType.silvmStep {p_e.proof} {i_e.proof} {s_e.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="silvm_step",
            conv_data=(p_e, i_e, s_e),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op == M.OP_BY_NAME["OP_SILVM_EXEC"]:
        p_e = _elab_ref(ds, node.children[0], ctx)
        i_e = _elab_ref(ds, node.children[1], ctx)
        s_e = _elab_ref(ds, node.children[2], ctx)
        g_e = _elab_ref(ds, node.children[3], ctx)
        ds.needs_silvm_helpers = True
        res = Elab(
            tm=f"(.SilVMExec {p_e.tm} {i_e.tm} {s_e.tm} {g_e.tm})",
            ty=".VmState",
            proof=f"(HasType.silvmExec {p_e.proof} {i_e.proof} {s_e.proof} {g_e.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="silvm_exec",
            conv_data=(p_e, i_e, s_e, g_e),
        )
        return _maybe_share_node(ds, idx, ctx, res)

    if op in ALU1_MAP:
        cname = ALU1_MAP[op]
        a = _elab_ref(ds, node.children[0], ctx)
        return Elab(
            tm=f"(.W64Alu1 {cname} {a.tm})",
            ty=".Word64",
            proof=f"(HasType.w64Alu1 {a.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="alu1",
            conv_data=(cname, a),
        )

    if op in ALU2_MAP:
        cname, ret_bool = ALU2_MAP[op]
        a = _elab_ref(ds, node.children[0], ctx)
        b = _elab_ref(ds, node.children[1], ctx)
        ret_ty = ".Bool" if ret_bool else ".Word64"
        return Elab(
            tm=f"(.W64Alu2 {cname} {a.tm} {b.tm})",
            ty=ret_ty,
            proof=f"(HasType.w64Alu2 {a.proof} {b.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="alu2",
            conv_data=(cname, ret_bool, a, b),
        )

    if op in ALU3_MAP:
        cname = ALU3_MAP[op]
        a = _elab_ref(ds, node.children[0], ctx)
        b = _elab_ref(ds, node.children[1], ctx)
        c = _elab_ref(ds, node.children[2], ctx)
        return Elab(
            tm=f"(.W64Alu3 {cname} {a.tm} {b.tm} {c.tm})",
            ty=".Word64",
            proof=f"(HasType.w64Alu3 {a.proof} {b.proof} {c.proof})",
            ty_stage=".F",
            ty_lvl=0,
            conv_kind="alu3",
            conv_data=(cname, a, b, c),
        )

    if op == M.OP_BY_NAME["OP_PI"]:
        a = _elab_ref(ds, node.children[0], ctx)
        assert a.sort_stage is not None and a.sort_lvl is not None
        u1 = a.sort_lvl
        s1 = a.sort_stage
        ctx2 = list(ctx) + [(a.tm, s1, u1, a.proof)]
        b = _elab_ref(ds, node.children[1], ctx2)
        assert b.sort_stage is not None and b.sort_lvl is not None
        u2 = b.sort_lvl
        s2 = b.sort_stage
        sj = _stage_join(s1, s2)
        um = max(u1, u2)
        return Elab(
            tm=f"(.Pi {u1} {u2} {a.tm} {b.tm})",
            ty=f"(.Sort {sj} {um})",
            proof=f"(HasType.pi (by decide) (by decide) {a.proof} {b.proof})",
            sort_stage=sj,
            sort_lvl=um,
            ty_stage=sj,
            ty_lvl=um + 1,
        )

    if op == M.OP_BY_NAME["OP_LAM"]:
        a = _elab_ref(ds, node.children[0], ctx)
        assert a.sort_stage is not None and a.sort_lvl is not None
        u1 = a.sort_lvl
        s1 = a.sort_stage
        ctx2 = list(ctx) + [(a.tm, s1, u1, a.proof)]
        body = _elab_ref(ds, node.children[1], ctx2)
        assert body.ty_stage is not None and body.ty_lvl is not None
        u2 = body.ty_lvl
        s2 = body.ty_stage
        b_sort_pf = _synth_type_is_sort(body.ty, s2, u2, ctx2)
        return Elab(
            tm=f"(.Lam {u1} {u2} {a.tm} {body.ty} {body.tm})",
            ty=f"(.Pi {u1} {u2} {a.tm} {body.ty})",
            proof=f"(HasType.lam (by decide) (by decide) {a.proof} {b_sort_pf} {body.proof})",
            ty_stage=_stage_join(s1, s2),
            ty_lvl=max(u1, u2),
            conv_kind="lam",
            conv_data=(u1, u2, s1, s2, a, body, b_sort_pf),
        )

    if op == M.OP_BY_NAME["OP_APP"]:
        f = _elab_ref(ds, node.children[0], ctx)
        arg = _elab_ref(ds, node.children[1], ctx)
        if f.conv_kind == "lam":
            u1, u2, s1, s2, a, body, b_sort_pf = f.conv_data
            return Elab(
                tm=f"(.App {u1} {u2} {a.tm} {body.ty} {f.tm} {arg.tm})",
                ty=f"(({body.ty}).subst0 {arg.tm})",
                proof=f"(HasType.app (by decide) (by decide) {a.proof} {b_sort_pf} {f.proof} {arg.proof})",
                ty_stage=s2,
                ty_lvl=u2,
                conv_kind="app_lam",
                conv_data=(u1, u2, a, body, b_sort_pf, arg),
            )
        raise ValueError(f"OP_APP on non-lambda function {f.tm} (conv_kind={f.conv_kind})")

    if op == M.OP_BY_NAME["OP_SIGMA"]:
        a = _elab_ref(ds, node.children[0], ctx)
        assert a.sort_stage is not None and a.sort_lvl is not None
        u1 = a.sort_lvl
        s1 = a.sort_stage
        ctx2 = list(ctx) + [(a.tm, s1, u1, a.proof)]
        b = _elab_ref(ds, node.children[1], ctx2)
        assert b.sort_stage is not None and b.sort_lvl is not None
        u2 = b.sort_lvl
        s2 = b.sort_stage
        sj = _stage_join(s1, s2)
        um = max(u1, u2)
        return Elab(
            tm=f"(.Sigma {u1} {u2} {a.tm} {b.tm})",
            ty=f"(.Sort {sj} {um})",
            proof=f"(HasType.sigma (by decide) (by decide) {a.proof} {b.proof})",
            sort_stage=sj,
            sort_lvl=um,
            ty_stage=sj,
            ty_lvl=um + 1,
            conv_kind="sigma",
            conv_data=(u1, u2, s1, s2, a, b),
        )

    if op == M.OP_BY_NAME["OP_PAIR"]:
        sig_node = item.nodes[int(node.children[0].val)]
        assert sig_node.op == M.OP_BY_NAME["OP_SIGMA"]
        a_ty = _elab_ref(ds, sig_node.children[0], ctx)
        assert a_ty.sort_stage is not None and a_ty.sort_lvl is not None
        u1, s1 = a_ty.sort_lvl, a_ty.sort_stage
        ctx2 = list(ctx) + [(a_ty.tm, s1, u1, a_ty.proof)]
        b_ty = _elab_ref(ds, sig_node.children[1], ctx2)
        assert b_ty.sort_stage is not None and b_ty.sort_lvl is not None
        u2, s2 = b_ty.sort_lvl, b_ty.sort_stage
        fst_v = _elab_ref(ds, node.children[1], ctx)
        snd_v = _elab_ref(ds, node.children[2], ctx)
        fst_pf = _align_proof(a_ty, fst_v)
        snd_pf = _align_proof(b_ty, snd_v)
        return Elab(
            tm=f"(.Pair {u1} {u2} {a_ty.tm} {b_ty.tm} {fst_v.tm} {snd_v.tm})",
            ty=f"(.Sigma {u1} {u2} {a_ty.tm} {b_ty.tm})",
            proof=f"(HasType.pair (by decide) (by decide) {a_ty.proof} {b_ty.proof} {fst_pf} {snd_pf})",
            ty_stage=_stage_join(s1, s2),
            ty_lvl=max(u1, u2),
            conv_kind="pair",
            conv_data=(u1, u2, s1, s2, a_ty, b_ty, fst_v, snd_v, fst_pf, snd_pf),
        )

    if op == M.OP_BY_NAME["OP_FST"]:
        p = _elab_ref(ds, node.children[0], ctx)
        assert p.conv_kind == "pair"
        u1, u2, s1, _s2, a_ty, b_ty, fst_v, _snd_v, fst_pf, _snd_pf = p.conv_data
        return Elab(
            tm=f"(.Fst {u1} {u2} {a_ty.tm} {b_ty.tm} {p.tm})",
            ty=a_ty.tm,
            proof=f"(HasType.fst (by decide) (by decide) {a_ty.proof} {b_ty.proof} {p.proof})",
            ty_stage=s1,
            ty_lvl=u1,
            conv_kind="fst_pair",
            conv_data=(u1, u2, a_ty, b_ty, fst_v, fst_pf, p),
        )

    if op == M.OP_BY_NAME["OP_SND"]:
        p = _elab_ref(ds, node.children[0], ctx)
        assert p.conv_kind == "pair"
        u1, u2, _s1, s2, a_ty, b_ty, _fst_v, snd_v, _fst_pf, snd_pf = p.conv_data
        return Elab(
            tm=f"(.Snd {u1} {u2} {a_ty.tm} {b_ty.tm} {p.tm})",
            ty=b_ty.tm,
            proof=f"(HasType.snd (by decide) (by decide) {a_ty.proof} {b_ty.proof} {p.proof})",
            ty_stage=s2,
            ty_lvl=u2,
            conv_kind="snd_pair",
            conv_data=(u1, u2, a_ty, b_ty, snd_v, snd_pf, p),
        )

    if op == M.OP_BY_NAME["OP_LIFT"]:
        u_obj, v_obj = node.payload
        u, v = int(u_obj.c_eff), int(v_obj.c_eff)
        a = _elab_ref(ds, node.children[0], ctx)
        assert a.sort_stage is not None
        um = max(u, v)
        return Elab(
            tm=f"(.Lift {u} {v} {a.tm})",
            ty=f"(.Sort {a.sort_stage} {um})",
            proof=f"(HasType.lift (by decide) (by decide) {a.proof})",
            sort_stage=a.sort_stage,
            sort_lvl=um,
            ty_stage=a.sort_stage,
            ty_lvl=um + 1,
            conv_kind="lift",
            conv_data=(u, v, a),
        )

    if op == M.OP_BY_NAME["OP_LIFT_INTRO"]:
        u_obj, v_obj = node.payload
        u, v = int(u_obj.c_eff), int(v_obj.c_eff)
        a = _elab_ref(ds, node.children[0], ctx)
        assert a.sort_stage is not None
        x = _elab_ref(ds, node.children[1], ctx)
        x_pf = x.proof
        if x.ty != a.tm and x.sort_stage == ".F" and a.tm == f"(.Sort .S {x.sort_lvl})":
            x_pf = _lift_stage_pf(x_pf, ".F", ".S", x.sort_lvl)
        return Elab(
            tm=f"(.LiftIntro {u} {v} {a.tm} {x.tm})",
            ty=f"(.Lift {u} {v} {a.tm})",
            proof=f"(HasType.liftIntro (by decide) (by decide) {a.proof} {x_pf})",
            ty_stage=a.sort_stage,
            ty_lvl=max(u, v),
            conv_kind="lift_intro",
            conv_data=(u, v, a, x, x_pf),
        )

    if op == M.OP_BY_NAME["OP_LIFT_LOWER"]:
        e = _elab_ref(ds, node.children[0], ctx)
        assert e.conv_kind == "lift_intro"
        u, v, a, x, x_pf = e.conv_data
        return Elab(
            tm=f"(.LiftLower {u} {v} {a.tm} {e.tm})",
            ty=a.tm,
            proof=f"(HasType.liftLower (by decide) (by decide) {a.proof} {e.proof})",
            ty_stage=a.sort_stage,
            ty_lvl=u,
            conv_kind="lift_lower_intro",
            conv_data=(u, v, a, x, x_pf),
        )

    if op == M.OP_BY_NAME["OP_EMPTY_REC"]:
        p = _elab_ref(ds, node.children[0], ctx)
        e = _elab_ref(ds, node.children[1], ctx)
        lam_node = item.nodes[int(node.children[0].val)]
        assert lam_node.op == M.OP_BY_NAME["OP_LAM"]
        ctx_e = list(ctx) + [(".Empty", ".F", 0, f"(HasType.empty {ctx_ok})")]
        p_body = _elab_ref(ds, lam_node.children[1], ctx_e)
        assert p_body.sort_stage is not None and p_body.sort_lvl is not None
        w = p_body.sort_lvl
        s = p_body.sort_stage
        p_body_pf_in_ctx = _synth_type_is_sort(p_body.tm, s, w, ctx)
        conv_pf = (
            f"(Conv.betaApp (by decide) (by decide) (HasType.empty {ctx_ok}) "
            f"(HasType.sort (CtxOk.cons {ctx_ok} (by decide) (HasType.empty {ctx_ok})) (by decide)) "
            f"{p_body.proof} {e.proof})"
        )
        raw_pf = f"(HasType.emptyRec (by decide) {p.proof} {e.proof})"
        conv_typed = f"(HasType.conv (by decide) {raw_pf} {p_body_pf_in_ctx} {conv_pf})"
        return Elab(
            tm=f"(.EmptyRec {w} {p.tm} {e.tm})",
            ty=p_body.tm,
            proof=conv_typed,
            ty_stage=s,
            ty_lvl=w,
        )

    if op == M.OP_BY_NAME["OP_IDF"]:
        a = _elab_ref(ds, node.children[0], ctx)
        assert a.sort_stage == ".F" and a.sort_lvl is not None
        u = a.sort_lvl
        lhs = _elab_ref(ds, node.children[1], ctx)
        rhs = _elab_ref(ds, node.children[2], ctx)
        return Elab(
            tm=f"(.IdF {u} {a.tm} {lhs.tm} {rhs.tm})",
            ty=f"(.Sort .F {u})",
            proof=f"(HasType.idf (by decide) {a.proof} {lhs.proof} {rhs.proof})",
            sort_stage=".F",
            sort_lvl=u,
            ty_stage=".F",
            ty_lvl=u + 1,
            conv_kind="idf",
            conv_data=(u, a, lhs, rhs),
        )

    if op == M.OP_BY_NAME["OP_REFL_F"]:
        a = _elab_ref(ds, node.children[0], ctx)
        assert a.sort_stage == ".F" and a.sort_lvl is not None
        u = a.sort_lvl
        x = _elab_ref(ds, node.children[1], ctx)
        return Elab(
            tm=f"(.ReflF {u} {a.tm} {x.tm})",
            ty=f"(.IdF {u} {a.tm} {x.tm} {x.tm})",
            proof=f"(HasType.reflF (by decide) {a.proof} {x.proof})",
            ty_stage=".F",
            ty_lvl=u,
            conv_kind="refl_f",
            conv_data=(u, a, x),
        )

    if op == M.OP_BY_NAME["OP_EQS"]:
        a = _elab_ref(ds, node.children[0], ctx)
        assert a.sort_stage is not None and a.sort_lvl is not None
        u = a.sort_lvl
        lhs = _elab_ref(ds, node.children[1], ctx)
        rhs = _elab_ref(ds, node.children[2], ctx)
        rhs_pf = rhs.proof
        if rhs.ty != a.tm and rhs.sort_stage == ".F" and a.tm == f"(.Sort .S {rhs.sort_lvl})":
            rhs_pf = _lift_stage_pf(rhs_pf, ".F", ".S", rhs.sort_lvl)
        return Elab(
            tm=f"(.EqS {u} {a.tm} {lhs.tm} {rhs.tm})",
            ty=f"(.Sort .S {u})",
            proof=f"(HasType.eqs (by decide) {a.proof} {lhs.proof} {rhs_pf})",
            sort_stage=".S",
            sort_lvl=u,
            ty_stage=".S",
            ty_lvl=u + 1,
            conv_kind="eqs",
            conv_data=(u, a, lhs, rhs, rhs_pf),
        )

    if op == M.OP_BY_NAME["OP_REFL_S"]:
        a = _elab_ref(ds, node.children[0], ctx)
        assert a.sort_stage is not None and a.sort_lvl is not None
        u = a.sort_lvl
        x = _elab_ref(ds, node.children[1], ctx)
        x_pf = x.proof
        if x.ty != a.tm and x.sort_stage == ".F" and a.tm == f"(.Sort .S {x.sort_lvl})":
            x_pf = _lift_stage_pf(x_pf, ".F", ".S", x.sort_lvl)
        return Elab(
            tm=f"(.ReflS {u} {a.tm} {x.tm})",
            ty=f"(.EqS {u} {a.tm} {x.tm} {x.tm})",
            proof=f"(HasType.reflS (by decide) {a.proof} {x_pf})",
            ty_stage=".S",
            ty_lvl=u,
            conv_kind="refl_s",
            conv_data=(u, a, x, x_pf),
        )

    raise ValueError(f"Unsupported opcode 0x{op:02x} ({node.op}) at node {idx}")


def _synth_type_is_sort(
    ty_tm: str,
    stg: str,
    lvl: int,
    ctx: List[Tuple[str, str, int, str]],
) -> str:
    ctx_ok = _ctx_ok_expr(ctx)
    if ty_tm == ".Nat":
        return f"(HasType.nat {ctx_ok})"
    if ty_tm == ".Bool":
        return f"(HasType.bool {ctx_ok})"
    if ty_tm == ".Unit":
        return f"(HasType.unit {ctx_ok})"
    if ty_tm == ".Empty":
        return f"(HasType.empty {ctx_ok})"
    if ty_tm == ".Word64":
        return f"(HasType.word64 {ctx_ok})"
    if ty_tm == ".WordSlice":
        return f"(HasType.wordSlice {ctx_ok})"
    if ty_tm == ".VmState":
        return f"(HasType.vmState {ctx_ok})"
    if ty_tm.startswith("(.Sort "):
        return f"(HasType.sort {ctx_ok} (by decide))"
    raise ValueError(f"Cannot synthesize sort proof for {ty_tm}")


def _eval_ground_slice(e: Elab) -> Tuple[Tuple[int, ...], str]:
    """Evaluate a ground `WordSlice` term to `(words, conv_to_lit_pf)`."""
    if e.conv_kind == "word_slice_lit":
        (words,) = e.conv_data
        return words, f"(Conv.refl {e.proof})"
    if e.conv_kind == "slice_zero":
        (n_e,) = e.conv_data
        n_val = int(n_e.conv_data[0])
        words = S.slice_zero(n_val)
        return words, f"(convSliceZeroEq ({n_val} : BitVec 64) {_words_lean_list(words)} (by rfl))"
    if e.conv_kind == "slice_set":
        s_e, i_e, v_e = e.conv_data
        s_words, s_conv = _eval_ground_slice(s_e)
        iv = int(i_e.conv_data[0])
        vv = int(v_e.conv_data[0])
        out_words = S.slice_set(s_words, iv, vv)
        c1 = f"(Conv.congSliceSet {s_conv} (Conv.refl {i_e.proof}) (Conv.refl {v_e.proof}))"
        c2 = (
            f"(convSliceSetEq {_words_lean_list(s_words)} (by decide) "
            f"({iv} : BitVec 64) ({vv} : BitVec 64) {_words_lean_list(out_words)} (by rfl))"
        )
        return out_words, f"(Conv.trans {c1} {c2})"
    if e.conv_kind == "vm_mem":
        (st_e,) = e.conv_data
        st_val, st_conv = _eval_ground_vm_state(st_e)
        c1 = f"(Conv.congVmMem {st_conv})"
        c2 = f"(Conv.betaVmMem (mkGroundVmStateTyped {st_val.pc} {st_val.status} {_regs_lean_val_fn(st_val.regs)} {_words_lean_list(st_val.mem)} (by decide)))"
        return tuple(st_val.mem), f"(Conv.trans {c1} {c2})"
    raise ValueError(f"Cannot ground-evaluate WordSlice {e.tm} ({e.conv_kind})")


def _eval_ground_vm_state(e: Elab) -> Tuple[S.VMState, str]:
    """Evaluate a ground `VmState` term to `(VMState, conv_to_ground_mkVmState_pf)`."""
    if e.conv_kind == "mk_vm_state":
        pc_e, st_e, reg_es, mem_e = e.conv_data
        pc_v = int(pc_e.conv_data[0])
        st_v = int(st_e.conv_data[0])
        reg_vs = tuple(int(r.conv_data[0]) for r in reg_es)
        mem_vs, mem_conv = _eval_ground_slice(mem_e)
        st = S.VMState(pc=pc_v, status=st_v, regs=reg_vs, mem=mem_vs)
        if mem_e.conv_kind == "word_slice_lit":
            return st, f"(Conv.refl {e.proof})"
        regs_refl = " ".join(f"| ⟨{i}, _⟩ => Conv.refl {reg_es[i].proof}" for i in range(16))
        c = (
            f"(Conv.congMkVmState (Conv.refl {pc_e.proof}) (Conv.refl {st_e.proof}) "
            f"(fun k : Fin 16 => match k with {regs_refl} | ⟨_ + 16, h⟩ => absurd h (by omega)) {mem_conv})"
        )
        return st, c
    if e.conv_kind == "silvm_step":
        p_e, i_e, s_e = e.conv_data
        p_ws, p_conv = _eval_ground_slice(p_e)
        i_ws, i_conv = _eval_ground_slice(i_e)
        st0, s_conv = _eval_ground_vm_state(s_e)
        if st0.status != 0 and s_e.conv_kind == "mk_vm_state":
            c_st = f"(Conv.betaVmStatus {s_e.proof})"
            return st0, f"(Conv.trans (Conv.betaSilvmStepIdle (by decide) {p_e.proof} {i_e.proof} {s_e.proof} {c_st}) {s_conv})"
        st1 = S.silvm_step(p_ws, i_ws, st0)
        c1 = f"(Conv.congSilvmStep {p_conv} {i_conv} {s_conv})"
        p_lit = f"⟨{_words_lean_list(p_ws)}, by decide⟩"
        i_lit = f"⟨{_words_lean_list(i_ws)}, by decide⟩"
        s0_lit = (
            f"⟨({st0.pc} : BitVec 64), ({st0.status} : BitVec 64), "
            f"{_regs_lean_val_fn(st0.regs)}, ⟨{_words_lean_list(st0.mem)}, by decide⟩⟩"
        )
        s1_lit = (
            f"⟨({st1.pc} : BitVec 64), ({st1.status} : BitVec 64), "
            f"{_regs_lean_val_fn(st1.regs)}, ⟨{_words_lean_list(st1.mem)}, by decide⟩⟩"
        )
        reg_rfls = " ".join(f"| ⟨{k}, _⟩ => rfl" for k in range(16))
        eq_pf = f"(vmStateEq _ _ rfl rfl (fun k : Fin 16 => match k with {reg_rfls} | ⟨_ + 16, h⟩ => absurd h (by omega)) rfl)"
        c2 = f"(convSilvmStepGroundEq {p_lit} {i_lit} {s0_lit} {s1_lit} {eq_pf})"
        return st1, f"(Conv.trans {c1} {c2})"
    if e.conv_kind == "silvm_exec":
        p_e, i_e, s_e, g_e = e.conv_data
        p_ws, p_conv = _eval_ground_slice(p_e)
        i_ws, i_conv = _eval_ground_slice(i_e)
        st0, s_conv = _eval_ground_vm_state(s_e)
        gas = int(g_e.conv_data[0])
        if gas == 0:
            return st0, f"(Conv.trans (Conv.betaSilvmExecZero {p_e.proof} {i_e.proof} {s_e.proof}) {s_conv})"
        if st0.status != 0 and s_e.conv_kind == "mk_vm_state":
            c_st = f"(Conv.betaVmStatus {s_e.proof})"
            return st0, f"(Conv.trans (Conv.betaSilvmExecIdle (by decide) {p_e.proof} {i_e.proof} {s_e.proof} {g_e.proof} {c_st}) {s_conv})"
        st1, _steps = S.silvm_exec(p_ws, i_ws, st0, gas)
        c1 = f"(Conv.congSilvmExec {p_conv} {i_conv} {s_conv} (Conv.refl {g_e.proof}))"
        p_lit = f"⟨{_words_lean_list(p_ws)}, by decide⟩"
        i_lit = f"⟨{_words_lean_list(i_ws)}, by decide⟩"
        s0_lit = (
            f"⟨({st0.pc} : BitVec 64), ({st0.status} : BitVec 64), "
            f"{_regs_lean_val_fn(st0.regs)}, ⟨{_words_lean_list(st0.mem)}, by decide⟩⟩"
        )
        s1_lit = (
            f"⟨({st1.pc} : BitVec 64), ({st1.status} : BitVec 64), "
            f"{_regs_lean_val_fn(st1.regs)}, ⟨{_words_lean_list(st1.mem)}, by decide⟩⟩"
        )
        reg_rfls = " ".join(f"| ⟨{k}, _⟩ => rfl" for k in range(16))
        eq_pf = f"(vmStateEq _ _ rfl rfl (fun k : Fin 16 => match k with {reg_rfls} | ⟨_ + 16, h⟩ => absurd h (by omega)) rfl)"
        c2 = f"(convSilvmExecGroundEq {p_lit} {i_lit} {s0_lit} ({gas} : BitVec 64) {s1_lit} {eq_pf})"
        return st1, f"(Conv.trans {c1} {c2})"
    raise ValueError(f"Cannot ground-evaluate VmState {e.tm} ({e.conv_kind})")


def _synth_conv_lhs_to_rhs(lhs: Elab, rhs: Elab) -> str:
    """Synthesize a `Conv [] A lhs rhs` proof for supported Module-A reductions."""
    if lhs.tm == rhs.tm:
        return f"(Conv.refl {lhs.proof})"

    if lhs.conv_kind == "lift_lower_intro":
        u, v, a, x, x_pf = lhs.conv_data
        if x.tm == rhs.tm:
            return f"(Conv.betaLift (by decide) (by decide) {a.proof} {x_pf})"

    if lhs.conv_kind == "lift" and rhs.conv_kind == "lift":
        u1, v1, a1 = lhs.conv_data
        u2, v2, a2 = rhs.conv_data
        if a1.tm == a2.tm and u1 == u2 and max(u1, v1) == max(u2, v2):
            return (
                f"(Conv.congLift (u1 := {u1}) (v1 := {v1}) (u2 := {u2}) (v2 := {v2}) "
                f"(by decide) (by decide) (by decide) (by decide) "
                f"rfl rfl (Conv.refl {a1.proof}))"
            )

    if lhs.conv_kind == "alu1":
        cname, a = lhs.conv_data
        return (
            f"(convAlu1Eq {cname} ({a.conv_data[0]} : BitVec 64) "
            f"({rhs.conv_data[0]} : BitVec 64) (by simp [evalAlu1, Silicon.w64_clz, Silicon.bitLen]))"
        )

    if lhs.conv_kind == "alu2":
        cname, _rb, a, b = lhs.conv_data
        if cname == ".clmulLo":
            tactic = "(by simp only [evalAlu2, Silicon.w64_clmul_lo, Silicon.clmul128_eq_loop]; rfl)"
        elif cname == ".clmulHi":
            tactic = "(by simp only [evalAlu2, Silicon.w64_clmul_hi, Silicon.clmul128_eq_loop]; rfl)"
        else:
            tactic = "(by rfl)"
        return (
            f"(convAlu2Eq {cname} ({a.conv_data[0]} : BitVec 64) "
            f"({b.conv_data[0]} : BitVec 64) {rhs.tm} {tactic})"
        )

    if lhs.conv_kind == "alu3":
        cname, a, b, c = lhs.conv_data
        return (
            f"(convAlu3Eq {cname} ({a.conv_data[0]} : BitVec 64) "
            f"({b.conv_data[0]} : BitVec 64) ({c.conv_data[0]} : BitVec 64) "
            f"({rhs.conv_data[0]} : BitVec 64) (by rfl))"
        )

    if lhs.conv_kind == "vm_status":
        (st_e,) = lhs.conv_data
        st_val, st_conv = _eval_ground_vm_state(st_e)
        c1 = f"(Conv.congVmStatus {st_conv})"
        c2 = f"(Conv.betaVmStatus (mkGroundVmStateTyped ({st_val.pc} : BitVec 64) ({st_val.status} : BitVec 64) {_regs_lean_val_fn(st_val.regs)} {_words_lean_list(st_val.mem)} (by decide)))"
        return f"(Conv.trans {c1} {c2})"

    if lhs.conv_kind == "vm_pc":
        (st_e,) = lhs.conv_data
        st_val, st_conv = _eval_ground_vm_state(st_e)
        c1 = f"(Conv.congVmPc {st_conv})"
        c2 = f"(Conv.betaVmPc (mkGroundVmStateTyped ({st_val.pc} : BitVec 64) ({st_val.status} : BitVec 64) {_regs_lean_val_fn(st_val.regs)} {_words_lean_list(st_val.mem)} (by decide)))"
        return f"(Conv.trans {c1} {c2})"

    if lhs.conv_kind == "vm_reg":
        k, st_e = lhs.conv_data
        st_val, st_conv = _eval_ground_vm_state(st_e)
        c1 = f"(Conv.congVmReg (k := ⟨{k}, by decide⟩) {st_conv})"
        c2 = f"(Conv.betaVmReg (k := ⟨{k}, by decide⟩) (mkGroundVmStateTyped ({st_val.pc} : BitVec 64) ({st_val.status} : BitVec 64) {_regs_lean_val_fn(st_val.regs)} {_words_lean_list(st_val.mem)} (by decide)))"
        return f"(Conv.trans {c1} {c2})"

    if lhs.conv_kind == "slice_len":
        (s_e,) = lhs.conv_data
        s_ws, s_conv = _eval_ground_slice(s_e)
        c1 = f"(Conv.congSliceLen {s_conv})"
        c2 = f"(convSliceLenEq {_words_lean_list(s_ws)} (by decide) ({rhs.conv_data[0]} : BitVec 64) (by rfl))"
        return f"(Conv.trans {c1} {c2})"

    if lhs.conv_kind == "slice_get":
        s_e, i_e = lhs.conv_data
        s_ws, s_conv = _eval_ground_slice(s_e)
        iv = int(i_e.conv_data[0])
        c1 = f"(Conv.congSliceGet {s_conv} (Conv.refl {i_e.proof}))"
        c2 = f"(convSliceGetEq {_words_lean_list(s_ws)} (by decide) ({iv} : BitVec 64) ({rhs.conv_data[0]} : BitVec 64) (by rfl))"
        return f"(Conv.trans {c1} {c2})"

    if lhs.conv_kind in ("silvm_exec", "silvm_step") and rhs.conv_kind == "mk_vm_state":
        _st_val, st_conv = _eval_ground_vm_state(lhs)
        return st_conv

    raise ValueError(f"Cannot synthesize Conv from {lhs.tm} ({lhs.conv_kind}) to {rhs.tm}")


def _align_proof(ty_e: Elab, body_e: Elab) -> str:
    """Align `body_e : HasType [] body body_e.ty` to `HasType [] body ty_e.tm`."""
    if body_e.ty == ty_e.tm:
        return body_e.proof

    if body_e.sort_stage == ".F" and ty_e.tm == f"(.Sort .S {body_e.sort_lvl})":
        return _lift_stage_pf(body_e.proof, ".F", ".S", body_e.sort_lvl)

    if ty_e.conv_kind == "idf" and body_e.conv_kind == "refl_f":
        _u, a, lhs, rhs = ty_e.conv_data
        _bu, _ba, bx = body_e.conv_data
        if bx.tm == rhs.tm:
            c_lhs_rhs = _synth_conv_lhs_to_rhs(lhs, rhs)
            c_eq = (
                f"(Conv.congIdF (by decide) (Conv.refl {a.proof}) "
                f"(Conv.symm {c_lhs_rhs}) (Conv.refl {rhs.proof}))"
            )
            return f"(HasType.conv (by decide) {body_e.proof} {ty_e.proof} {c_eq})"
        if bx.tm == lhs.tm:
            c_lhs_rhs = _synth_conv_lhs_to_rhs(lhs, rhs)
            c_eq = (
                f"(Conv.congIdF (by decide) (Conv.refl {a.proof}) "
                f"(Conv.refl {lhs.proof}) {c_lhs_rhs})"
            )
            return f"(HasType.conv (by decide) {body_e.proof} {ty_e.proof} {c_eq})"

    if ty_e.conv_kind == "eqs" and body_e.conv_kind == "refl_s":
        _u, a, lhs, rhs, rhs_pf = ty_e.conv_data
        _bu, _ba, bx, _bx_pf = body_e.conv_data
        if bx.tm == rhs.tm:
            c_lhs_rhs = _synth_conv_lhs_to_rhs(lhs, rhs)
            c_eq = (
                f"(Conv.congEqS (by decide) (Conv.refl {a.proof}) "
                f"(Conv.symm {c_lhs_rhs}) (Conv.refl {rhs_pf}))"
            )
            return f"(HasType.conv (by decide) {body_e.proof} {ty_e.proof} {c_eq})"

    raise ValueError(
        f"Type mismatch finalizing item:\n  inferred: {body_e.ty}\n  expected: {ty_e.tm}"
    )


_SILVM_HELPERS_LEAN = """
private theorem vmStateEq (a b : Silicon.VmState)
    (hpc : a.pc = b.pc) (hst : a.status = b.status)
    (hregs : ∀ k : Fin 16, a.regs k = b.regs k)
    (hmem : a.mem.words = b.mem.words) : a = b := by
  cases a with | mk pc1 st1 r1 m1 =>
  cases b with | mk pc2 st2 r2 m2 =>
  cases m1; cases m2
  simp only at hpc hst hregs hmem
  subst hpc hst hmem
  have hr : r1 = r2 := funext hregs
  subst hr; rfl

private def vmStateTm (st : Silicon.VmState) : Tm :=
  .MkVmState (.W64Lit st.pc) (.W64Lit st.status)
    (fun k => .W64Lit (st.regs k)) (.WordSliceLit st.mem.words)

private def mkGroundVmStateTyped (pc st : BitVec 64) (regs : Fin 16 → BitVec 64)
    (mem : List (BitVec 64)) (hl : mem.length ≤ SLICE_CAP) :
    HasType [] (.MkVmState (.W64Lit pc) (.W64Lit st) (fun k => .W64Lit (regs k)) (.WordSliceLit mem)) .VmState :=
  HasType.mkVmState (HasType.w64Lit CtxOk.nil) (HasType.w64Lit CtxOk.nil)
    (fun _ => HasType.w64Lit CtxOk.nil) (HasType.wordSliceLit CtxOk.nil hl)

private def convSliceLenEq (ws : List (BitVec 64)) (hl : ws.length ≤ SLICE_CAP)
    (r : BitVec 64) (h : Silicon.slice_len ⟨ws, hl⟩ = r) :
    Conv [] .Word64 (.SliceLen (.WordSliceLit ws)) (.W64Lit r) :=
  h ▸ Conv.betaSliceLen hl CtxOk.nil

private def convSliceGetEq (ws : List (BitVec 64)) (hl : ws.length ≤ SLICE_CAP)
    (i r : BitVec 64) (h : Silicon.slice_get ⟨ws, hl⟩ i = r) :
    Conv [] .Word64 (.SliceGet (.WordSliceLit ws) (.W64Lit i)) (.W64Lit r) :=
  h ▸ Conv.betaSliceGet hl CtxOk.nil

private def convSliceSetEq (ws : List (BitVec 64)) (hl : ws.length ≤ SLICE_CAP)
    (i v : BitVec 64) (r : List (BitVec 64)) (h : (Silicon.slice_set ⟨ws, hl⟩ i v).words = r) :
    Conv [] .WordSlice (.SliceSet (.WordSliceLit ws) (.W64Lit i) (.W64Lit v)) (.WordSliceLit r) :=
  h ▸ Conv.betaSliceSet hl CtxOk.nil

private def convSliceZeroEq (n : BitVec 64) (r : List (BitVec 64))
    (h : (Silicon.slice_zero n).words = r) :
    Conv [] .WordSlice (.SliceZero (.W64Lit n)) (.WordSliceLit r) :=
  h ▸ Conv.betaSliceZero (n := n) CtxOk.nil

private def convSilvmStepGroundEq (p i : Silicon.WordSlice) (s0 s1 : Silicon.VmState)
    (h : Silicon.silvm_step p i s0 = s1) :
    Conv [] .VmState (.SilVMStep (.WordSliceLit p.words) (.WordSliceLit i.words) (vmStateTm s0))
      (vmStateTm s1) := by
  subst h
  exact Conv.betaSilvmStepGround (p := p) (i := i) (m := s0.mem) (pc := s0.pc)
    (stv := s0.status) (regs := s0.regs) CtxOk.nil

/-- Staged-by-evaluation halving proof builder for arbitrary ground `SilVMExec`:
    reduces `SilVMExec p i s0 g` to `vmStateTm (Silicon.silvm_exec p i s0 g)` using
    `Conv.betaSilvmExecZero`, `Conv.betaSilvmExecIdle`, `Conv.betaSilvmExecHalf`,
    and `Conv.betaSilvmStepGround` in `O(log g)` proof depth with instant early-halt cutoff! -/
private def convSilvmExecGround (p i : Silicon.WordSlice) (s0 : Silicon.VmState) (g : BitVec 64) :
    Conv [] .VmState
      (.SilVMExec (.WordSliceLit p.words) (.WordSliceLit i.words) (vmStateTm s0) (.W64Lit g))
      (vmStateTm (Silicon.silvm_exec p i s0 g)) := by
  have hp : HasType [] (.WordSliceLit p.words) .WordSlice := HasType.wordSliceLit CtxOk.nil p.hlen
  have hi : HasType [] (.WordSliceLit i.words) .WordSlice := HasType.wordSliceLit CtxOk.nil i.hlen
  have hs0 : HasType [] (vmStateTm s0) .VmState :=
    mkGroundVmStateTyped s0.pc s0.status s0.regs s0.mem.words s0.mem.hlen
  by_cases hg0 : g = 0
  · subst hg0
    exact Conv.betaSilvmExecZero hp hi hs0
  · by_cases hst : s0.status ≠ 0
    · have hidle : Silicon.silvm_exec p i s0 g = s0 := Silicon.silvm_exec_idle p i s0 g hst
      rw [hidle]
      exact Conv.betaSilvmExecIdle hst hp hi hs0 (HasType.w64Lit CtxOk.nil) (Conv.betaVmStatus hs0)
    · have hhalf := Conv.betaSilvmExecHalf hg0 hp hi hs0
      let h := Silicon.w64_shr g 1
      have hlt : h.toNat < g.toNat := by
        have hshr : h.toNat = g.toNat / 2 := by
          simp only [h, Silicon.w64_shr]
          exact Nat.shiftRight_eq_div_pow g.toNat 1
        have hpos : 0 < g.toNat := by
          cases hg_eq : g.toNat with
          | zero =>
            have : g = 0 := BitVec.eq_of_toNat_eq hg_eq
            exact False.elim (hg0 this)
          | succ _ => exact Nat.succ_pos _
        omega
      let s1 := Silicon.silvm_exec p i s0 h
      let s2 := Silicon.silvm_exec p i s1 h
      have c1 : Conv [] .VmState
          (.SilVMExec (.WordSliceLit p.words) (.WordSliceLit i.words) (vmStateTm s0) (.W64Lit h))
          (vmStateTm s1) := convSilvmExecGround p i s0 h
      have c2 : Conv [] .VmState
          (.SilVMExec (.WordSliceLit p.words) (.WordSliceLit i.words) (vmStateTm s1) (.W64Lit h))
          (vmStateTm s2) := convSilvmExecGround p i s1 h
      have c12 : Conv [] .VmState
          (.SilVMExec (.WordSliceLit p.words) (.WordSliceLit i.words)
            (.SilVMExec (.WordSliceLit p.words) (.WordSliceLit i.words) (vmStateTm s0) (.W64Lit h))
            (.W64Lit h))
          (vmStateTm s2) :=
        Conv.trans (Conv.congSilvmExec (Conv.refl hp) (Conv.refl hi) c1 (Conv.refl (HasType.w64Lit CtxOk.nil))) c2
      have hstep_eq : Silicon.silvm_exec p i s0 g =
          if Silicon.w64_bit g 0 then Silicon.silvm_step p i s2 else s2 := by
        have hne_bool : Silicon.w64_eq g 0 = false := by
          simp only [Silicon.w64_eq]
          exact decide_eq_false hg0
        exact Silicon.OP_AX_SILVM_EXEC_STEP p i s0 g hne_bool
      rw [hstep_eq]
      by_cases hbit : Silicon.w64_bit g 0 = true
      · simp only [hbit, ↓reduceIte] at hhalf ⊢
        have c3 : Conv [] .VmState
            (.SilVMStep (.WordSliceLit p.words) (.WordSliceLit i.words)
              (.SilVMExec (.WordSliceLit p.words) (.WordSliceLit i.words)
                (.SilVMExec (.WordSliceLit p.words) (.WordSliceLit i.words) (vmStateTm s0) (.W64Lit h))
                (.W64Lit h)))
            (.SilVMStep (.WordSliceLit p.words) (.WordSliceLit i.words) (vmStateTm s2)) :=
          Conv.congSilvmStep (Conv.refl hp) (Conv.refl hi) c12
        have c4 := convSilvmStepGroundEq p i s2 (Silicon.silvm_step p i s2) rfl
        exact Conv.trans hhalf (Conv.trans c3 c4)
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hhalf ⊢
        exact Conv.trans hhalf c12
termination_by g.toNat

private def convSilvmExecGroundEq (p i : Silicon.WordSlice) (s0 : Silicon.VmState) (g : BitVec 64)
    (s1 : Silicon.VmState) (h : Silicon.silvm_exec p i s0 g = s1) :
    Conv [] .VmState
      (.SilVMExec (.WordSliceLit p.words) (.WordSliceLit i.words) (vmStateTm s0) (.W64Lit g))
      (vmStateTm s1) :=
  h ▸ convSilvmExecGround p i s0 g
"""


def export_slabs_to_lean4(
    slab_paths: Sequence[Path],
    out_lean: Path,
    module_name: str = "Silicon2LTT.ExportedCerts",
    enable_sharing: bool = True,
) -> Tuple[int, int]:
    """Parse Module-A `.slab` files and emit a self-contained Lean 4.36.0 module."""
    body_lines: List[str] = []
    manifest_entries: List[str] = []
    total_items = 0
    any_silvm = False

    for sp in slab_paths:
        raw = sp.read_bytes()
        slab = M.decode_slab(raw)
        if slab.slab_caps != 0:
            raise ValueError(f"{sp.name}: expected Module A caps=0, got {slab.slab_caps}")
        merkle_hex = slab.content_merkle_root.hex()
        stem = sp.stem.replace("-", "_")
        body_lines.append(
            f"/-! ## Slab `{sp.name}` (`items = {len(slab.items)}`, BLAKE3 `{merkle_hex[:16]}...`) -/"
        )
        body_lines.append("")
        manifest_entries.append(f'("{sp.name}", {len(slab.items)}, "{merkle_hex}")')

        for m_idx, item in enumerate(slab.items):
            if item.caps != 0 or item.axiom_mask != 0 or item.univ_arity != 0:
                raise ValueError(
                    f"{sp.name} item {m_idx}: expected caps=0, ax=0, ua=0, "
                    f"got caps={item.caps}, ax={item.axiom_mask}, ua={item.univ_arity}"
                )
            prefix = f"{stem}_m{m_idx}"
            use_counts = _count_node_uses(item)
            ds = DagState(slab, item, prefix, use_counts, enable_sharing=enable_sharing)
            ty_e = _elab_node(ds, int(item.type_root), [])
            body_e = _elab_node(ds, int(item.body_root), [])
            pf = _align_proof(ty_e, body_e)
            if ds.needs_silvm_helpers:
                any_silvm = True

            for dline in ds.defs:
                body_lines.append(dline)
            if ds.defs:
                body_lines.append("")

            body_lines.append(f"def {prefix}_ty : Tm :=")
            body_lines.append(f"  {ty_e.tm}")
            body_lines.append("")
            body_lines.append(f"def {prefix}_body : Tm :=")
            body_lines.append(f"  {body_e.tm}")
            body_lines.append("")
            body_lines.append(f"def {prefix}_typed : HasType [] {prefix}_body {prefix}_ty :=")
            body_lines.append(f"  {pf}")
            body_lines.append("")
            body_lines.append(
                f"theorem {prefix}_sem_valid : Nonempty (SemValid [] {prefix}_body {prefix}_ty) :="
            )
            body_lines.append(f"  ⟨soundness_typing {prefix}_typed⟩")
            body_lines.append("")
            total_items += 1

    header_lines: List[str] = [
        "import Silicon2LTT.Soundness",
        "",
        "/-!",
        f"# `{module_name}`: Certified Module-A `.slab` -> Lean 4.36.0 Bridge",
        "",
        "Auto-generated by `tools/export_slab_to_lean4.py` directly from binary SLIR-v3",
        "Module-A (`caps = 0`, `axiom_mask = 0x0000`) `.slab` slabs.",
        "Every exported item carries:",
        "1. Its exact decoded `Silicon2LTT.Tm` type and proof body (with DAG-sharing `def`s),",
        "2. A machine-checked constructive `HasType [] body ty` derivation, and",
        "3. Semantic validity `SemValid [] body ty` via `Soundness.soundness_typing`.",
        "",
        "**100% Constructive:** 0 `sorry`, 0 warnings, 0 custom axioms (`<= [propext, Quot.sound]`).",
        "-/",
        "",
        f"namespace {module_name}",
        "",
        "open Silicon2LTT",
        "open Silicon2LTT.Sem",
        "open Silicon2LTT.Soundness",
        "",
        "private def convAlu1Eq (op : AluOp1) (a r : BitVec 64) (h : evalAlu1 op a = r) :",
        "    Conv [] .Word64 (.W64Alu1 op (.W64Lit a)) (.W64Lit r) :=",
        "  h ▸ Conv.betaAlu1 (op := op) (a := a) CtxOk.nil",
        "",
        "private def convAlu2Eq (op : AluOp2) (a b : BitVec 64) (r : Tm) (h : evalAlu2 op a b = r) :",
        "    Conv [] (if op.returnsBool then .Bool else .Word64)",
        "      (.W64Alu2 op (.W64Lit a) (.W64Lit b)) r :=",
        "  h ▸ Conv.betaAlu2 (op := op) (a := a) (b := b) CtxOk.nil",
        "",
        "private def convAlu3Eq (op : AluOp3) (a b c r : BitVec 64) (h : evalAlu3 op a b c = r) :",
        "    Conv [] .Word64 (.W64Alu3 op (.W64Lit a) (.W64Lit b) (.W64Lit c)) (.W64Lit r) :=",
        "  h ▸ Conv.betaAlu3 (op := op) (a := a) (b := b) (c := c) CtxOk.nil",
        "",
    ]

    if any_silvm:
        header_lines.append("set_option maxRecDepth 16384")
        header_lines.append("set_option maxHeartbeats 4000000")
        header_lines.append("")
        header_lines.extend(_SILVM_HELPERS_LEAN.strip("\n").splitlines())
        header_lines.append("")

    footer_lines: List[str] = [
        "/-- Manifest of exported Module-A `.slab` certificates `(filename, items, blake3_merkle)`. -/",
        "def exportedManifest : List (String × Nat × String) := [",
    ]
    for idx, entry in enumerate(manifest_entries):
        sep = "," if idx + 1 < len(manifest_entries) else ""
        footer_lines.append(f"  {entry}{sep}")
    footer_lines.extend(
        [
            "]",
            "",
            f"theorem exported_slab_count : exportedManifest.length = {len(slab_paths)} := rfl",
            "",
            "theorem exported_certs_consistent (t : Tm) : ¬ Nonempty (HasType [] t .Empty) :=",
            "  silicon_2ltt_a_consistent t",
            "",
            f"end {module_name}",
            "",
        ]
    )

    out_lean.write_text("\n".join(header_lines + body_lines + footer_lines), encoding="utf-8")
    return len(slab_paths), total_items


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Export Module-A .slab slabs to Lean 4.36.0")
    parser.add_argument(
        "--golden-dir",
        default=str(_REPO_ROOT.joinpath("units", "golden")),
        help="Directory containing golden .slab files",
    )
    parser.add_argument(
        "--out",
        default=str(_REPO_ROOT.joinpath("metatheory_lean4", "Silicon2LTT", "ExportedCerts.lean")),
        help="Output Lean 4 file path",
    )
    parser.add_argument(
        "--module",
        default="Silicon2LTT.ExportedCerts",
        help="Lean 4 namespace/module name",
    )
    parser.add_argument(
        "--silvm-suite",
        action="store_true",
        help="Export the curated Module-A SilVM-0 execution suite (G049, G050, G053)",
    )
    parser.add_argument(
        "slabs",
        nargs="*",
        help="Optional list of .slab filenames or paths",
    )
    args = parser.parse_args(argv)

    gdir = Path(args.golden_dir)
    if args.slabs:
        slab_paths = [Path(s) if Path(s).exists() else gdir.joinpath(s) for s in args.slabs]
    elif args.silvm_suite:
        slab_paths = [gdir.joinpath(name) for name in SILVM_SLABS]
    else:
        slab_paths = [gdir.joinpath(name) for name in DEFAULT_SLABS]

    out_lean = Path(args.out)
    n_slabs, n_items = export_slabs_to_lean4(slab_paths, out_lean, module_name=args.module)
    print(f"[export_slab_to_lean4] OK: exported {n_slabs} .slab slabs ({n_items} items) -> {out_lean}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
