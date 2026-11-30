"""Certified Module-A (caps = 0) `.slab` -> Lean 4.36.0 Certificate Bridge.

Parses real binary SLIR-v3 `.slab` slabs via `units.slir_v3.decode_slab`, validates
Module-A constraints (`slab_caps == 0`, `item.caps == 0`, `axiom_mask == 0`,
`univ_arity == 0`), elaborates each item DAG into Church-style `Silicon2LTT.Tm` ASTs
with explicit constructive `HasType [] body ty` derivations, and emits native Lean 4.36.0
theorems under `metatheory_lean4/Silicon2LTT/ExportedCerts.lean` proved semantically
valid via `Silicon2LTT.Soundness.soundness_typing` (0 sorry, 0 warnings, 0 custom axioms).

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


def _elab_ref(
    item: M.ItemSpec,
    ref: M.TermRef,
    ctx: List[Tuple[str, str, int, str]],
) -> Elab:
    if ref.tag == 0:
        return _elab_node(item, int(ref.val), ctx)
    if ref.tag == M.REF_INLINE:
        val = int(ref.val)
        if val >= M.INLINE_VAR_BASE:
            k = val - M.INLINE_VAR_BASE
            return _elab_var(k, ctx)
        op = M.INLINE_PRIM_TO_OPCODE.get(val)
        if op is None:
            raise ValueError(f"Unknown inline primitive tag val={val}")
        return _elab_prim_op(op, ctx)
    raise ValueError(f"Unsupported TermRef tag={ref.tag} val={ref.val}")


def _elab_var(k: int, ctx: List[Tuple[str, str, int, str]]) -> Elab:
    idx = len(ctx) - 1 - k
    if idx < 0:
        raise ValueError(f"Unbound De Bruijn variable Var {k} in ctx len {len(ctx)}")
    ty_tm, stg, lvl, _ = ctx[idx]
    ctx_ok = _ctx_ok_expr(ctx)
    pf = f"(HasType.var {ctx_ok} (CtxGet.zero {ty_tm} []))" if k == 0 and len(ctx) == 1 else f"(HasType.var {ctx_ok} {_ctx_get_expr(k)})"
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


def _elab_node(
    item: M.ItemSpec,
    idx: int,
    ctx: List[Tuple[str, str, int, str]],
) -> Elab:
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
        n = _elab_ref(item, node.children[0], ctx)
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

    if op in ALU1_MAP:
        cname = ALU1_MAP[op]
        a = _elab_ref(item, node.children[0], ctx)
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
        a = _elab_ref(item, node.children[0], ctx)
        b = _elab_ref(item, node.children[1], ctx)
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
        a = _elab_ref(item, node.children[0], ctx)
        b = _elab_ref(item, node.children[1], ctx)
        c = _elab_ref(item, node.children[2], ctx)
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
        a = _elab_ref(item, node.children[0], ctx)
        assert a.sort_stage is not None and a.sort_lvl is not None
        u1 = a.sort_lvl
        s1 = a.sort_stage
        ctx2 = list(ctx) + [(a.tm, s1, u1, a.proof)]
        b = _elab_ref(item, node.children[1], ctx2)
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
        a = _elab_ref(item, node.children[0], ctx)
        assert a.sort_stage is not None and a.sort_lvl is not None
        u1 = a.sort_lvl
        s1 = a.sort_stage
        ctx2 = list(ctx) + [(a.tm, s1, u1, a.proof)]
        body = _elab_ref(item, node.children[1], ctx2)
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
        )

    if op == M.OP_BY_NAME["OP_SIGMA"]:
        a = _elab_ref(item, node.children[0], ctx)
        assert a.sort_stage is not None and a.sort_lvl is not None
        u1 = a.sort_lvl
        s1 = a.sort_stage
        ctx2 = list(ctx) + [(a.tm, s1, u1, a.proof)]
        b = _elab_ref(item, node.children[1], ctx2)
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
        )

    if op == M.OP_BY_NAME["OP_PAIR"]:
        sig_node = item.nodes[int(node.children[0].val)]
        assert sig_node.op == M.OP_BY_NAME["OP_SIGMA"]
        a_ty = _elab_ref(item, sig_node.children[0], ctx)
        assert a_ty.sort_stage is not None and a_ty.sort_lvl is not None
        u1, s1 = a_ty.sort_lvl, a_ty.sort_stage
        ctx2 = list(ctx) + [(a_ty.tm, s1, u1, a_ty.proof)]
        b_ty = _elab_ref(item, sig_node.children[1], ctx2)
        assert b_ty.sort_stage is not None and b_ty.sort_lvl is not None
        u2, s2 = b_ty.sort_lvl, b_ty.sort_stage
        fst_v = _elab_ref(item, node.children[1], ctx)
        snd_v = _elab_ref(item, node.children[2], ctx)
        return Elab(
            tm=f"(.Pair {u1} {u2} {a_ty.tm} {b_ty.tm} {fst_v.tm} {snd_v.tm})",
            ty=f"(.Sigma {u1} {u2} {a_ty.tm} {b_ty.tm})",
            proof=f"(HasType.pair (by decide) (by decide) {a_ty.proof} {b_ty.proof} {fst_v.proof} {snd_v.proof})",
            ty_stage=_stage_join(s1, s2),
            ty_lvl=max(u1, u2),
        )

    if op == M.OP_BY_NAME["OP_LIFT"]:
        u_obj, v_obj = node.payload
        u, v = int(u_obj.c_eff), int(v_obj.c_eff)
        a = _elab_ref(item, node.children[0], ctx)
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
        a = _elab_ref(item, node.children[0], ctx)
        assert a.sort_stage is not None
        x = _elab_ref(item, node.children[1], ctx)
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
        e = _elab_ref(item, node.children[0], ctx)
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
        p = _elab_ref(item, node.children[0], ctx)
        e = _elab_ref(item, node.children[1], ctx)
        lam_node = item.nodes[int(node.children[0].val)]
        assert lam_node.op == M.OP_BY_NAME["OP_LAM"]
        ctx_e = list(ctx) + [(".Empty", ".F", 0, f"(HasType.empty {ctx_ok})")]
        p_body = _elab_ref(item, lam_node.children[1], ctx_e)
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
        a = _elab_ref(item, node.children[0], ctx)
        assert a.sort_stage == ".F" and a.sort_lvl is not None
        u = a.sort_lvl
        lhs = _elab_ref(item, node.children[1], ctx)
        rhs = _elab_ref(item, node.children[2], ctx)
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
        a = _elab_ref(item, node.children[0], ctx)
        assert a.sort_stage == ".F" and a.sort_lvl is not None
        u = a.sort_lvl
        x = _elab_ref(item, node.children[1], ctx)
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
        a = _elab_ref(item, node.children[0], ctx)
        assert a.sort_stage is not None and a.sort_lvl is not None
        u = a.sort_lvl
        lhs = _elab_ref(item, node.children[1], ctx)
        rhs = _elab_ref(item, node.children[2], ctx)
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
        a = _elab_ref(item, node.children[0], ctx)
        assert a.sort_stage is not None and a.sort_lvl is not None
        u = a.sort_lvl
        x = _elab_ref(item, node.children[1], ctx)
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
    if ty_tm.startswith("(.Sort "):
        return f"(HasType.sort {ctx_ok} (by decide))"
    raise ValueError(f"Cannot synthesize sort proof for {ty_tm}")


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

    raise ValueError(f"Cannot synthesize Conv from {lhs.tm} ({lhs.conv_kind}) to {rhs.tm}")


def _finalize_item_proof(ty_e: Elab, body_e: Elab) -> str:
    """Align `body_e : HasType [] body body_e.ty` to `HasType [] body ty_e.tm`."""
    if body_e.ty == ty_e.tm:
        return body_e.proof

    if body_e.sort_stage == ".F" and ty_e.tm == f"(.Sort .S {body_e.sort_lvl})":
        return _lift_stage_pf(body_e.proof, ".F", ".S", body_e.sort_lvl)

    if ty_e.conv_kind == "idf" and body_e.conv_kind == "refl_f":
        u, a, lhs, rhs = ty_e.conv_data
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
        u, a, lhs, rhs, rhs_pf = ty_e.conv_data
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


def export_slabs_to_lean4(slab_paths: Sequence[Path], out_lean: Path) -> Tuple[int, int]:
    """Parse Module-A `.slab` files and emit `Silicon2LTT/ExportedCerts.lean`."""
    lines: List[str] = [
        "import Silicon2LTT.Soundness",
        "",
        "/-!",
        "# `Silicon2LTT.ExportedCerts`: Certified Module-A `.slab` -> Lean 4.36.0 Bridge",
        "",
        "Auto-generated by `tools/export_slab_to_lean4.py` directly from binary SLIR-v3",
        "Module-A (`caps = 0`, `axiom_mask = 0x0000`) `.slab` slabs under `units/golden/`.",
        "Every exported item carries:",
        "1. Its exact decoded `Silicon2LTT.Tm` type and proof body,",
        "2. A machine-checked constructive `HasType [] body ty` derivation, and",
        "3. Semantic validity `SemValid [] body ty` via `Soundness.soundness_typing`.",
        "",
        "**100% Constructive:** 0 `sorry`, 0 warnings, 0 custom axioms (`<= [propext, Quot.sound]`).",
        "-/",
        "",
        "namespace Silicon2LTT.ExportedCerts",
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

    manifest_entries: List[str] = []
    total_items = 0

    for sp in slab_paths:
        raw = sp.read_bytes()
        slab = M.decode_slab(raw)
        if slab.slab_caps != 0:
            raise ValueError(f"{sp.name}: expected Module A caps=0, got {slab.slab_caps}")
        merkle_hex = slab.content_merkle_root.hex()
        stem = sp.stem
        lines.append(
            f"/-! ## Slab `{sp.name}` (`items = {len(slab.items)}`, BLAKE3 `{merkle_hex[:16]}...`) -/"
        )
        lines.append("")
        manifest_entries.append(f'("{sp.name}", {len(slab.items)}, "{merkle_hex}")')

        for m_idx, item in enumerate(slab.items):
            if item.caps != 0 or item.axiom_mask != 0 or item.univ_arity != 0:
                raise ValueError(
                    f"{sp.name} item {m_idx}: expected caps=0, ax=0, ua=0, "
                    f"got caps={item.caps}, ax={item.axiom_mask}, ua={item.univ_arity}"
                )
            ty_e = _elab_node(item, int(item.type_root), [])
            body_e = _elab_node(item, int(item.body_root), [])
            pf = _finalize_item_proof(ty_e, body_e)
            prefix = f"{stem}_m{m_idx}"

            lines.append(f"def {prefix}_ty : Tm :=")
            lines.append(f"  {ty_e.tm}")
            lines.append("")
            lines.append(f"def {prefix}_body : Tm :=")
            lines.append(f"  {body_e.tm}")
            lines.append("")
            lines.append(f"def {prefix}_typed : HasType [] {prefix}_body {prefix}_ty :=")
            lines.append(f"  {pf}")
            lines.append("")
            lines.append(f"theorem {prefix}_sem_valid : Nonempty (SemValid [] {prefix}_body {prefix}_ty) :=")
            lines.append(f"  ⟨soundness_typing {prefix}_typed⟩")
            lines.append("")
            total_items += 1

    lines.append("/-- Manifest of exported Module-A `.slab` certificates `(filename, items, blake3_merkle)`. -/")
    lines.append("def exportedManifest : List (String × Nat × String) := [")
    for idx, entry in enumerate(manifest_entries):
        sep = "," if idx + 1 < len(manifest_entries) else ""
        lines.append(f"  {entry}{sep}")
    lines.append("]")
    lines.append("")
    lines.append(f"theorem exported_slab_count : exportedManifest.length = {len(slab_paths)} := rfl")
    lines.append("")
    lines.append(
        "theorem exported_certs_consistent (t : Tm) : ¬ Nonempty (HasType [] t .Empty) :="
    )
    lines.append("  silicon_2ltt_a_consistent t")
    lines.append("")
    lines.append("end Silicon2LTT.ExportedCerts")
    lines.append("")

    out_lean.write_text("\n".join(lines), encoding="utf-8")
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
        "slabs",
        nargs="*",
        help="Optional list of .slab filenames or paths (default: curated Module-A flagship suite)",
    )
    args = parser.parse_args(argv)

    gdir = Path(args.golden_dir)
    if args.slabs:
        slab_paths = [Path(s) if Path(s).exists() else gdir.joinpath(s) for s in args.slabs]
    else:
        slab_paths = [gdir.joinpath(name) for name in DEFAULT_SLABS]

    out_lean = Path(args.out)
    n_slabs, n_items = export_slabs_to_lean4(slab_paths, out_lean)
    print(f"[export_slab_to_lean4] OK: exported {n_slabs} .slab slabs ({n_items} items) -> {out_lean}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
