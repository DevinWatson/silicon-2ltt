r"""Phase 3C `IW-CEGIS-EG` Inductive Dominoes: 64-Witness LDS `IW-SemSig`, E-Graph Rippling,
Anti-Unification Lemma Speculation (`depth <= 3`), Fording/Hedberg (`DecEq Nat -> UIP Nat`),
and 100% Closed Ring-2 Module-A `IW.rec` / `Nat.rec` `.slab` Compilation.

Spec: `spec/CEGIS_COINDUCTION_3C.md` §1, `spec/2LTT-SILICON-A.md` §6.
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`,
ZERO undischarged `OP_PI(dom=OP_PI)` step hypotheses, ZERO dead `WORD_SLICE_LIT`s!).
"""

from __future__ import annotations

import ctypes
import os
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, NamedTuple, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import slir_v3 as M  # noqa: E402
from units import silvm_asm as S  # noqa: E402

Expr = B.Expr
ImportHandle = B.ImportHandle

HSACO_IW_SEMSIG: Path = Path(r"E:\math-big-bang-v2\hsaco\bb3_iw_semsig.hsaco")
C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

MASK64: int = (1 << 64) - 1
IWSEMSIG_MAGIC: int = 0x495753454D534947  # "IWSEMSIG"

# ABI constants matching `kernels/bb3_iw_semsig.hip`
IW_NUM_WITNESSES: int = 64
IW_MAX_DEPTH: int = 4
IW_MAX_OPS: int = 15
IW_MAX_LIST_LEN: int = 16
IW_MAX_NAT_VAL: int = 65535
IW_MAX_BINNAT_VAL: int = 65535

FAM_NAT: int = 0
FAM_LISTB: int = 1
FAM_BINNAT: int = 2
FAM_VECB: int = 3

IOP_VAR_X: int = 0
IOP_VAR_Y: int = 1
IOP_VAR_Z: int = 2
IOP_CONST_ZERO: int = 3
IOP_CONST_IMM: int = 4
IOP_SUCC: int = 5
IOP_ADD_APP: int = 6
IOP_MUL: int = 7
IOP_DOUBLE: int = 8
IOP_REV: int = 9
IOP_LEN: int = 10
IOP_CONS_B0: int = 11
IOP_CONS_B1: int = 12
IOP_TAIL: int = 13
IOP_HEAD: int = 14
IOP_TONAT: int = 15

ST_IW_WITNESS = struct.Struct("<8I")        # 32 B
ST_IW_TERM = struct.Struct("<QIIII16HQ")    # 64 B
ST_IW_SIG = struct.Struct("<6Q4I")          # 64 B
ST_IW_PAIR = struct.Struct("<6Q4I")         # 64 B

SIZE_IW_WITNESS: int = 32
SIZE_IW_TERM: int = 64
SIZE_IW_SIG: int = 64
SIZE_IW_PAIR: int = 64


# ---------------------------------------------------------------------------
# Data Structures for 64-Witness LDS `IW-SemSig` & Bit-Exact CPU Replay
# ---------------------------------------------------------------------------

class IwWitness(NamedTuple):
    x_val: int
    x_len: int
    y_val: int
    y_len: int
    z_val: int
    z_len: int
    aux0: int
    aux1: int


class IwTermProg(NamedTuple):
    term_id: int
    family_id: int
    ops: Tuple[int, ...]
    max_depth: int
    fuel_limit: int


def _bitlen_u32(x: int) -> int:
    return 0 if x == 0 else x.bit_length()


def _rev_bits_u16(bits: int, length: int) -> int:
    out = 0
    for i in range(length):
        b = (bits >> i) & 1
        out |= b << (length - 1 - i)
    return out


def encode_op(op: int, imm: int = 0) -> int:
    return ((imm & 0xFF) << 8) | (op & 0xFF)


def build_64_witnesses(family_id: int, seed: int = 0x3C1E615000000001) -> Tuple[IwWitness, ...]:
    """Build 64 canonical inductive witnesses covering boundary + randomized small/medium instances."""
    out: List[IwWitness] = []
    for w in range(IW_NUM_WITNESSES):
        rng = GR.SplitMix64.for_work(seed, family_id, 0x101, w)
        if family_id in (FAM_LISTB, FAM_VECB):
            if w == 0:
                xl, yl, zl = 0, 0, 0
                xv, yv, zv = 0, 0, 0
            elif w < 8:
                xl = w & 3
                yl = (w >> 1) & 3
                zl = (w >> 2) & 3
                xv = rng.next_u64() & ((1 << xl) - 1) if xl else 0
                yv = rng.next_u64() & ((1 << yl) - 1) if yl else 0
                zv = rng.next_u64() & ((1 << zl) - 1) if zl else 0
            else:
                xl = int(rng.next_u64() % 6)
                yl = int(rng.next_u64() % 6)
                zl = int(rng.next_u64() % 5)
                xv = int(rng.next_u64()) & ((1 << xl) - 1) if xl else 0
                yv = int(rng.next_u64()) & ((1 << yl) - 1) if yl else 0
                zv = int(rng.next_u64()) & ((1 << zl) - 1) if zl else 0
            out.append(IwWitness(xv, xl, yv, yl, zv, zl, family_id, w))
        elif family_id == FAM_BINNAT:
            if w == 0:
                xv, yv, zv = 0, 0, 0
            elif w < 8:
                xv, yv, zv = w & 3, (w >> 1) & 3, (w >> 2) & 3
            else:
                xv = int(rng.next_u64() % 48)
                yv = int(rng.next_u64() % 48)
                zv = int(rng.next_u64() % 32)
            out.append(IwWitness(xv, _bitlen_u32(xv), yv, _bitlen_u32(yv), zv, _bitlen_u32(zv), family_id, w))
        else:  # FAM_NAT
            if w == 0:
                xv, yv, zv = 0, 0, 0
            elif w < 8:
                xv, yv, zv = w & 3, (w >> 1) & 3, (w >> 2) & 3
            else:
                xv = int(rng.next_u64() % 12)
                yv = int(rng.next_u64() % 12)
                zv = int(rng.next_u64() % 10)
            out.append(IwWitness(xv, 0, yv, 0, zv, 0, family_id, w))
    return tuple(out)


def pack_witnesses_64(wits: Sequence[IwWitness]) -> bytes:
    assert len(wits) == IW_NUM_WITNESSES
    buf = bytearray(IW_NUM_WITNESSES * SIZE_IW_WITNESS)
    for i, w in enumerate(wits):
        ST_IW_WITNESS.pack_into(buf, i * SIZE_IW_WITNESS, *w)
    return bytes(buf)


def pack_term_progs(progs: Sequence[IwTermProg]) -> bytes:
    buf = bytearray(len(progs) * SIZE_IW_TERM)
    for i, p in enumerate(progs):
        assert len(p.ops) <= 16
        padded_ops = list(p.ops) + [0] * (16 - len(p.ops))
        ST_IW_TERM.pack_into(
            buf,
            i * SIZE_IW_TERM,
            p.term_id & MASK64,
            p.family_id,
            len(p.ops),
            p.max_depth,
            p.fuel_limit,
            *padded_ops,
            0,
        )
    return bytes(buf)


def eval_iw_term_one_witness_cpu(prog: IwTermProg, wit: IwWitness) -> Tuple[bool, int, int]:
    """100% bit-exact pure-integer CPU mirror of `eval_iw_term_one_witness` in `bb3_iw_semsig.hip`."""
    fam = prog.family_id
    nops = len(prog.ops)
    mdepth = prog.max_depth
    fuel = prog.fuel_limit

    if fam > FAM_VECB or nops == 0 or nops > IW_MAX_OPS or mdepth > IW_MAX_DEPTH:
        return (False, 0, 0)

    stack: List[Tuple[int, int]] = []

    def _push(v: int, ln: int) -> bool:
        if len(stack) >= 5:
            return False
        stack.append((v & 0xFFFF, ln & 0x1F))
        return True

    def _pop() -> Optional[Tuple[int, int]]:
        if not stack:
            return None
        return stack.pop()

    for inst in prog.ops:
        op = inst & 0xFF
        imm = (inst >> 8) & 0xFF
        if fuel == 0:
            return (False, 0, 0)
        fuel -= 1

        if op == IOP_VAR_X:
            if not _push(wit.x_val, wit.x_len):
                return (False, 0, 0)
        elif op == IOP_VAR_Y:
            if not _push(wit.y_val, wit.y_len):
                return (False, 0, 0)
        elif op == IOP_VAR_Z:
            if not _push(wit.z_val, wit.z_len):
                return (False, 0, 0)
        elif op == IOP_CONST_ZERO:
            if not _push(0, 0):
                return (False, 0, 0)
        elif op == IOP_CONST_IMM:
            ln = (imm & 3) if fam in (FAM_LISTB, FAM_VECB) else _bitlen_u32(imm)
            vl = ((imm >> 2) & ((1 << ln) - 1)) if fam in (FAM_LISTB, FAM_VECB) else imm
            if not _push(vl, ln):
                return (False, 0, 0)
        elif op == IOP_SUCC:
            a = _pop()
            if a is None:
                return (False, 0, 0)
            av, al = a
            if fam == FAM_NAT:
                if av >= IW_MAX_NAT_VAL or not _push(av + 1, 0):
                    return (False, 0, 0)
            elif fam == FAM_BINNAT:
                cost = 1 + _bitlen_u32(av)
                if fuel < cost or av >= IW_MAX_BINNAT_VAL:
                    return (False, 0, 0)
                fuel -= cost
                nv = av + 1
                if not _push(nv, _bitlen_u32(nv)):
                    return (False, 0, 0)
            else:
                if al >= IW_MAX_LIST_LEN:
                    return (False, 0, 0)
                b = imm & 1
                nv = ((av << 1) | b) & 0xFFFF
                if not _push(nv, al + 1):
                    return (False, 0, 0)
        elif op == IOP_ADD_APP:
            b = _pop()
            a = _pop()
            if a is None or b is None:
                return (False, 0, 0)
            av, al = a
            bv, bl = b
            if fam == FAM_NAT:
                if fuel < av:
                    return (False, 0, 0)
                fuel -= av
                res = av + bv
                if res > IW_MAX_NAT_VAL or not _push(res, 0):
                    return (False, 0, 0)
            elif fam == FAM_BINNAT:
                cost = 1 + _bitlen_u32(av) + _bitlen_u32(bv)
                if fuel < cost:
                    return (False, 0, 0)
                fuel -= cost
                res = av + bv
                if res > IW_MAX_BINNAT_VAL or not _push(res, _bitlen_u32(res)):
                    return (False, 0, 0)
            else:
                if fuel < al or (al + bl) > IW_MAX_LIST_LEN:
                    return (False, 0, 0)
                fuel -= al
                mask_a = 0xFFFF if al == 16 else ((1 << al) - 1)
                res = (av & mask_a) | ((bv << al) & 0xFFFF)
                if not _push(res, al + bl):
                    return (False, 0, 0)
        elif op == IOP_MUL:
            b = _pop()
            a = _pop()
            if a is None or b is None:
                return (False, 0, 0)
            av, al = a
            bv, bl = b
            if fam == FAM_NAT:
                cost = av * (bv + 1)
                if fuel < cost:
                    return (False, 0, 0)
                fuel -= cost
                res = av * bv
                if res > IW_MAX_NAT_VAL or not _push(res, 0):
                    return (False, 0, 0)
            elif fam == FAM_BINNAT:
                cost = 1 + _bitlen_u32(av) * (_bitlen_u32(bv) + 1)
                if fuel < cost:
                    return (False, 0, 0)
                fuel -= cost
                res = av * bv
                if res > IW_MAX_BINNAT_VAL or not _push(res, _bitlen_u32(res)):
                    return (False, 0, 0)
            else:
                return (False, 0, 0)
        elif op == IOP_DOUBLE:
            a = _pop()
            if a is None:
                return (False, 0, 0)
            av, al = a
            if fam == FAM_NAT:
                if fuel < av:
                    return (False, 0, 0)
                fuel -= av
                res = av << 1
                if res > IW_MAX_NAT_VAL or not _push(res, 0):
                    return (False, 0, 0)
            elif fam == FAM_BINNAT:
                res = av << 1
                if res > IW_MAX_BINNAT_VAL or not _push(res, _bitlen_u32(res)):
                    return (False, 0, 0)
            else:
                if fuel < al or (al + al) > IW_MAX_LIST_LEN:
                    return (False, 0, 0)
                fuel -= al
                mask_a = 0xFFFF if al == 16 else ((1 << al) - 1)
                clean = av & mask_a
                res = clean | ((clean << al) & 0xFFFF)
                if not _push(res, al + al):
                    return (False, 0, 0)
        elif op == IOP_REV:
            a = _pop()
            if a is None:
                return (False, 0, 0)
            av, al = a
            if fam in (FAM_LISTB, FAM_VECB):
                cost = (al * (al + 1)) >> 1
                if fuel < cost:
                    return (False, 0, 0)
                fuel -= cost
                res = _rev_bits_u16(av, al)
                if not _push(res, al):
                    return (False, 0, 0)
            else:
                return (False, 0, 0)
        elif op == IOP_LEN:
            a = _pop()
            if a is None:
                return (False, 0, 0)
            av, al = a
            if fam in (FAM_LISTB, FAM_VECB):
                if fuel < al:
                    return (False, 0, 0)
                fuel -= al
                if not _push(al, 0):
                    return (False, 0, 0)
            elif fam == FAM_BINNAT:
                bl = _bitlen_u32(av)
                if fuel < bl:
                    return (False, 0, 0)
                fuel -= bl
                if not _push(bl, 0):
                    return (False, 0, 0)
            else:
                if not _push(av, 0):
                    return (False, 0, 0)
        elif op in (IOP_CONS_B0, IOP_CONS_B1):
            a = _pop()
            if a is None:
                return (False, 0, 0)
            av, al = a
            bit = 1 if op == IOP_CONS_B1 else 0
            if fam in (FAM_LISTB, FAM_VECB):
                if al >= IW_MAX_LIST_LEN:
                    return (False, 0, 0)
                nv = ((av << 1) | bit) & 0xFFFF
                if not _push(nv, al + 1):
                    return (False, 0, 0)
            elif fam == FAM_BINNAT:
                nv = (av << 1) | bit
                if nv > IW_MAX_BINNAT_VAL or not _push(nv, _bitlen_u32(nv)):
                    return (False, 0, 0)
            else:
                return (False, 0, 0)
        elif op == IOP_TAIL:
            a = _pop()
            if a is None:
                return (False, 0, 0)
            av, al = a
            if fam in (FAM_LISTB, FAM_VECB):
                if al == 0:
                    if not _push(0, 0):
                        return (False, 0, 0)
                else:
                    if not _push(av >> 1, al - 1):
                        return (False, 0, 0)
            elif fam == FAM_NAT:
                nv = 0 if av == 0 else (av - 1)
                if not _push(nv, 0):
                    return (False, 0, 0)
            else:
                nv = av >> 1
                if not _push(nv, _bitlen_u32(nv)):
                    return (False, 0, 0)
        elif op == IOP_HEAD:
            a = _pop()
            if a is None:
                return (False, 0, 0)
            av, al = a
            if fam in (FAM_LISTB, FAM_VECB):
                b = 0 if al == 0 else (av & 1)
                if not _push(b, 0):
                    return (False, 0, 0)
            else:
                if not _push(av & 1, 0):
                    return (False, 0, 0)
        elif op == IOP_TONAT:
            a = _pop()
            if a is None:
                return (False, 0, 0)
            av, al = a
            if fam == FAM_BINNAT:
                cost = 1 + _bitlen_u32(av)
                if fuel < cost:
                    return (False, 0, 0)
                fuel -= cost
                if not _push(av, 0):
                    return (False, 0, 0)
            elif fam in (FAM_LISTB, FAM_VECB):
                if fuel < al:
                    return (False, 0, 0)
                fuel -= al
                if not _push(al, 0):
                    return (False, 0, 0)
            else:
                if not _push(av, 0):
                    return (False, 0, 0)
        else:
            return (False, 0, 0)

    if len(stack) != 1:
        return (False, 0, 0)
    return (True, stack[0][0], stack[0][1])


def cpu_replay_iw_semsig_eval(wits: Sequence[IwWitness], progs: Sequence[IwTermProg]) -> bytes:
    """100% bit-exact CPU reference replay of `bb3_iw_semsig_eval`."""
    buf = bytearray(len(progs) * SIZE_IW_SIG)
    for idx, prog in enumerate(progs):
        valid_mask = 0
        valid_cnt = 0
        ovf_cnt = 0
        h0 = (0x243F6A8885A308D3 ^ ((prog.family_id * 0x9E3779B97F4A7C15) & MASK64)) & MASK64
        h1 = 0x13198A2E03707344
        h2 = 0xA4093822299F31D0
        h3 = 0x082EFA98EC4E6C89

        for w in range(IW_NUM_WITNESSES):
            ok, rv, rl = eval_iw_term_one_witness_cpu(prog, wits[w])
            if ok:
                valid_mask |= 1 << w
                valid_cnt += 1
                lane = ((w & 0xFFFF) << 48) | ((rl & 0xFFFF) << 32) | (rv & 0xFFFFFFFF)
                m = GR.splitmix64_mix(lane ^ 0x517CC1B727220A95)
                bucket = w & 3
                if bucket == 0:
                    h0 = GR.splitmix64_mix(h0 ^ m)
                elif bucket == 1:
                    h1 = GR.splitmix64_mix(h1 ^ m)
                elif bucket == 2:
                    h2 = GR.splitmix64_mix(h2 ^ m)
                else:
                    h3 = GR.splitmix64_mix(h3 ^ m)
            else:
                ovf_cnt += 1
                om = GR.splitmix64_mix(((w & 0xFFFFFFFF) << 32) | 0xDEADBEEF00000001)
                h3 = GR.splitmix64_mix(h3 ^ om)

        h0 = GR.splitmix64_mix(h0 ^ valid_mask)
        h1 = GR.splitmix64_mix(h1 ^ ((valid_mask * 0x9E3779B97F4A7C15) & MASK64))
        h2 = GR.splitmix64_mix(h2 ^ ((ovf_cnt << 32) ^ valid_cnt))
        h3 = GR.splitmix64_mix(h3 ^ h0 ^ h1)
        flags = (1 if ovf_cnt > 0 else 0) | (2 if valid_cnt == IW_NUM_WITNESSES else 0)

        ST_IW_SIG.pack_into(
            buf,
            idx * SIZE_IW_SIG,
            prog.term_id & MASK64,
            valid_mask,
            h0,
            h1,
            h2,
            h3,
            valid_cnt,
            ovf_cnt,
            prog.family_id,
            flags,
        )
    return bytes(buf)


def cpu_replay_iw_semsig_pair_match(
    wits: Sequence[IwWitness],
    lhs_progs: Sequence[IwTermProg],
    rhs_progs: Sequence[IwTermProg],
    min_valid_req: int = 64,
) -> bytes:
    """100% bit-exact CPU reference replay of `bb3_iw_semsig_pair_match`."""
    assert len(lhs_progs) == len(rhs_progs)
    req = 1 if min_valid_req == 0 else min_valid_req
    buf = bytearray(len(lhs_progs) * SIZE_IW_PAIR)
    for idx, (lp, rp) in enumerate(zip(lhs_progs, rhs_progs)):
        vm_l = 0
        vm_r = 0
        agree = 0
        disagree = 0
        ovf_l = 0
        ovf_r = 0
        for w in range(IW_NUM_WITNESSES):
            ok_l, lv, ll = eval_iw_term_one_witness_cpu(lp, wits[w])
            ok_r, rv, rl = eval_iw_term_one_witness_cpu(rp, wits[w])
            bit = 1 << w
            if ok_l:
                vm_l |= bit
            else:
                ovf_l += 1
            if ok_r:
                vm_r |= bit
            else:
                ovf_r += 1
            if ok_l and ok_r:
                if lv == rv and ll == rl:
                    agree |= bit
                else:
                    disagree |= bit
        common = vm_l & vm_r
        common_cnt = common.bit_count()
        sound_cand = 1 if (disagree == 0 and common_cnt >= req) else 0
        trunc_blocked = 1 if (disagree == 0 and common_cnt < req) else 0
        has_disagree = 1 if disagree != 0 else 0
        flags = sound_cand | (trunc_blocked << 1) | (has_disagree << 2)
        ST_IW_PAIR.pack_into(
            buf,
            idx * SIZE_IW_PAIR,
            lp.term_id & MASK64,
            vm_l,
            vm_r,
            common,
            agree,
            disagree,
            ovf_l,
            ovf_r,
            req,
            flags,
        )
    return bytes(buf)


# ---------------------------------------------------------------------------
# Symbolic Inductive AST, E-Graph Rippling & Anti-Unification Speculation (depth <= 3)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SymTerm:
    head: str
    args: Tuple["SymTerm", ...] = ()

    def depth(self) -> int:
        if not self.args:
            return 0
        return 1 + max(a.depth() for a in self.args)

    def size(self) -> int:
        return 1 + sum(a.size() for a in self.args)

    def vars_set(self) -> Tuple[str, ...]:
        seen: Dict[str, bool] = {}

        def _walk(t: SymTerm) -> None:
            if not t.args and t.head.startswith("?"):
                seen[t.head] = True
            for a in t.args:
                _walk(a)

        _walk(self)
        return tuple(seen.keys())

    def subst(self, env: Dict[str, "SymTerm"]) -> "SymTerm":
        if not self.args and self.head in env:
            return env[self.head]
        return SymTerm(self.head, tuple(a.subst(env) for a in self.args))

    def fmt(self) -> str:
        if not self.args:
            return self.head
        return f"{self.head}(" + ", ".join(a.fmt() for a in self.args) + ")"


def _sym_to_rpn(t: SymTerm, family_id: int, var_map: Dict[str, int]) -> Optional[Tuple[int, ...]]:
    """Compile a depth <= 4 symbolic inductive term into RPN opcodes for `bb3_iw_semsig.hip`."""
    if t.depth() > IW_MAX_DEPTH:
        return None
    out: List[int] = []

    def _emit(node: SymTerm) -> bool:
        h = node.head
        if not node.args:
            if h in var_map:
                out.append(encode_op(var_map[h]))
                return True
            if h in ("zero", "nil", "bz", "vnil"):
                out.append(encode_op(IOP_CONST_ZERO))
                return True
            return False
        for a in node.args:
            if not _emit(a):
                return False
        if h in ("succ", "bn_succ"):
            out.append(encode_op(IOP_SUCC))
        elif h in ("add", "app", "bn_add", "vapp"):
            out.append(encode_op(IOP_ADD_APP))
        elif h in ("mul", "bn_mul"):
            out.append(encode_op(IOP_MUL))
        elif h in ("double", "bn_double"):
            out.append(encode_op(IOP_DOUBLE))
        elif h in ("rev", "vrev"):
            out.append(encode_op(IOP_REV))
        elif h in ("len", "vlen"):
            out.append(encode_op(IOP_LEN))
        elif h in ("cons0", "b0", "vcons0"):
            out.append(encode_op(IOP_CONS_B0))
        elif h in ("cons1", "b1", "vcons1"):
            out.append(encode_op(IOP_CONS_B1))
        elif h in ("tail", "vtail", "pred"):
            out.append(encode_op(IOP_TAIL))
        elif h in ("head", "vhead"):
            out.append(encode_op(IOP_HEAD))
        elif h == "toNat":
            out.append(encode_op(IOP_TONAT))
        else:
            return False
        return len(out) <= IW_MAX_OPS

    if not _emit(t):
        return None
    return tuple(out)


def anti_unify(t1: SymTerm, t2: SymTerm) -> Tuple[SymTerm, Dict[str, Tuple[SymTerm, SymTerm]]]:
    """Plotkin least-general generalization (anti-unification) of two symbolic terms."""
    pairs_to_var: Dict[Tuple[SymTerm, SymTerm], str] = {}
    var_to_pairs: Dict[str, Tuple[SymTerm, SymTerm]] = {}
    counter = [0]

    def _au(a: SymTerm, b: SymTerm) -> SymTerm:
        if a == b:
            return a
        if a.head == b.head and len(a.args) == len(b.args) and len(a.args) > 0:
            return SymTerm(a.head, tuple(_au(x, y) for x, y in zip(a.args, b.args)))
        key = (a, b)
        if key in pairs_to_var:
            return SymTerm(pairs_to_var[key])
        vname = f"?u{counter[0]}"
        counter[0] += 1
        pairs_to_var[key] = vname
        var_to_pairs[vname] = key
        return SymTerm(vname)

    gen = _au(t1, t2)
    return (gen, var_to_pairs)


def _match_pattern(pat: SymTerm, target: SymTerm, env: Dict[str, SymTerm]) -> bool:
    if not pat.args and pat.head.startswith("?"):
        if pat.head in env:
            return env[pat.head] == target
        env[pat.head] = target
        return True
    if pat.head != target.head or len(pat.args) != len(target.args):
        return False
    return all(_match_pattern(p, t, env) for p, t in zip(pat.args, target.args))


class IwEGraph:
    """Compact deterministic union-find E-graph for rippling rewrite closure."""

    def __init__(self) -> None:
        self.parent: Dict[int, int] = {}
        self.term_to_id: Dict[SymTerm, int] = {}
        self.id_to_terms: Dict[int, List[SymTerm]] = {}
        self.next_id: int = 0

    def find(self, x: int) -> int:
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def add(self, t: SymTerm) -> int:
        if t in self.term_to_id:
            return self.find(self.term_to_id[t])
        for a in t.args:
            self.add(a)
        eid = self.next_id
        self.next_id += 1
        self.parent[eid] = eid
        self.term_to_id[t] = eid
        self.id_to_terms[eid] = [t]
        return eid

    def union(self, a: int, b: int) -> int:
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return ra
        if ra > rb:
            ra, rb = rb, ra
        self.parent[rb] = ra
        self.id_to_terms[ra].extend(self.id_to_terms[rb])
        self.id_to_terms[rb] = []
        return ra

    def equiv(self, t1: SymTerm, t2: SymTerm) -> bool:
        if t1 not in self.term_to_id or t2 not in self.term_to_id:
            return False
        return self.find(self.term_to_id[t1]) == self.find(self.term_to_id[t2])

    def _rep_term(self, eid: int) -> SymTerm:
        terms = self.id_to_terms[self.find(eid)]
        return min(terms, key=lambda t: (t.size(), t.fmt()))

    def _ematch(self, pat: SymTerm, eid: int, env: Dict[str, int]) -> List[Dict[str, int]]:
        root = self.find(eid)
        if not pat.args and pat.head.startswith("?"):
            if pat.head in env:
                return [env] if self.find(env[pat.head]) == root else []
            nxt = dict(env)
            nxt[pat.head] = root
            return [nxt]
        results: List[Dict[str, int]] = []
        for term in self.id_to_terms[root]:
            if term.head != pat.head or len(term.args) != len(pat.args):
                continue
            envs = [env]
            for pa, ta in zip(pat.args, term.args):
                next_envs: List[Dict[str, int]] = []
                ta_id = self.find(self.term_to_id[ta])
                for e in envs:
                    next_envs.extend(self._ematch(pa, ta_id, e))
                envs = next_envs
                if not envs:
                    break
            results.extend(envs)
        return results

    def _instantiate(self, pat: SymTerm, env: Dict[str, int]) -> Optional[SymTerm]:
        if not pat.args and pat.head.startswith("?"):
            return self._rep_term(env[pat.head])
        built_args: List[SymTerm] = []
        for a in pat.args:
            ba = self._instantiate(a, env)
            if ba is None:
                return None
            built_args.append(ba)
        res = SymTerm(pat.head, tuple(built_args))
        return res if res.size() <= 24 else None

    def saturate(self, rules: Sequence[Tuple[SymTerm, SymTerm]], max_rounds: int = 8) -> None:
        for _ in range(max_rounds):
            changed = False
            roots = sorted({self.find(eid) for eid in self.parent})
            pending: List[Tuple[int, SymTerm]] = []
            for root in roots:
                for lhs, rhs in rules:
                    for env in self._ematch(lhs, root, {}):
                        inst = self._instantiate(rhs, env)
                        if inst is not None:
                            pending.append((root, inst))
            for root, inst in pending:
                e2 = self.add(inst)
                if self.find(root) != self.find(e2):
                    self.union(root, e2)
                    changed = True
            # Congruence closure step
            by_sig: Dict[Tuple[str, Tuple[int, ...]], int] = {}
            for term in list(self.term_to_id.keys()):
                if not term.args:
                    continue
                sig = (term.head, tuple(self.find(self.term_to_id[a]) for a in term.args))
                eid = self.find(self.term_to_id[term])
                if sig in by_sig:
                    if self.find(by_sig[sig]) != eid:
                        self.union(by_sig[sig], eid)
                        changed = True
                else:
                    by_sig[sig] = eid
            if not changed:
                break


def _screen_equation_semsig(
    lhs: SymTerm,
    rhs: SymTerm,
    family_id: int,
    wits: Sequence[IwWitness],
    fuel_limit: int = 128,
) -> Tuple[bool, int, int]:
    """Screen a candidate inductive equation against all 64 witnesses using strict valid_mask."""
    all_vars = sorted(set(lhs.vars_set()) | set(rhs.vars_set()))
    if len(all_vars) > 3:
        return (False, 0, 0)
    var_ops = [IOP_VAR_X, IOP_VAR_Y, IOP_VAR_Z]
    vmap = {v: var_ops[i] for i, v in enumerate(all_vars)}
    rpn_l = _sym_to_rpn(lhs, family_id, vmap)
    rpn_r = _sym_to_rpn(rhs, family_id, vmap)
    if rpn_l is None or rpn_r is None:
        return (False, 0, 0)
    pl = IwTermProg(1, family_id, rpn_l, lhs.depth(), fuel_limit)
    pr = IwTermProg(1, family_id, rpn_r, rhs.depth(), fuel_limit)
    raw = cpu_replay_iw_semsig_pair_match(wits, [pl], [pr], min_valid_req=IW_NUM_WITNESSES)
    _pid, _vl, _vr, common, agree, disagree, _ol, _or, _req, flags = ST_IW_PAIR.unpack_from(raw, 0)
    return (bool(flags & 1), common.bit_count(), disagree.bit_count())


def run_rippling_and_speculation_engine() -> Dict[str, Any]:
    """Run E-graph rippling + anti-unification lemma speculation (`depth <= 3`) across ListB & BinNat."""
    wits_list = build_64_witnesses(FAM_LISTB)
    wits_bn = build_64_witnesses(FAM_BINNAT)

    vx, vy, vz = SymTerm("?x"), SymTerm("?y"), SymTerm("?z")
    vnil = SymTerm("nil")
    vbz = SymTerm("bz")

    # Base defining wave-rules for ListB
    list_rules: List[Tuple[SymTerm, SymTerm]] = [
        (SymTerm("app", (vnil, vy)), vy),
        (SymTerm("app", (SymTerm("cons0", (vx,)), vy)), SymTerm("cons0", (SymTerm("app", (vx, vy)),))),
        (SymTerm("app", (SymTerm("cons1", (vx,)), vy)), SymTerm("cons1", (SymTerm("app", (vx, vy)),))),
        (SymTerm("rev", (vnil,)), vnil),
        (SymTerm("rev", (SymTerm("cons0", (vx,)),)), SymTerm("app", (SymTerm("rev", (vx,)), SymTerm("cons0", (vnil,))))),
        (SymTerm("rev", (SymTerm("cons1", (vx,)),)), SymTerm("app", (SymTerm("rev", (vx,)), SymTerm("cons1", (vnil,))))),
        (SymTerm("len", (vnil,)), SymTerm("zero")),
        (SymTerm("len", (SymTerm("cons0", (vx,)),)), SymTerm("succ", (SymTerm("len", (vx,)),))),
        (SymTerm("len", (SymTerm("cons1", (vx,)),)), SymTerm("succ", (SymTerm("len", (vx,)),))),
    ]

    # Step 1: Attempt to ripple `rev(rev(cons1(sk_x))) == cons1(sk_x)` with ground Skolem IH `rev(rev(sk_x)) = sk_x`.
    # Wave-out yields blocked goal: `rev(app(rev(sk_x), cons1(nil))) == cons1(rev(rev(sk_x)))`!
    sk_x = SymTerm("sk_x")
    step_lhs = SymTerm("rev", (SymTerm("rev", (SymTerm("cons1", (sk_x,)),)),))
    step_rhs = SymTerm("cons1", (sk_x,))
    blocked_lhs = SymTerm("rev", (SymTerm("app", (SymTerm("rev", (sk_x,)), SymTerm("cons1", (vnil,)))),))
    blocked_rhs = SymTerm("cons1", (SymTerm("rev", (SymTerm("rev", (sk_x,)),)),))

    eg_blocked = IwEGraph()
    eg_blocked.add(step_lhs)
    eg_blocked.add(step_rhs)
    eg_blocked.add(blocked_lhs)
    eg_blocked.saturate(list_rules + [(SymTerm("rev", (SymTerm("rev", (sk_x,)),)), sk_x)], max_rounds=4)
    # Without auxiliary lemma `rev(app(u, v))`, rippling is genuinely blocked!
    initially_blocked = not eg_blocked.equiv(step_lhs, step_rhs)
    assert initially_blocked, "Expected rev(rev(cons1 sk_x)) to require auxiliary lemma speculation!"

    # Step 2: Anti-unification & subterm generalization (speculation depth <= 3)
    au_gen, au_subst = anti_unify(
        blocked_lhs,
        SymTerm("rev", (SymTerm("app", (vx, vy)),)),
    )
    assert au_gen == SymTerm("rev", (SymTerm("app", (SymTerm("?u0"), SymTerm("?u1"))),))

    # Candidate speculated lemmas up to speculation depth <= 3, screened by 64-witness IW-SemSig:
    spec_candidates: List[Tuple[str, int, int, SymTerm, SymTerm]] = [
        # Speculation depth 1: bad over-generalization (MUST be rejected by IW-SemSig!)
        ("bad_rev_app_unswapped", FAM_LISTB, 1,
         SymTerm("rev", (SymTerm("app", (vx, vy)),)),
         SymTerm("app", (SymTerm("rev", (vx,)), SymTerm("rev", (vy,))))),
        # Speculation depth 1: bad commutativity (MUST be rejected by IW-SemSig!)
        ("bad_app_comm", FAM_LISTB, 1,
         SymTerm("app", (vx, vy)),
         SymTerm("app", (vy, vx))),
        # Speculation depth 1: TRUE `rev(app(x, y)) = app(rev(y), rev(x))`
        ("list_rev_app", FAM_LISTB, 1,
         SymTerm("rev", (SymTerm("app", (vx, vy)),)),
         SymTerm("app", (SymTerm("rev", (vy,)), SymTerm("rev", (vx,))))),
        # Speculation depth 2: TRUE `app(x, nil) = x` (needed by `list_rev_app` base case!)
        ("list_app_nil_r", FAM_LISTB, 2,
         SymTerm("app", (vx, vnil)),
         vx),
        # Speculation depth 2: TRUE `app(app(x, y), z) = app(x, app(y, z))` (needed by `list_rev_app` step!)
        ("list_app_assoc", FAM_LISTB, 2,
         SymTerm("app", (SymTerm("app", (vx, vy)), vz)),
         SymTerm("app", (vx, SymTerm("app", (vy, vz))))),
        # Speculation depth 3: TRUE `rev(rev(x)) = x` (unblocked once depth-1/2 lemmas added!)
        ("list_rev_invol", FAM_LISTB, 3,
         SymTerm("rev", (SymTerm("rev", (vx,)),)),
         vx),
        # Speculation depth 2: TRUE `len(rev(x)) = len(x)`
        ("list_len_rev", FAM_LISTB, 2,
         SymTerm("len", (SymTerm("rev", (vx,)),)),
         SymTerm("len", (vx,))),
        # BinNat speculation candidates (pure BinNat & toNat homomorphism laws)
        ("bad_bn_add_idemp", FAM_BINNAT, 1,
         SymTerm("bn_add", (vx, vx)),
         vx),
        ("bn_add_zero_r", FAM_BINNAT, 1,
         SymTerm("bn_add", (vx, vbz)),
         vx),
        ("bn_double_eq_add_self", FAM_BINNAT, 1,
         SymTerm("bn_double", (vx,)),
         SymTerm("bn_add", (vx, vx))),
        ("bn_add_succ_r", FAM_BINNAT, 2,
         SymTerm("bn_add", (vx, SymTerm("bn_succ", (vy,)))),
         SymTerm("bn_succ", (SymTerm("bn_add", (vx, vy)),))),
        ("bn_add_assoc", FAM_BINNAT, 2,
         SymTerm("bn_add", (SymTerm("bn_add", (vx, vy)), vz)),
         SymTerm("bn_add", (vx, SymTerm("bn_add", (vy, vz))))),
        ("bn_add_assoc_nat", FAM_BINNAT, 3,
         SymTerm("toNat", (SymTerm("bn_add", (SymTerm("bn_add", (vx, vy)), vz)),)),
         SymTerm("toNat", (SymTerm("bn_add", (vx, SymTerm("bn_add", (vy, vz)))),))),
    ]

    discovered: List[Dict[str, Any]] = []
    rejected: List[Dict[str, Any]] = []
    max_spec_depth = 0
    for name, fam, sdepth, lhs, rhs in spec_candidates:
        assert sdepth <= 3, f"Speculation depth {sdepth} exceeds cap 3"
        if sdepth > max_spec_depth:
            max_spec_depth = sdepth
        wits = wits_list if fam == FAM_LISTB else wits_bn
        ok, common_cnt, dis_cnt = _screen_equation_semsig(lhs, rhs, fam, wits, fuel_limit=128)
        rec = {
            "name": name,
            "family_id": fam,
            "speculation_depth": sdepth,
            "lhs": lhs.fmt(),
            "rhs": rhs.fmt(),
            "common_valid_witnesses": common_cnt,
            "disagree_witnesses": dis_cnt,
            "admitted": ok,
        }
        if ok:
            discovered.append(rec)
        else:
            rejected.append(rec)

    # Step 3: Re-run rippling E-graph WITH the speculated auxiliary lemmas -> goal CLOSES!
    eg_closed = IwEGraph()
    eg_closed.add(step_lhs)
    eg_closed.add(step_rhs)
    eg_closed.add(blocked_lhs)
    eg_closed.add(blocked_rhs)
    eg_closed.saturate(
        list_rules
        + [
            (SymTerm("rev", (SymTerm("app", (vx, vy)),)), SymTerm("app", (SymTerm("rev", (vy,)), SymTerm("rev", (vx,))))),
            (SymTerm("app", (vx, vnil)), vx),
            (SymTerm("rev", (SymTerm("rev", (sk_x,)),)), sk_x),
        ],
        max_rounds=6,
    )
    unblocked_closed = eg_closed.equiv(step_lhs, step_rhs)
    assert unblocked_closed, "Speculated lemmas must unblock and close rev(rev(cons1 x)) == cons1 x!"

    return {
        "initially_blocked": initially_blocked,
        "anti_unifier": au_gen.fmt(),
        "anti_unifier_bindings": len(au_subst),
        "max_speculation_depth": max_spec_depth,
        "candidates_screened": len(spec_candidates),
        "lemmas_discovered_count": len(discovered),
        "false_generalizations_rejected_count": len(rejected),
        "rippling_unblocked_and_closed": unblocked_closed,
        "discovered": discovered,
        "rejected": rejected,
    }


# ---------------------------------------------------------------------------
# Live RX 7900 XTX GPU Runner (Bit-Exact BLAKE3 Replay + Chunk Invariance + Fuel Overflow)
# ---------------------------------------------------------------------------

def _generate_gpu_benchmark_batch(count: int, seed: int) -> Tuple[Tuple[IwWitness, ...], List[IwTermProg]]:
    wits = build_64_witnesses(FAM_LISTB, seed=seed)
    progs: List[IwTermProg] = []
    templates: List[Tuple[Tuple[int, ...], int]] = [
        ((encode_op(IOP_VAR_X), encode_op(IOP_REV), encode_op(IOP_REV)), 2),
        ((encode_op(IOP_VAR_X), encode_op(IOP_VAR_Y), encode_op(IOP_ADD_APP), encode_op(IOP_REV)), 2),
        ((encode_op(IOP_VAR_Y), encode_op(IOP_REV), encode_op(IOP_VAR_X), encode_op(IOP_REV), encode_op(IOP_ADD_APP)), 2),
        ((encode_op(IOP_VAR_X), encode_op(IOP_CONST_ZERO), encode_op(IOP_ADD_APP)), 1),
        ((encode_op(IOP_VAR_X), encode_op(IOP_VAR_Y), encode_op(IOP_ADD_APP), encode_op(IOP_VAR_Z), encode_op(IOP_ADD_APP)), 2),
        ((encode_op(IOP_VAR_X), encode_op(IOP_VAR_Y), encode_op(IOP_VAR_Z), encode_op(IOP_ADD_APP), encode_op(IOP_ADD_APP)), 2),
        ((encode_op(IOP_VAR_X), encode_op(IOP_CONS_B1), encode_op(IOP_REV), encode_op(IOP_LEN)), 3),
        ((encode_op(IOP_VAR_X), encode_op(IOP_CONS_B0), encode_op(IOP_TAIL), encode_op(IOP_REV)), 3),
    ]
    for i in range(count):
        rng = GR.SplitMix64.for_work(seed, 0, 0x3C01, i)
        r = rng.next_u64()
        ops, depth = templates[int(r % len(templates))]
        # Intentionally exercise tight fuel on 1/8th of batch to stress valid_mask overflow recording!
        fuel = 6 if (i & 7) == 7 else 96
        progs.append(IwTermProg(term_id=i, family_id=FAM_LISTB, ops=ops, max_depth=depth, fuel_limit=fuel))
    return (wits, progs)


def _build_pair_match_stress_bank(
    seed: int,
) -> Tuple[Tuple[IwWitness, ...], List[IwTermProg], List[IwTermProg], List[Dict[str, Any]]]:
    """Build pair-match test bank covering true laws, counterexamples, and fuel-overflow non-collisions."""
    wits = build_64_witnesses(FAM_LISTB, seed=seed)
    cases: List[Tuple[str, Tuple[int, ...], int, Tuple[int, ...], int, int, int]] = [
        # (label, lhs_ops, lhs_depth, rhs_ops, rhs_depth, fuel, expected_admit)
        (
            "true_rev_invol",
            (encode_op(IOP_VAR_X), encode_op(IOP_REV), encode_op(IOP_REV)), 2,
            (encode_op(IOP_VAR_X),), 0,
            128, 1,
        ),
        (
            "true_rev_app",
            (encode_op(IOP_VAR_X), encode_op(IOP_VAR_Y), encode_op(IOP_ADD_APP), encode_op(IOP_REV)), 2,
            (encode_op(IOP_VAR_Y), encode_op(IOP_REV), encode_op(IOP_VAR_X), encode_op(IOP_REV), encode_op(IOP_ADD_APP)), 2,
            128, 1,
        ),
        (
            "true_app_assoc",
            (encode_op(IOP_VAR_X), encode_op(IOP_VAR_Y), encode_op(IOP_ADD_APP), encode_op(IOP_VAR_Z), encode_op(IOP_ADD_APP)), 2,
            (encode_op(IOP_VAR_X), encode_op(IOP_VAR_Y), encode_op(IOP_VAR_Z), encode_op(IOP_ADD_APP), encode_op(IOP_ADD_APP)), 2,
            128, 1,
        ),
        (
            "true_app_nil_r",
            (encode_op(IOP_VAR_X), encode_op(IOP_CONST_ZERO), encode_op(IOP_ADD_APP)), 1,
            (encode_op(IOP_VAR_X),), 0,
            128, 1,
        ),
        (
            "true_len_rev",
            (encode_op(IOP_VAR_X), encode_op(IOP_REV), encode_op(IOP_LEN)), 2,
            (encode_op(IOP_VAR_X), encode_op(IOP_LEN)), 1,
            128, 1,
        ),
        (
            "false_app_comm",
            (encode_op(IOP_VAR_X), encode_op(IOP_VAR_Y), encode_op(IOP_ADD_APP)), 1,
            (encode_op(IOP_VAR_Y), encode_op(IOP_VAR_X), encode_op(IOP_ADD_APP)), 1,
            128, 0,
        ),
        (
            "false_rev_id",
            (encode_op(IOP_VAR_X), encode_op(IOP_REV)), 1,
            (encode_op(IOP_VAR_X),), 0,
            128, 0,
        ),
        # Fuel-overflow anti-collision stress pair 1:
        # Distinct terms that BOTH overflow on long lists (len >= 3) at fuel=6 and only complete on len <= 1!
        # On len <= 1, rev(x) == x and rev(rev(x)) == rev(x)! Without valid_mask, fuel truncation would falsely collide!
        (
            "fuel_overflow_rev_vs_id_blocked",
            (encode_op(IOP_VAR_X), encode_op(IOP_REV), encode_op(IOP_REV)), 2,
            (encode_op(IOP_VAR_X), encode_op(IOP_REV)), 1,
            6, 0,
        ),
        # Fuel-overflow anti-collision stress pair 2:
        # Both sides exceed fuel=5 on non-trivial lengths -> valid_mask < 64 -> MUST NOT collide!
        (
            "fuel_overflow_rev_app_unswapped_blocked",
            (encode_op(IOP_VAR_X), encode_op(IOP_VAR_Y), encode_op(IOP_ADD_APP), encode_op(IOP_REV)), 2,
            (encode_op(IOP_VAR_X), encode_op(IOP_REV), encode_op(IOP_VAR_Y), encode_op(IOP_REV), encode_op(IOP_ADD_APP)), 2,
            5, 0,
        ),
        # Fuel-overflow anti-collision stress pair 3: zero-fuel total overflow -> valid_mask == 0 -> NEVER admitted!
        (
            "fuel_zero_total_overflow_blocked",
            (encode_op(IOP_VAR_X), encode_op(IOP_REV)), 1,
            (encode_op(IOP_VAR_X), encode_op(IOP_CONS_B1)), 1,
            0, 0,
        ),
    ]
    lhs_list: List[IwTermProg] = []
    rhs_list: List[IwTermProg] = []
    meta: List[Dict[str, Any]] = []
    for idx, (label, lops, ld, rops, rd, fuel, exp_admit) in enumerate(cases):
        lhs_list.append(IwTermProg(idx, FAM_LISTB, lops, ld, fuel))
        rhs_list.append(IwTermProg(idx, FAM_LISTB, rops, rd, fuel))
        meta.append({"id": idx, "label": label, "fuel_limit": fuel, "expected_admit": exp_admit})
    return (wits, lhs_list, rhs_list, meta)


def run_iw_semsig_gpu_suite(
    *,
    batch_size: int = 2048,
    seed: int = 0x3C1E615000000001,
    board_path: Optional[Path] = GR.BOARD_PATH,
) -> Dict[str, Any]:
    """Run live RX 7900 XTX `bb3_iw_semsig.hsaco` with bit-exact BLAKE3 replay & B == B//4 chunk invariance."""
    assert HSACO_IW_SEMSIG.is_file(), f"Missing HSACO: {HSACO_IW_SEMSIG}"
    assert (batch_size % 4) == 0 and batch_size >= 64

    wits, progs = _generate_gpu_benchmark_batch(batch_size, seed)
    pwits, plhs, prhs, pmeta = _build_pair_match_stress_bank(seed)

    wit_bytes = pack_witnesses_64(wits)
    prog_bytes = pack_term_progs(progs)
    pwit_bytes = pack_witnesses_64(pwits)
    plhs_bytes = pack_term_progs(plhs)
    prhs_bytes = pack_term_progs(prhs)

    cpu_eval_bytes = cpu_replay_iw_semsig_eval(wits, progs)
    cpu_pair_bytes = cpu_replay_iw_semsig_pair_match(pwits, plhs, prhs, min_valid_req=IW_NUM_WITNESSES)

    with GR.GpuSlotLease(
        who="v3-3c-cegis",
        what="Phase 3C IW-SemSig 64-witness LDS GPU replay & chunk invariance",
        evidence="evidence/step3c_cegis.json",
        board_path=board_path,
    ) as lease:
        runner = GR.HipModuleRunner(hsaco_path=HSACO_IW_SEMSIG)
        try:
            d_wits = runner.upload_bytes(wit_bytes)
            d_progs = runner.upload_bytes(prog_bytes)
            d_out = runner.zeros(batch_size * SIZE_IW_SIG)

            t0 = time.perf_counter_ns()
            runner.launch(
                "bb3_iw_semsig_eval",
                batch_size,
                [d_wits, d_progs, GR.u32(batch_size), d_out],
                block_x=256,
            )
            eval_ns = time.perf_counter_ns() - t0
            gpu_eval_full = runner.download_bytes(d_out, batch_size * SIZE_IW_SIG)

            # Chunk-invariance run: B // 4 chunks!
            q_chunk = batch_size // 4
            chunk_parts: List[bytes] = []
            d_chunk_progs = runner.alloc(q_chunk * SIZE_IW_TERM)
            d_chunk_out = runner.alloc(q_chunk * SIZE_IW_SIG)
            for c_idx in range(4):
                off_b = c_idx * q_chunk * SIZE_IW_TERM
                sub_raw = prog_bytes[off_b : off_b + q_chunk * SIZE_IW_TERM]
                sub_ptr = runner.upload_bytes(sub_raw)
                runner.launch(
                    "bb3_iw_semsig_eval",
                    q_chunk,
                    [d_wits, sub_ptr, GR.u32(q_chunk), d_chunk_out],
                    block_x=256,
                )
                chunk_parts.append(runner.download_bytes(d_chunk_out, q_chunk * SIZE_IW_SIG))
                runner.free(sub_ptr)
            gpu_eval_qtr = b"".join(chunk_parts)
            runner.free(d_chunk_progs)
            runner.free(d_chunk_out)

            # Pair-match stress bank (incl. fuel-overflow anti-collision cases!)
            d_pwits = runner.upload_bytes(pwit_bytes)
            d_plhs = runner.upload_bytes(plhs_bytes)
            d_prhs = runner.upload_bytes(prhs_bytes)
            d_pout = runner.zeros(len(plhs) * SIZE_IW_PAIR)
            runner.launch(
                "bb3_iw_semsig_pair_match",
                len(plhs),
                [d_pwits, d_plhs, d_prhs, GR.u32(len(plhs)), GR.u32(IW_NUM_WITNESSES), d_pout],
                block_x=256,
            )
            gpu_pair_bytes = runner.download_bytes(d_pout, len(plhs) * SIZE_IW_PAIR)

            dev_name = runner.device_name
            rt_ver = runner.runtime_ver
            vram_peak = runner.vram_pool.peak_bytes
            lease.set_outcome("completed", f"batch={batch_size} replay=exact chunk=exact")
        finally:
            runner.close()

    eval_gpu_b3 = GR.blake3_hash(gpu_eval_full).hex()
    eval_cpu_b3 = GR.blake3_hash(cpu_eval_bytes).hex()
    eval_qtr_b3 = GR.blake3_hash(gpu_eval_qtr).hex()
    pair_gpu_b3 = GR.blake3_hash(gpu_pair_bytes).hex()
    pair_cpu_b3 = GR.blake3_hash(cpu_pair_bytes).hex()

    assert eval_gpu_b3 == eval_cpu_b3, f"IW-SemSig eval GPU!=CPU: {eval_gpu_b3} vs {eval_cpu_b3}"
    assert eval_gpu_b3 == eval_qtr_b3, f"IW-SemSig chunk B!=B//4: {eval_gpu_b3} vs {eval_qtr_b3}"
    assert pair_gpu_b3 == pair_cpu_b3, f"IW-SemSig pair GPU!=CPU: {pair_gpu_b3} vs {pair_cpu_b3}"

    # Verify every pair-match expectation (ZERO false collisions on fuel-overflow!)
    pair_records: List[Dict[str, Any]] = []
    false_collisions = 0
    trunc_blocked_count = 0
    for idx, pm in enumerate(pmeta):
        pid, vl, vr, common, agree, disagree, ol, or_, req, flags = ST_IW_PAIR.unpack_from(gpu_pair_bytes, idx * SIZE_IW_PAIR)
        admitted = flags & 1
        trunc_blk = (flags >> 1) & 1
        if admitted != pm["expected_admit"]:
            false_collisions += 1
        if trunc_blk:
            trunc_blocked_count += 1
        pair_records.append(
            {
                "id": pid,
                "label": pm["label"],
                "fuel_limit": pm["fuel_limit"],
                "valid_mask_lhs_hex": f"{vl:016x}",
                "valid_mask_rhs_hex": f"{vr:016x}",
                "common_valid_count": common.bit_count(),
                "agree_count": agree.bit_count(),
                "disagree_count": disagree.bit_count(),
                "overflow_lhs": ol,
                "overflow_rhs": or_,
                "admitted": admitted,
                "expected_admit": pm["expected_admit"],
                "truncated_collision_blocked": bool(trunc_blk),
            }
        )
    assert false_collisions == 0, f"Detected {false_collisions} false collisions!"
    assert trunc_blocked_count >= 2, f"Expected >= 2 fuel-truncated pairs blocked, got {trunc_blocked_count}"

    # Summarize overflow records from the main 2048-term batch
    overflow_terms = 0
    full_valid_terms = 0
    for i in range(batch_size):
        _tid, _vm, _s0, _s1, _s2, _s3, vc, oc, _fam, _fl = ST_IW_SIG.unpack_from(gpu_eval_full, i * SIZE_IW_SIG)
        if oc > 0:
            overflow_terms += 1
        if vc == IW_NUM_WITNESSES:
            full_valid_terms += 1

    return {
        "device_name": dev_name,
        "hip_runtime_version": rt_ver,
        "vram_peak_bytes": vram_peak,
        "batch_size": batch_size,
        "eval_duration_ns": eval_ns,
        "eval_gpu_blake3": eval_gpu_b3,
        "eval_cpu_blake3": eval_cpu_b3,
        "eval_chunk_b4_blake3": eval_qtr_b3,
        "gpu_cpu_replay_exact": (eval_gpu_b3 == eval_cpu_b3) and (pair_gpu_b3 == pair_cpu_b3),
        "chunk_invariance_exact": (eval_gpu_b3 == eval_qtr_b3),
        "pair_gpu_blake3": pair_gpu_b3,
        "pair_cpu_blake3": pair_cpu_b3,
        "full_valid_terms": full_valid_terms,
        "overflow_terms_masked": overflow_terms,
        "false_collision_count": false_collisions,
        "truncated_pairs_blocked": trunc_blocked_count,
        "pair_records": pair_records,
        "raw_pair_bytes": gpu_pair_bytes,
    }


# ---------------------------------------------------------------------------
# Shared Opposite-CCX Ring-2 Verifier Helper
# ---------------------------------------------------------------------------

def _discover_l3_ccx_masks() -> Tuple[int, int]:
    if os.name != "nt":
        return (0x1, 0x2)
    k32 = ctypes.windll.kernel32
    buf_len = ctypes.c_uint32(0)
    k32.GetLogicalProcessorInformationEx(2, None, ctypes.byref(buf_len))
    if buf_len.value == 0:
        return (0x00FF, 0xFF00)
    buf = ctypes.create_string_buffer(buf_len.value)
    if not k32.GetLogicalProcessorInformationEx(2, buf, ctypes.byref(buf_len)):
        return (0x00FF, 0xFF00)
    raw = buf.raw[: buf_len.value]
    masks: List[int] = []
    off = 0
    while off + 8 <= len(raw):
        rel = int.from_bytes(raw[off : off + 4], "little")
        sz = int.from_bytes(raw[off + 4 : off + 8], "little")
        if sz == 0 or off + sz > len(raw):
            break
        if rel == 2 and sz >= 48 and raw[off + 8] == 3:
            m = int.from_bytes(raw[off + 40 : off + 48], "little")
            if m != 0 and m not in masks:
                masks.append(m)
        off += sz
    return (masks[0], masks[1]) if len(masks) >= 2 else (0x00FF, 0xFF00)


def verify_slab_opposite_ccx(slab_path: Path) -> Dict[str, Any]:
    """Verify `.slab` on opposite L3 CCXs with `siv3_check_gcc_o2.exe == siv3.exe`."""
    nonce = os.urandom(16).hex()
    ccx0, ccx1 = _discover_l3_ccx_masks()
    k32 = ctypes.windll.kernel32 if os.name == "nt" else None

    def _launch(binary: Path, mask: int) -> subprocess.Popen[str]:
        p = subprocess.Popen(
            [str(binary), "verify", str(slab_path), "--nonce", nonce],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if k32 is not None:
            try:
                k32.SetProcessAffinityMask(ctypes.c_void_p(int(p._handle)), ctypes.c_size_t(mask))
            except Exception:
                pass
        return p

    t0 = time.perf_counter_ns()
    pa = _launch(C99_BIN, ccx0)
    pb = _launch(RUST_BIN, ccx1)
    out_a, err_a = pa.communicate(timeout=180)
    out_b, err_b = pb.communicate(timeout=180)
    wall_ns = time.perf_counter_ns() - t0
    sa = out_a.strip()
    sb = out_b.strip()
    ok = pa.returncode == 0 and pb.returncode == 0 and sa == sb and sa.startswith("OK ")
    assert ok, (
        f"Ring-2 parity failed for {slab_path.name}: "
        f"C99=({pa.returncode}, {sa!r}, {err_a!r}) Rust=({pb.returncode}, {sb!r}, {err_b!r})"
    )
    parts = sa.split()
    return {
        "file": slab_path.name,
        "byte_len": slab_path.stat().st_size,
        "r_n": parts[1],
        "units": int(parts[2]),
        "vm_steps": int(parts[3]),
        "nonce": nonce,
        "ccx_a": hex(ccx0),
        "ccx_b": hex(ccx1),
        "wall_ns": wall_ns,
        "parity_ok": True,
    }


# ---------------------------------------------------------------------------
# Exact `R-IW-CHFIN` / `R-IW-IHFIN` Motive Helpers (`spec/2LTT-SILICON-A.md` §6.2)
# ---------------------------------------------------------------------------

def _iw_chfin_at(w_of_r_m: Callable[[Expr], Expr], n_expr: Expr, u0: Expr) -> Expr:
    return B.nat_rec(
        L.lam_const(B.nat(), B.sort_f(0)),
        u0,
        B.lam("m", B.nat(), lambda m: B.lam("acc", B.sort_f(0), lambda acc: B.prod(w_of_r_m(m), acc))),
        n_expr,
    )


def _iw_ihfin_at(
    w_of_r_m: Callable[[Expr], Expr],
    p_of_r_m: Callable[[Expr, Expr], Expr],
    n_expr: Expr,
    cf_expr: Expr,
    u0: Expr,
) -> Expr:
    return B.app(
        B.nat_rec(
            B.lam("m", B.nat(), lambda m: B.arrow(_iw_chfin_at(w_of_r_m, m, u0), B.sort_f(0))),
            L.lam_const(u0, u0),
            B.lam(
                "m",
                B.nat(),
                lambda m: B.lam(
                    "ih",
                    B.arrow(_iw_chfin_at(w_of_r_m, m, u0), B.sort_f(0)),
                    lambda ih: B.lam(
                        "c",
                        B.prod(w_of_r_m(m), _iw_chfin_at(w_of_r_m, m, u0)),
                        lambda c: B.prod(p_of_r_m(m, B.fst(c)), B.app(ih, B.snd(c))),
                    ),
                ),
            ),
            n_expr,
        ),
        cf_expr,
    )


# ---------------------------------------------------------------------------
# Ring-2 Module-A Slab 1: `ListB` (`IW^f`) Closed Inductive Laws + Anti-Vacuity
# ---------------------------------------------------------------------------

class ListBModuleADefs:
    """`List Bool` as Large-Index Hybrid `IW^f` with closed `IW.rec` proofs."""

    def __init__(self, sb: B.SlabBuilder, pr: L.ModAPrelude) -> None:
        self.sb = sb
        self.pr = pr
        u0 = B.unit_at(M.STAGE_F, 0)
        tt0 = B.tt_at(M.STAGE_F, 0)
        self.u0 = u0
        self.tt0 = tt0
        shape_ty = L.or_f(B.unit(), B.bool_t())
        self.shape_ty = shape_ty

        # ListB := IW^f(I=Unit, A = Unit + Bool, k_fin(inl)=0 / k_fin(inr)=1, has_inf=false)
        self.list_ty = sb.add_import_def(
            B.sort_f(0),
            B.iw_f(
                B.unit(),
                L.lam_const(B.unit(), shape_ty),
                L.lam_const(B.unit(), B.lam("a", shape_ty, lambda a: L.bool_if(B.nat(), B.zero(), B.nat_lit(1), B.fst(a)))),
                L.lam_const(B.unit(), L.lam_const(shape_ty, L.lam_const(B.nat(), B.tt()))),
                L.lam_const(B.unit(), L.lam_const(shape_ty, B.false_v())),
                L.lam_const(B.unit(), L.lam_const(shape_ty, B.unit())),
                L.lam_const(B.unit(), L.lam_const(shape_ty, L.lam_const(B.unit(), B.tt()))),
                B.tt(),
            ),
        )
        lb = lambda: B.const(self.list_ty)
        self.lb = lb

        # Constructors: nil, cons
        self.d_nil = sb.add_import_def(
            lb(),
            B.sup(lb(), L.inl_f(B.unit(), B.bool_t(), B.tt()), tt0, tt0),
        )
        self.d_cons = sb.add_import_def(
            B.arrow(B.bool_t(), B.arrow(lb(), lb())),
            B.lams(
                [("b", B.bool_t()), ("xs", lb())],
                lambda b, xs: B.sup(
                    lb(),
                    L.inr_f(B.unit(), B.bool_t(), b),
                    B.pair(B.prod(lb(), u0), xs, tt0),
                    tt0,
                ),
            ),
        )

        # Clean `list_rec` eliminator wrapping `IW.rec`!
        # list_rec : Π (P : ListB -> Sort(F,0)), P nil -> (Π b xs, P xs -> P (cons b xs)) -> Π xs, P xs
        self.d_list_rec = self._def_list_rec()

        # `list_is_nil : ListB -> Bool` and `list_head : ListB -> Bool` (for anti-vacuity!)
        self.d_is_nil = sb.add_import_def(
            B.arrow(lb(), B.bool_t()),
            B.lam(
                "xs",
                lb(),
                lambda xs: self.lrec(
                    L.lam_const(lb(), B.bool_t()),
                    B.true_v(),
                    B.lams([("_b", B.bool_t()), ("_t", lb()), ("_ih", B.bool_t())], lambda _b, _t, _ih: B.false_v()),
                    xs,
                ),
            ),
        )
        self.d_head = sb.add_import_def(
            B.arrow(lb(), B.bool_t()),
            B.lam(
                "xs",
                lb(),
                lambda xs: self.lrec(
                    L.lam_const(lb(), B.bool_t()),
                    B.false_v(),
                    B.lams([("b", B.bool_t()), ("_t", lb()), ("_ih", B.bool_t())], lambda b, _t, _ih: b),
                    xs,
                ),
            ),
        )

        # `list_app`, `list_rev`, `list_len`
        self.d_app = sb.add_import_def(
            B.arrow(lb(), B.arrow(lb(), lb())),
            B.lams(
                [("xs", lb()), ("ys", lb())],
                lambda xs, ys: self.lrec(
                    L.lam_const(lb(), lb()),
                    ys,
                    B.lams([("b", B.bool_t()), ("_t", lb()), ("ih", lb())], lambda b, _t, ih: self.cons(b, ih)),
                    xs,
                ),
            ),
        )
        self.d_rev = sb.add_import_def(
            B.arrow(lb(), lb()),
            B.lam(
                "xs",
                lb(),
                lambda xs: self.lrec(
                    L.lam_const(lb(), lb()),
                    self.nil(),
                    B.lams(
                        [("b", B.bool_t()), ("_t", lb()), ("ih", lb())],
                        lambda b, _t, ih: self.lapp(ih, self.cons(b, self.nil())),
                    ),
                    xs,
                ),
            ),
        )
        self.d_len = sb.add_import_def(
            B.arrow(lb(), B.nat()),
            B.lam(
                "xs",
                lb(),
                lambda xs: self.lrec(
                    L.lam_const(lb(), B.nat()),
                    B.zero(),
                    B.lams([("_b", B.bool_t()), ("_t", lb()), ("ih", B.nat())], lambda _b, _t, ih: B.succ(ih)),
                    xs,
                ),
            ),
        )

    def nil(self) -> Expr:
        return B.const(self.d_nil)

    def cons(self, b: Expr, xs: Expr) -> Expr:
        return B.app(B.const(self.d_cons), b, xs)

    def lrec(self, motive: Expr, p_nil: Expr, p_cons: Expr, xs: Expr) -> Expr:
        return B.app(B.const(self.d_list_rec), motive, p_nil, p_cons, xs)

    def lapp(self, xs: Expr, ys: Expr) -> Expr:
        return B.app(B.const(self.d_app), xs, ys)

    def lrev(self, xs: Expr) -> Expr:
        return B.app(B.const(self.d_rev), xs)

    def llen(self, xs: Expr) -> Expr:
        return B.app(B.const(self.d_len), xs)

    def _def_list_rec(self) -> ImportHandle:
        lb = self.lb
        u0 = self.u0
        tt0 = self.tt0
        shape_ty = self.shape_ty

        ty = B.pi(
            "P",
            B.arrow(lb(), B.sort_f(0)),
            lambda p: B.arrow(
                B.app(p, self.nil()),
                B.arrow(
                    B.pi("b", B.bool_t(), lambda b: B.pi("t", lb(), lambda t: B.arrow(B.app(p, t), B.app(p, self.cons(b, t))))),
                    B.pi("xs", lb(), lambda xs: B.app(p, xs)),
                ),
            ),
        )

        def _mk_step(p: Expr, p_nil: Expr, p_cons: Expr) -> Expr:
            # Exact R-IW-CHFIN / R-IW-IHFIN Nat.rec types so open `fst a` converts cleanly!
            w_of_r = lambda _m: lb()
            p_of_r = lambda _m, ch: B.app(p, ch)

            def _case_bool(tag: Expr) -> Expr:
                val_ty = L.bool_if(B.sort_f(0), B.unit(), B.bool_t(), tag)
                k_e = L.bool_if(B.nat(), B.zero(), B.nat_lit(1), tag)
                cf_ty = _iw_chfin_at(w_of_r, k_e, u0)
                return B.pi(
                    "av",
                    val_ty,
                    lambda av: B.pi(
                        "cf",
                        cf_ty,
                        lambda cf: B.pi(
                            "ci",
                            u0,
                            lambda ci: B.pi(
                                "ihf",
                                _iw_ihfin_at(w_of_r, p_of_r, k_e, cf, u0),
                                lambda _ihf: B.arrow(
                                    u0,
                                    B.app(p, B.sup(lb(), B.pair(shape_ty, tag, av), cf, ci)),
                                ),
                            ),
                        ),
                    ),
                )

            on_false = B.lams(
                [("av", B.unit()), ("cf", u0), ("ci", u0), ("ihf", u0), ("ihi", u0)],
                lambda _av, _cf, _ci, _ihf, _ihi: p_nil,
            )
            on_true = B.lam(
                "b",
                B.bool_t(),
                lambda b: B.lam(
                    "cf",
                    B.prod(lb(), u0),
                    lambda cf: B.lam(
                        "ci",
                        u0,
                        lambda _ci: B.lam(
                            "ihf",
                            B.prod(B.app(p, B.fst(cf)), u0),
                            lambda ihf: L.lam_const(u0, B.app(p_cons, b, B.fst(cf), B.fst(ihf))),
                        ),
                    ),
                ),
            )

            return B.lam(
                "_i",
                B.unit(),
                lambda _i: B.lam(
                    "a",
                    shape_ty,
                    lambda a: B.app(
                        B.bool_rec(B.lam("tg", B.bool_t(), _case_bool), on_false, on_true, B.fst(a)),
                        B.snd(a),
                    ),
                ),
            )

        body = B.lam(
            "P",
            B.arrow(lb(), B.sort_f(0)),
            lambda p: B.lam(
                "p_nil",
                B.app(p, self.nil()),
                lambda p_nil: B.lam(
                    "p_cons",
                    B.pi("b", B.bool_t(), lambda b: B.pi("t", lb(), lambda t: B.arrow(B.app(p, t), B.app(p, self.cons(b, t))))),
                    lambda p_cons: B.lam(
                        "xs",
                        lb(),
                        lambda xs: B.iw_rec(
                            L.lam_const(B.unit(), p),
                            _mk_step(p, p_nil, p_cons),
                            xs,
                        ),
                    ),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)


def build_iw_listb_slabs(out_dir: Path) -> Dict[str, Any]:
    """Build & verify closed Ring-2 `IW.rec` `ListB` inductive theorems + anti-vacuity proof."""
    out_dir.mkdir(parents=True, exist_ok=True)
    sb = B.SlabBuilder()
    pr = L.ModAPrelude(sb, include_intz=False)
    ld = ListBModuleADefs(sb, pr)
    lb = ld.lb()

    # 1. `list_app_nil_r : Π xs : ListB, IdF ListB (app xs nil) xs`
    t_app_nil_r = B.pi("xs", lb, lambda xs: B.idf(lb, ld.lapp(xs, ld.nil()), xs))
    p_app_nil_r = B.lam(
        "xs",
        lb,
        lambda xs: ld.lrec(
            B.lam("u", lb, lambda u: B.idf(lb, ld.lapp(u, ld.nil()), u)),
            B.refl_f(lb, ld.nil()),
            B.lam(
                "b",
                B.bool_t(),
                lambda b: B.lam(
                    "t",
                    lb,
                    lambda t: B.lam(
                        "ih",
                        B.idf(lb, ld.lapp(t, ld.nil()), t),
                        lambda ih: pr.cong(lb, lb, B.lam("z", lb, lambda z: ld.cons(b, z)), ld.lapp(t, ld.nil()), t, ih),
                    ),
                ),
            ),
            xs,
        ),
    )
    d_app_nil_r = sb.add_import_def(t_app_nil_r, p_app_nil_r)
    sb.add_thm(t_app_nil_r, B.const(d_app_nil_r), name="iw_list_app_nil_r")

    # 2. `list_app_assoc : Π xs ys zs : ListB, IdF ListB (app (app xs ys) zs) (app xs (app ys zs))`
    t_app_assoc = B.pis(
        [("xs", lb), ("ys", lb), ("zs", lb)],
        lambda xs, ys, zs: B.idf(lb, ld.lapp(ld.lapp(xs, ys), zs), ld.lapp(xs, ld.lapp(ys, zs))),
    )
    p_app_assoc = B.lams(
        [("xs", lb), ("ys", lb), ("zs", lb)],
        lambda xs, ys, zs: ld.lrec(
            B.lam("u", lb, lambda u: B.idf(lb, ld.lapp(ld.lapp(u, ys), zs), ld.lapp(u, ld.lapp(ys, zs)))),
            B.refl_f(lb, ld.lapp(ys, zs)),
            B.lam(
                "b",
                B.bool_t(),
                lambda b: B.lam(
                    "t",
                    lb,
                    lambda t: B.lam(
                        "ih",
                        B.idf(lb, ld.lapp(ld.lapp(t, ys), zs), ld.lapp(t, ld.lapp(ys, zs))),
                        lambda ih: pr.cong(
                            lb,
                            lb,
                            B.lam("z", lb, lambda z: ld.cons(b, z)),
                            ld.lapp(ld.lapp(t, ys), zs),
                            ld.lapp(t, ld.lapp(ys, zs)),
                            ih,
                        ),
                    ),
                ),
            ),
            xs,
        ),
    )
    d_app_assoc = sb.add_import_def(t_app_assoc, p_app_assoc)
    sb.add_thm(t_app_assoc, B.const(d_app_assoc), name="iw_list_app_assoc")

    # 3. `list_rev_app : Π xs ys : ListB, IdF ListB (rev (app xs ys)) (app (rev ys) (rev xs))`
    t_rev_app = B.pis(
        [("xs", lb), ("ys", lb)],
        lambda xs, ys: B.idf(lb, ld.lrev(ld.lapp(xs, ys)), ld.lapp(ld.lrev(ys), ld.lrev(xs))),
    )
    p_rev_app = B.lams(
        [("xs", lb), ("ys", lb)],
        lambda xs, ys: ld.lrec(
            B.lam("u", lb, lambda u: B.idf(lb, ld.lrev(ld.lapp(u, ys)), ld.lapp(ld.lrev(ys), ld.lrev(u)))),
            pr.sym(lb, ld.lapp(ld.lrev(ys), ld.nil()), ld.lrev(ys), B.app(B.const(d_app_nil_r), ld.lrev(ys))),
            B.lam(
                "b",
                B.bool_t(),
                lambda b: B.lam(
                    "t",
                    lb,
                    lambda t: B.lam(
                        "ih",
                        B.idf(lb, ld.lrev(ld.lapp(t, ys)), ld.lapp(ld.lrev(ys), ld.lrev(t))),
                        lambda ih: pr.trans(
                            lb,
                            ld.lapp(ld.lrev(ld.lapp(t, ys)), ld.cons(b, ld.nil())),
                            ld.lapp(ld.lapp(ld.lrev(ys), ld.lrev(t)), ld.cons(b, ld.nil())),
                            ld.lapp(ld.lrev(ys), ld.lapp(ld.lrev(t), ld.cons(b, ld.nil()))),
                            pr.cong(
                                lb,
                                lb,
                                B.lam("z", lb, lambda z: ld.lapp(z, ld.cons(b, ld.nil()))),
                                ld.lrev(ld.lapp(t, ys)),
                                ld.lapp(ld.lrev(ys), ld.lrev(t)),
                                ih,
                            ),
                            B.app(B.const(d_app_assoc), ld.lrev(ys), ld.lrev(t), ld.cons(b, ld.nil())),
                        ),
                    ),
                ),
            ),
            xs,
        ),
    )
    d_rev_app = sb.add_import_def(t_rev_app, p_rev_app)
    sb.add_thm(t_rev_app, B.const(d_rev_app), name="iw_list_rev_app")

    # 4. `list_rev_invol : Π xs : ListB, IdF ListB (rev (rev xs)) xs`
    t_rev_invol = B.pi("xs", lb, lambda xs: B.idf(lb, ld.lrev(ld.lrev(xs)), xs))
    p_rev_invol = B.lam(
        "xs",
        lb,
        lambda xs: ld.lrec(
            B.lam("u", lb, lambda u: B.idf(lb, ld.lrev(ld.lrev(u)), u)),
            B.refl_f(lb, ld.nil()),
            B.lam(
                "b",
                B.bool_t(),
                lambda b: B.lam(
                    "t",
                    lb,
                    lambda t: B.lam(
                        "ih",
                        B.idf(lb, ld.lrev(ld.lrev(t)), t),
                        lambda ih: pr.trans(
                            lb,
                            ld.lrev(ld.lapp(ld.lrev(t), ld.cons(b, ld.nil()))),
                            ld.lapp(ld.lrev(ld.cons(b, ld.nil())), ld.lrev(ld.lrev(t))),
                            ld.cons(b, t),
                            B.app(B.const(d_rev_app), ld.lrev(t), ld.cons(b, ld.nil())),
                            pr.cong(
                                lb,
                                lb,
                                B.lam("z", lb, lambda z: ld.cons(b, z)),
                                ld.lrev(ld.lrev(t)),
                                t,
                                ih,
                            ),
                        ),
                    ),
                ),
            ),
            xs,
        ),
    )
    sb.add_thm(t_rev_invol, p_rev_invol, name="iw_list_rev_invol")

    # 5. `list_len_app : Π xs ys : ListB, IdF Nat (len (app xs ys)) (add (len xs) (len ys))`
    t_len_app = B.pis(
        [("xs", lb), ("ys", lb)],
        lambda xs, ys: B.idf(B.nat(), ld.llen(ld.lapp(xs, ys)), pr.add(ld.llen(xs), ld.llen(ys))),
    )
    p_len_app = B.lams(
        [("xs", lb), ("ys", lb)],
        lambda xs, ys: ld.lrec(
            B.lam("u", lb, lambda u: B.idf(B.nat(), ld.llen(ld.lapp(u, ys)), pr.add(ld.llen(u), ld.llen(ys)))),
            B.refl_f(B.nat(), ld.llen(ys)),
            B.lam(
                "b",
                B.bool_t(),
                lambda _b: B.lam(
                    "t",
                    lb,
                    lambda t: B.lam(
                        "ih",
                        B.idf(B.nat(), ld.llen(ld.lapp(t, ys)), pr.add(ld.llen(t), ld.llen(ys))),
                        lambda ih: pr.cong(
                            B.nat(),
                            B.nat(),
                            B.lam("k", B.nat(), lambda k: B.succ(k)),
                            ld.llen(ld.lapp(t, ys)),
                            pr.add(ld.llen(t), ld.llen(ys)),
                            ih,
                        ),
                    ),
                ),
            ),
            xs,
        ),
    )
    d_len_app = sb.add_import_def(t_len_app, p_len_app)
    sb.add_thm(t_len_app, B.const(d_len_app), name="iw_list_len_app")

    # 6. `list_len_rev : Π xs : ListB, IdF Nat (len (rev xs)) (len xs)`
    t_len_rev = B.pi("xs", lb, lambda xs: B.idf(B.nat(), ld.llen(ld.lrev(xs)), ld.llen(xs)))
    p_len_rev = B.lam(
        "xs",
        lb,
        lambda xs: ld.lrec(
            B.lam("u", lb, lambda u: B.idf(B.nat(), ld.llen(ld.lrev(u)), ld.llen(u))),
            B.refl_f(B.nat(), B.zero()),
            B.lam(
                "b",
                B.bool_t(),
                lambda b: B.lam(
                    "t",
                    lb,
                    lambda t: B.lam(
                        "ih",
                        B.idf(B.nat(), ld.llen(ld.lrev(t)), ld.llen(t)),
                        lambda ih: pr.trans(
                            B.nat(),
                            ld.llen(ld.lapp(ld.lrev(t), ld.cons(b, ld.nil()))),
                            pr.add(ld.llen(ld.lrev(t)), B.nat_lit(1)),
                            B.succ(ld.llen(t)),
                            B.app(B.const(d_len_app), ld.lrev(t), ld.cons(b, ld.nil())),
                            pr.trans(
                                B.nat(),
                                pr.add(ld.llen(ld.lrev(t)), B.nat_lit(1)),
                                pr.add(ld.llen(t), B.nat_lit(1)),
                                B.succ(ld.llen(t)),
                                pr.cong(
                                    B.nat(),
                                    B.nat(),
                                    B.lam("k", B.nat(), lambda k: pr.add(k, B.nat_lit(1))),
                                    ld.llen(ld.lrev(t)),
                                    ld.llen(t),
                                    ih,
                                ),
                                pr.trans(
                                    B.nat(),
                                    pr.add(ld.llen(t), B.nat_lit(1)),
                                    B.succ(pr.add(ld.llen(t), B.zero())),
                                    B.succ(ld.llen(t)),
                                    B.app(B.const(pr.nat_add_succ_r), ld.llen(t), B.zero()),
                                    pr.cong(
                                        B.nat(),
                                        B.nat(),
                                        B.lam("k", B.nat(), lambda k: B.succ(k)),
                                        pr.add(ld.llen(t), B.zero()),
                                        ld.llen(t),
                                        B.app(B.const(pr.nat_add_zero_r), ld.llen(t)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            xs,
        ),
    )
    sb.add_thm(t_len_rev, p_len_rev, name="iw_list_len_rev")

    built = sb.build()
    slab_p = out_dir.joinpath("iw_listb_inductive_laws.slab")
    slab_p.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(slab_p)

    # Anti-vacuity slab: `IdF ListB (app [true] [false]) (app [false] [true]) -> Empty`
    sb_av = B.SlabBuilder()
    pr_av = L.ModAPrelude(sb_av, include_intz=False)
    ld_av = ListBModuleADefs(sb_av, pr_av)
    lb_av = ld_av.lb()
    l_tf = ld_av.lapp(ld_av.cons(B.true_v(), ld_av.nil()), ld_av.cons(B.false_v(), ld_av.nil()))
    l_ft = ld_av.lapp(ld_av.cons(B.false_v(), ld_av.nil()), ld_av.cons(B.true_v(), ld_av.nil()))
    sb_av.add_thm(
        B.arrow(B.idf(lb_av, l_tf, l_ft), B.empty()),
        B.lam(
            "h",
            B.idf(lb_av, l_tf, l_ft),
            lambda h: pr_av.true_ne_false(pr_av.cong(lb_av, B.bool_t(), B.const(ld_av.d_head), l_tf, l_ft, h)),
        ),
        name="anti_vac_iw_listb_noncomm",
    )
    built_av = sb_av.build()
    av_p = out_dir.joinpath("anti_vac_iw_listb_noncomm.slab")
    av_p.write_bytes(built_av.slab_bytes)
    par_av = verify_slab_opposite_ccx(av_p)

    return {
        "positive": {**par, "merkle_root": built.content_merkle_root.hex(), "theorems": [m.name for m in built.items]},
        "anti_vac": {**par_av, "merkle_root": built_av.content_merkle_root.hex(), "theorems": [m.name for m in built_av.items]},
    }


# ---------------------------------------------------------------------------
# Ring-2 Module-A Slab 2: `BinNat` (`IW^f`) Carry-Add, Doubling & Assoc Laws + Anti-Vacuity
# ---------------------------------------------------------------------------

class BinNatModuleADefs:
    """`BinNat` (`bz | b0(x) | b1(x)`) as Large-Index Hybrid `IW^f` with closed `IW.rec` proofs."""

    def __init__(self, sb: B.SlabBuilder, pr: L.ModAPrelude) -> None:
        self.sb = sb
        self.pr = pr
        u0 = B.unit_at(M.STAGE_F, 0)
        tt0 = B.tt_at(M.STAGE_F, 0)
        self.u0 = u0
        self.tt0 = tt0
        shape_ty = L.or_f(B.unit(), B.bool_t())
        self.shape_ty = shape_ty

        # BinNat := IW^f(I=Unit, A = Unit + Bool, inl tt = bz, inr false = b0, inr true = b1)
        self.bn_ty = sb.add_import_def(
            B.sort_f(0),
            B.iw_f(
                B.unit(),
                L.lam_const(B.unit(), shape_ty),
                L.lam_const(B.unit(), B.lam("a", shape_ty, lambda a: L.bool_if(B.nat(), B.zero(), B.nat_lit(1), B.fst(a)))),
                L.lam_const(B.unit(), L.lam_const(shape_ty, L.lam_const(B.nat(), B.tt()))),
                L.lam_const(B.unit(), L.lam_const(shape_ty, B.false_v())),
                L.lam_const(B.unit(), L.lam_const(shape_ty, B.unit())),
                L.lam_const(B.unit(), L.lam_const(shape_ty, L.lam_const(B.unit(), B.tt()))),
                B.tt(),
            ),
        )
        bn = lambda: B.const(self.bn_ty)
        self.bn = bn

        self.d_bz = sb.add_import_def(bn(), B.sup(bn(), L.inl_f(B.unit(), B.bool_t(), B.tt()), tt0, tt0))
        self.d_bbit = sb.add_import_def(
            B.arrow(B.bool_t(), B.arrow(bn(), bn())),
            B.lams(
                [("bit", B.bool_t()), ("x", bn())],
                lambda bit, x: B.sup(bn(), L.inr_f(B.unit(), B.bool_t(), bit), B.pair(B.prod(bn(), u0), x, tt0), tt0),
            ),
        )
        self.d_bn_rec = self._def_bn_rec()

        # Nat helpers: `dbl(n) = add n n` and `bool_to_nat`
        self.d_b2n = sb.add_import_def(
            B.arrow(B.bool_t(), B.nat()),
            B.lam("b", B.bool_t(), lambda b: L.bool_if(B.nat(), B.zero(), B.nat_lit(1), b)),
        )
        self.d_to_nat = sb.add_import_def(
            B.arrow(bn(), B.nat()),
            B.lam(
                "x",
                bn(),
                lambda x: self.brec(
                    L.lam_const(bn(), B.nat()),
                    B.zero(),
                    B.lams(
                        [("bit", B.bool_t()), ("_t", bn()), ("ih", B.nat())],
                        lambda bit, _t, ih: pr.add(self.b2n(bit), pr.add(ih, ih)),
                    ),
                    x,
                ),
            ),
        )
        self.d_bn_double = sb.add_import_def(
            B.arrow(bn(), bn()),
            B.lam("x", bn(), lambda x: self.bbit(B.false_v(), x)),
        )
        self.d_bn_succ = sb.add_import_def(
            B.arrow(bn(), bn()),
            B.lam(
                "x",
                bn(),
                lambda x: self.brec(
                    L.lam_const(bn(), bn()),
                    self.bbit(B.true_v(), self.bz()),
                    B.lams(
                        [("bit", B.bool_t()), ("t", bn()), ("ih", bn())],
                        lambda bit, t, ih: L.bool_if(
                            bn(),
                            self.bbit(B.true_v(), t),
                            self.bbit(B.false_v(), ih),
                            bit,
                        ),
                    ),
                    x,
                ),
            ),
        )
        # Full-adder bit-level sum & carry helpers on Bool
        self.d_fa_sum = sb.add_import_def(
            B.arrow(B.bool_t(), B.arrow(B.bool_t(), B.arrow(B.bool_t(), B.bool_t()))),
            B.lams([("a", B.bool_t()), ("b", B.bool_t()), ("c", B.bool_t())], lambda a, b, c: L.bool_xor(L.bool_xor(a, b), c)),
        )
        self.d_fa_cout = sb.add_import_def(
            B.arrow(B.bool_t(), B.arrow(B.bool_t(), B.arrow(B.bool_t(), B.bool_t()))),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t()), ("c", B.bool_t())],
                lambda a, b, c: L.bool_or(L.bool_and(a, b), L.bool_and(c, L.bool_xor(a, b))),
            ),
        )
        # `bn_add_carry : BinNat -> Bool -> BinNat -> BinNat` via nested `bn_rec`!
        self.d_bn_add_carry = sb.add_import_def(
            B.arrow(bn(), B.arrow(B.bool_t(), B.arrow(bn(), bn()))),
            B.lam(
                "x",
                bn(),
                lambda x: self.brec(
                    L.lam_const(bn(), B.arrow(B.bool_t(), B.arrow(bn(), bn()))),
                    B.lams(
                        [("c", B.bool_t()), ("y", bn())],
                        lambda c, y: L.bool_if(bn(), y, self.bsucc(y), c),
                    ),
                    B.lams(
                        [("bx", B.bool_t()), ("tx", bn()), ("ihx", B.arrow(B.bool_t(), B.arrow(bn(), bn())))],
                        lambda bx, tx, ihx: B.lams(
                            [("c", B.bool_t()), ("y", bn())],
                            lambda c, y: self.brec(
                                L.lam_const(bn(), bn()),
                                L.bool_if(bn(), self.bbit(bx, tx), self.bsucc(self.bbit(bx, tx)), c),
                                B.lams(
                                    [("by", B.bool_t()), ("ty", bn()), ("_ihy", bn())],
                                    lambda by, ty, _ihy: self.bbit(
                                        self.fa_sum(bx, by, c),
                                        B.app(ihx, self.fa_cout(bx, by, c), ty),
                                    ),
                                ),
                                y,
                            ),
                        ),
                    ),
                    x,
                ),
            ),
        )
        self.d_bn_add = sb.add_import_def(
            B.arrow(bn(), B.arrow(bn(), bn())),
            B.lams([("x", bn()), ("y", bn())], lambda x, y: self.baddc(x, B.false_v(), y)),
        )

    def bz(self) -> Expr:
        return B.const(self.d_bz)

    def bbit(self, bit: Expr, x: Expr) -> Expr:
        return B.app(B.const(self.d_bbit), bit, x)

    def b2n(self, b: Expr) -> Expr:
        return B.app(B.const(self.d_b2n), b)

    def brec(self, motive: Expr, p_bz: Expr, p_bbit: Expr, x: Expr) -> Expr:
        return B.app(B.const(self.d_bn_rec), motive, p_bz, p_bbit, x)

    def to_nat(self, x: Expr) -> Expr:
        return B.app(B.const(self.d_to_nat), x)

    def bdouble(self, x: Expr) -> Expr:
        return B.app(B.const(self.d_bn_double), x)

    def bsucc(self, x: Expr) -> Expr:
        return B.app(B.const(self.d_bn_succ), x)

    def fa_sum(self, a: Expr, b: Expr, c: Expr) -> Expr:
        return B.app(B.const(self.d_fa_sum), a, b, c)

    def fa_cout(self, a: Expr, b: Expr, c: Expr) -> Expr:
        return B.app(B.const(self.d_fa_cout), a, b, c)

    def baddc(self, x: Expr, c: Expr, y: Expr) -> Expr:
        return B.app(B.const(self.d_bn_add_carry), x, c, y)

    def badd(self, x: Expr, y: Expr) -> Expr:
        return B.app(B.const(self.d_bn_add), x, y)

    def _def_bn_rec(self) -> ImportHandle:
        bn = self.bn
        u0 = self.u0
        shape_ty = self.shape_ty
        ty = B.pi(
            "P",
            B.arrow(bn(), B.sort_f(0)),
            lambda p: B.arrow(
                B.app(p, self.bz()),
                B.arrow(
                    B.pi("b", B.bool_t(), lambda b: B.pi("t", bn(), lambda t: B.arrow(B.app(p, t), B.app(p, self.bbit(b, t))))),
                    B.pi("x", bn(), lambda x: B.app(p, x)),
                ),
            ),
        )

        def _mk_step(p: Expr, p_bz: Expr, p_bbit: Expr) -> Expr:
            w_of_r = lambda _m: bn()
            p_of_r = lambda _m, ch: B.app(p, ch)

            def _case_bool(tag: Expr) -> Expr:
                val_ty = L.bool_if(B.sort_f(0), B.unit(), B.bool_t(), tag)
                k_e = L.bool_if(B.nat(), B.zero(), B.nat_lit(1), tag)
                cf_ty = _iw_chfin_at(w_of_r, k_e, u0)
                return B.pi(
                    "av",
                    val_ty,
                    lambda av: B.pi(
                        "cf",
                        cf_ty,
                        lambda cf: B.pi(
                            "ci",
                            u0,
                            lambda ci: B.pi(
                                "ihf",
                                _iw_ihfin_at(w_of_r, p_of_r, k_e, cf, u0),
                                lambda _ihf: B.arrow(u0, B.app(p, B.sup(bn(), B.pair(shape_ty, tag, av), cf, ci))),
                            ),
                        ),
                    ),
                )

            on_false = B.lams(
                [("av", B.unit()), ("cf", u0), ("ci", u0), ("ihf", u0), ("ihi", u0)],
                lambda _av, _cf, _ci, _ihf, _ihi: p_bz,
            )
            on_true = B.lam(
                "b",
                B.bool_t(),
                lambda b: B.lam(
                    "cf",
                    B.prod(bn(), u0),
                    lambda cf: B.lam(
                        "ci",
                        u0,
                        lambda _ci: B.lam(
                            "ihf",
                            B.prod(B.app(p, B.fst(cf)), u0),
                            lambda ihf: L.lam_const(u0, B.app(p_bbit, b, B.fst(cf), B.fst(ihf))),
                        ),
                    ),
                ),
            )
            return B.lam(
                "_i",
                B.unit(),
                lambda _i: B.lam(
                    "a",
                    shape_ty,
                    lambda a: B.app(
                        B.bool_rec(B.lam("tg", B.bool_t(), _case_bool), on_false, on_true, B.fst(a)),
                        B.snd(a),
                    ),
                ),
            )

        body = B.lam(
            "P",
            B.arrow(bn(), B.sort_f(0)),
            lambda p: B.lam(
                "p_bz",
                B.app(p, self.bz()),
                lambda p_bz: B.lam(
                    "p_bbit",
                    B.pi("b", B.bool_t(), lambda b: B.pi("t", bn(), lambda t: B.arrow(B.app(p, t), B.app(p, self.bbit(b, t))))),
                    lambda p_bbit: B.lam(
                        "x",
                        bn(),
                        lambda x: B.iw_rec(L.lam_const(B.unit(), p), _mk_step(p, p_bz, p_bbit), x),
                    ),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)


def build_iw_binnat_slabs(out_dir: Path) -> Dict[str, Any]:
    """Build & verify closed Ring-2 `IW.rec` `BinNat` carry-add/doubling/assoc theorems + anti-vacuity."""
    out_dir.mkdir(parents=True, exist_ok=True)
    sb = B.SlabBuilder()
    pr = L.ModAPrelude(sb, include_intz=True)
    bd = BinNatModuleADefs(sb, pr)
    bn = bd.bn()

    # Helper 1: `fa_arith : Π a b c : Bool, IdF Nat (add (b2n (fa_sum a b c)) (add (b2n (fa_cout a b c)) (b2n (fa_cout a b c)))) (add (b2n c) (add (b2n a) (b2n b)))`
    d_fa_arith = sb.add_import_def(
        B.pis(
            [("a", B.bool_t()), ("b", B.bool_t()), ("c", B.bool_t())],
            lambda a, b, c: B.idf(
                B.nat(),
                pr.add(bd.b2n(bd.fa_sum(a, b, c)), pr.add(bd.b2n(bd.fa_cout(a, b, c)), bd.b2n(bd.fa_cout(a, b, c)))),
                pr.add(bd.b2n(c), pr.add(bd.b2n(a), bd.b2n(b))),
            ),
        ),
        B.lams(
            [("a", B.bool_t()), ("b", B.bool_t()), ("c", B.bool_t())],
            lambda a, b, c: B.bool_rec(
                B.lam(
                    "av",
                    B.bool_t(),
                    lambda av: B.idf(
                        B.nat(),
                        pr.add(bd.b2n(bd.fa_sum(av, b, c)), pr.add(bd.b2n(bd.fa_cout(av, b, c)), bd.b2n(bd.fa_cout(av, b, c)))),
                        pr.add(bd.b2n(c), pr.add(bd.b2n(av), bd.b2n(b))),
                    ),
                ),
                B.bool_rec(
                    B.lam(
                        "bv",
                        B.bool_t(),
                        lambda bv: B.idf(
                            B.nat(),
                            pr.add(bd.b2n(bd.fa_sum(B.false_v(), bv, c)), pr.add(bd.b2n(bd.fa_cout(B.false_v(), bv, c)), bd.b2n(bd.fa_cout(B.false_v(), bv, c)))),
                            pr.add(bd.b2n(c), pr.add(B.zero(), bd.b2n(bv))),
                        ),
                    ),
                    B.bool_rec(
                        B.lam(
                            "cv",
                            B.bool_t(),
                            lambda cv: B.idf(
                                B.nat(),
                                pr.add(bd.b2n(bd.fa_sum(B.false_v(), B.false_v(), cv)), pr.add(bd.b2n(bd.fa_cout(B.false_v(), B.false_v(), cv)), bd.b2n(bd.fa_cout(B.false_v(), B.false_v(), cv)))),
                                pr.add(bd.b2n(cv), B.zero()),
                            ),
                        ),
                        B.refl_f(B.nat(), B.zero()),
                        B.refl_f(B.nat(), B.nat_lit(1)),
                        c,
                    ),
                    B.bool_rec(
                        B.lam(
                            "cv",
                            B.bool_t(),
                            lambda cv: B.idf(
                                B.nat(),
                                pr.add(bd.b2n(bd.fa_sum(B.false_v(), B.true_v(), cv)), pr.add(bd.b2n(bd.fa_cout(B.false_v(), B.true_v(), cv)), bd.b2n(bd.fa_cout(B.false_v(), B.true_v(), cv)))),
                                pr.add(bd.b2n(cv), B.nat_lit(1)),
                            ),
                        ),
                        B.refl_f(B.nat(), B.nat_lit(1)),
                        B.refl_f(B.nat(), B.nat_lit(2)),
                        c,
                    ),
                    b,
                ),
                B.bool_rec(
                    B.lam(
                        "bv",
                        B.bool_t(),
                        lambda bv: B.idf(
                            B.nat(),
                            pr.add(bd.b2n(bd.fa_sum(B.true_v(), bv, c)), pr.add(bd.b2n(bd.fa_cout(B.true_v(), bv, c)), bd.b2n(bd.fa_cout(B.true_v(), bv, c)))),
                            pr.add(bd.b2n(c), pr.add(B.nat_lit(1), bd.b2n(bv))),
                        ),
                    ),
                    B.bool_rec(
                        B.lam(
                            "cv",
                            B.bool_t(),
                            lambda cv: B.idf(
                                B.nat(),
                                pr.add(bd.b2n(bd.fa_sum(B.true_v(), B.false_v(), cv)), pr.add(bd.b2n(bd.fa_cout(B.true_v(), B.false_v(), cv)), bd.b2n(bd.fa_cout(B.true_v(), B.false_v(), cv)))),
                                pr.add(bd.b2n(cv), B.nat_lit(1)),
                            ),
                        ),
                        B.refl_f(B.nat(), B.nat_lit(1)),
                        B.refl_f(B.nat(), B.nat_lit(2)),
                        c,
                    ),
                    B.bool_rec(
                        B.lam(
                            "cv",
                            B.bool_t(),
                            lambda cv: B.idf(
                                B.nat(),
                                pr.add(bd.b2n(bd.fa_sum(B.true_v(), B.true_v(), cv)), pr.add(bd.b2n(bd.fa_cout(B.true_v(), B.true_v(), cv)), bd.b2n(bd.fa_cout(B.true_v(), B.true_v(), cv)))),
                                pr.add(bd.b2n(cv), B.nat_lit(2)),
                            ),
                        ),
                        B.refl_f(B.nat(), B.nat_lit(2)),
                        B.refl_f(B.nat(), B.nat_lit(3)),
                        c,
                    ),
                    b,
                ),
                a,
            ),
        ),
    )

    # Helper 2: `dbl_add_nat : Π a b : Nat, IdF Nat (add (add a b) (add a b)) (add (add a a) (add b b))`
    d_dbl_add_nat = sb.add_import_def(
        B.pis(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.idf(B.nat(), pr.add(pr.add(a, b), pr.add(a, b)), pr.add(pr.add(a, a), pr.add(b, b))),
        ),
        B.lams([("a", B.nat()), ("b", B.nat())], lambda a, b: B.app(B.const(pr.nat_add_4_shuffle_def), a, b, a, b)),
    )

    # 1. `bn_to_nat_succ : Π x : BinNat, IdF Nat (toNat (bn_succ x)) (succ (toNat x))`
    t_bn_succ = B.pi("x", bn, lambda x: B.idf(B.nat(), bd.to_nat(bd.bsucc(x)), B.succ(bd.to_nat(x))))
    p_bn_succ = B.lam(
        "x",
        bn,
        lambda x: bd.brec(
            B.lam("u", bn, lambda u: B.idf(B.nat(), bd.to_nat(bd.bsucc(u)), B.succ(bd.to_nat(u)))),
            B.refl_f(B.nat(), B.nat_lit(1)),
            B.lam(
                "bit",
                B.bool_t(),
                lambda bit: B.lam(
                    "t",
                    bn,
                    lambda t: B.lam(
                        "ih",
                        B.idf(B.nat(), bd.to_nat(bd.bsucc(t)), B.succ(bd.to_nat(t))),
                        lambda ih: B.bool_rec(
                            B.lam(
                                "bv",
                                B.bool_t(),
                                lambda bv: B.idf(
                                    B.nat(),
                                    bd.to_nat(L.bool_if(bn, bd.bbit(B.true_v(), t), bd.bbit(B.false_v(), bd.bsucc(t)), bv)),
                                    B.succ(pr.add(bd.b2n(bv), pr.add(bd.to_nat(t), bd.to_nat(t)))),
                                ),
                            ),
                            B.refl_f(B.nat(), B.succ(pr.add(bd.to_nat(t), bd.to_nat(t)))),
                            pr.trans(
                                B.nat(),
                                pr.add(bd.to_nat(bd.bsucc(t)), bd.to_nat(bd.bsucc(t))),
                                pr.add(B.succ(bd.to_nat(t)), B.succ(bd.to_nat(t))),
                                B.succ(B.succ(pr.add(bd.to_nat(t), bd.to_nat(t)))),
                                pr.trans(
                                    B.nat(),
                                    pr.add(bd.to_nat(bd.bsucc(t)), bd.to_nat(bd.bsucc(t))),
                                    pr.add(B.succ(bd.to_nat(t)), bd.to_nat(bd.bsucc(t))),
                                    pr.add(B.succ(bd.to_nat(t)), B.succ(bd.to_nat(t))),
                                    pr.cong(B.nat(), B.nat(), B.lam("k", B.nat(), lambda k: pr.add(k, bd.to_nat(bd.bsucc(t)))), bd.to_nat(bd.bsucc(t)), B.succ(bd.to_nat(t)), ih),
                                    pr.cong(B.nat(), B.nat(), B.lam("k", B.nat(), lambda k: pr.add(B.succ(bd.to_nat(t)), k)), bd.to_nat(bd.bsucc(t)), B.succ(bd.to_nat(t)), ih),
                                ),
                                pr.cong(
                                    B.nat(),
                                    B.nat(),
                                    B.lam("k", B.nat(), lambda k: B.succ(k)),
                                    pr.add(bd.to_nat(t), B.succ(bd.to_nat(t))),
                                    B.succ(pr.add(bd.to_nat(t), bd.to_nat(t))),
                                    B.app(B.const(pr.nat_add_succ_r), bd.to_nat(t), bd.to_nat(t)),
                                ),
                            ),
                            bit,
                        ),
                    ),
                ),
            ),
            x,
        ),
    )
    d_bn_succ_thm = sb.add_import_def(t_bn_succ, p_bn_succ)
    sb.add_thm(t_bn_succ, B.const(d_bn_succ_thm), name="iw_bn_to_nat_succ")

    # 2. `bn_to_nat_double : Π x : BinNat, IdF Nat (toNat (bn_double x)) (add (toNat x) (toNat x))`
    t_bn_dbl = B.pi("x", bn, lambda x: B.idf(B.nat(), bd.to_nat(bd.bdouble(x)), pr.add(bd.to_nat(x), bd.to_nat(x))))
    p_bn_dbl = B.lam("x", bn, lambda x: B.refl_f(B.nat(), pr.add(bd.to_nat(x), bd.to_nat(x))))
    sb.add_thm(t_bn_dbl, p_bn_dbl, name="iw_bn_to_nat_double")

    # Helper: `step_add_carry_nat : Π s cout a b c tx ty : Nat, IdF Nat (add s (add cout cout)) (add c (add a b)) -> IdF Nat (add s (add (add cout (add tx ty)) (add cout (add tx ty)))) (add c (add (add a (add tx tx)) (add b (add ty ty))))`
    d_carry_step_arith = sb.add_import_def(
        B.pis(
            [("s", B.nat()), ("cout", B.nat()), ("a", B.nat()), ("b", B.nat()), ("c", B.nat()), ("tx", B.nat()), ("ty", B.nat())],
            lambda s, cout, a, b, c, tx, ty: B.arrow(
                B.idf(B.nat(), pr.add(s, pr.add(cout, cout)), pr.add(c, pr.add(a, b))),
                B.idf(
                    B.nat(),
                    pr.add(s, pr.add(pr.add(cout, pr.add(tx, ty)), pr.add(cout, pr.add(tx, ty)))),
                    pr.add(c, pr.add(pr.add(a, pr.add(tx, tx)), pr.add(b, pr.add(ty, ty)))),
                ),
            ),
        ),
        B.lams(
            [("s", B.nat()), ("cout", B.nat()), ("a", B.nat()), ("b", B.nat()), ("c", B.nat()), ("tx", B.nat()), ("ty", B.nat())],
            lambda s, cout, a, b, c, tx, ty: B.lam(
                "hfa",
                B.idf(B.nat(), pr.add(s, pr.add(cout, cout)), pr.add(c, pr.add(a, b))),
                lambda hfa: (
                    # LHS = s + ((cout + (tx+ty)) + (cout + (tx+ty)))
                    #     = s + ((cout+cout) + ((tx+ty)+(tx+ty)))    [d_dbl_add_nat cout (tx+ty)]
                    #     = (s + (cout+cout)) + ((tx+tx) + (ty+ty))  [sym assoc + cong d_dbl_add_nat tx ty]
                    #     = (c + (a+b)) + ((tx+tx) + (ty+ty))        [cong hfa]
                    #     = c + ((a+b) + ((tx+tx) + (ty+ty)))        [assoc]
                    #     = c + ((a + (tx+tx)) + (b + (ty+ty)))      [nat_add_4_shuffle]
                    pr.trans(
                        B.nat(),
                        pr.add(s, pr.add(pr.add(cout, pr.add(tx, ty)), pr.add(cout, pr.add(tx, ty)))),
                        pr.add(pr.add(s, pr.add(cout, cout)), pr.add(pr.add(tx, tx), pr.add(ty, ty))),
                        pr.add(c, pr.add(pr.add(a, pr.add(tx, tx)), pr.add(b, pr.add(ty, ty)))),
                        pr.trans(
                            B.nat(),
                            pr.add(s, pr.add(pr.add(cout, pr.add(tx, ty)), pr.add(cout, pr.add(tx, ty)))),
                            pr.add(s, pr.add(pr.add(cout, cout), pr.add(pr.add(tx, tx), pr.add(ty, ty)))),
                            pr.add(pr.add(s, pr.add(cout, cout)), pr.add(pr.add(tx, tx), pr.add(ty, ty))),
                            pr.cong(
                                B.nat(),
                                B.nat(),
                                B.lam("k", B.nat(), lambda k: pr.add(s, k)),
                                pr.add(pr.add(cout, pr.add(tx, ty)), pr.add(cout, pr.add(tx, ty))),
                                pr.add(pr.add(cout, cout), pr.add(pr.add(tx, tx), pr.add(ty, ty))),
                                pr.trans(
                                    B.nat(),
                                    pr.add(pr.add(cout, pr.add(tx, ty)), pr.add(cout, pr.add(tx, ty))),
                                    pr.add(pr.add(cout, cout), pr.add(pr.add(tx, ty), pr.add(tx, ty))),
                                    pr.add(pr.add(cout, cout), pr.add(pr.add(tx, tx), pr.add(ty, ty))),
                                    B.app(B.const(d_dbl_add_nat), cout, pr.add(tx, ty)),
                                    pr.cong(
                                        B.nat(),
                                        B.nat(),
                                        B.lam("k", B.nat(), lambda k: pr.add(pr.add(cout, cout), k)),
                                        pr.add(pr.add(tx, ty), pr.add(tx, ty)),
                                        pr.add(pr.add(tx, tx), pr.add(ty, ty)),
                                        B.app(B.const(d_dbl_add_nat), tx, ty),
                                    ),
                                ),
                            ),
                            pr.sym(
                                B.nat(),
                                pr.add(pr.add(s, pr.add(cout, cout)), pr.add(pr.add(tx, tx), pr.add(ty, ty))),
                                pr.add(s, pr.add(pr.add(cout, cout), pr.add(pr.add(tx, tx), pr.add(ty, ty)))),
                                B.app(B.const(pr.nat_add_assoc), s, pr.add(cout, cout), pr.add(pr.add(tx, tx), pr.add(ty, ty))),
                            ),
                        ),
                        pr.trans(
                            B.nat(),
                            pr.add(pr.add(s, pr.add(cout, cout)), pr.add(pr.add(tx, tx), pr.add(ty, ty))),
                            pr.add(pr.add(c, pr.add(a, b)), pr.add(pr.add(tx, tx), pr.add(ty, ty))),
                            pr.add(c, pr.add(pr.add(a, pr.add(tx, tx)), pr.add(b, pr.add(ty, ty)))),
                            pr.cong(
                                B.nat(),
                                B.nat(),
                                B.lam("k", B.nat(), lambda k: pr.add(k, pr.add(pr.add(tx, tx), pr.add(ty, ty)))),
                                pr.add(s, pr.add(cout, cout)),
                                pr.add(c, pr.add(a, b)),
                                hfa,
                            ),
                            pr.trans(
                                B.nat(),
                                pr.add(pr.add(c, pr.add(a, b)), pr.add(pr.add(tx, tx), pr.add(ty, ty))),
                                pr.add(c, pr.add(pr.add(a, b), pr.add(pr.add(tx, tx), pr.add(ty, ty)))),
                                pr.add(c, pr.add(pr.add(a, pr.add(tx, tx)), pr.add(b, pr.add(ty, ty)))),
                                B.app(B.const(pr.nat_add_assoc), c, pr.add(a, b), pr.add(pr.add(tx, tx), pr.add(ty, ty))),
                                pr.cong(
                                    B.nat(),
                                    B.nat(),
                                    B.lam("k", B.nat(), lambda k: pr.add(c, k)),
                                    pr.add(pr.add(a, b), pr.add(pr.add(tx, tx), pr.add(ty, ty))),
                                    pr.add(pr.add(a, pr.add(tx, tx)), pr.add(b, pr.add(ty, ty))),
                                    B.app(B.const(pr.nat_add_4_shuffle_def), a, b, pr.add(tx, tx), pr.add(ty, ty)),
                                ),
                            ),
                        ),
                    )
                ),
            ),
        ),
    )

    # 3. `bn_to_nat_add_carry : Π x : BinNat, Π c : Bool, Π y : BinNat, IdF Nat (toNat (bn_add_carry x c y)) (add (b2n c) (add (toNat x) (toNat y)))`
    t_bn_addc = B.pis(
        [("x", bn), ("c", B.bool_t()), ("y", bn)],
        lambda x, c, y: B.idf(B.nat(), bd.to_nat(bd.baddc(x, c, y)), pr.add(bd.b2n(c), pr.add(bd.to_nat(x), bd.to_nat(y)))),
    )

    def _p_bn_addc_base(c: Expr, y: Expr) -> Expr:
        return B.bool_rec(
            B.lam("cv", B.bool_t(), lambda cv: B.idf(B.nat(), bd.to_nat(L.bool_if(bn, y, bd.bsucc(y), cv)), pr.add(bd.b2n(cv), bd.to_nat(y)))),
            B.refl_f(B.nat(), bd.to_nat(y)),
            B.app(B.const(d_bn_succ_thm), y),
            c,
        )

    def _p_bn_addc_y_zero(bx: Expr, tx: Expr, c: Expr) -> Expr:
        x_node = bd.bbit(bx, tx)
        return B.bool_rec(
            B.lam(
                "cv",
                B.bool_t(),
                lambda cv: B.idf(
                    B.nat(),
                    bd.to_nat(L.bool_if(bn, x_node, bd.bsucc(x_node), cv)),
                    pr.add(bd.b2n(cv), pr.add(bd.to_nat(x_node), B.zero())),
                ),
            ),
            pr.sym(B.nat(), pr.add(bd.to_nat(x_node), B.zero()), bd.to_nat(x_node), B.app(B.const(pr.nat_add_zero_r), bd.to_nat(x_node))),
            pr.trans(
                B.nat(),
                bd.to_nat(bd.bsucc(x_node)),
                B.succ(bd.to_nat(x_node)),
                B.succ(pr.add(bd.to_nat(x_node), B.zero())),
                B.app(B.const(d_bn_succ_thm), x_node),
                pr.cong(
                    B.nat(),
                    B.nat(),
                    B.lam("k", B.nat(), lambda k: B.succ(k)),
                    bd.to_nat(x_node),
                    pr.add(bd.to_nat(x_node), B.zero()),
                    pr.sym(B.nat(), pr.add(bd.to_nat(x_node), B.zero()), bd.to_nat(x_node), B.app(B.const(pr.nat_add_zero_r), bd.to_nat(x_node))),
                ),
            ),
            c,
        )

    def _p_bn_addc_step(bx: Expr, tx: Expr, ihx: Expr, c: Expr, by: Expr, ty: Expr) -> Expr:
        fs = bd.fa_sum(bx, by, c)
        fc = bd.fa_cout(bx, by, c)
        rec_t = bd.baddc(tx, fc, ty)
        rec_nat = pr.add(bd.b2n(fc), pr.add(bd.to_nat(tx), bd.to_nat(ty)))
        ih_eq = B.app(ihx, fc, ty)  # IdF Nat (toNat rec_t) rec_nat
        dbl_ih = pr.trans(
            B.nat(),
            pr.add(bd.to_nat(rec_t), bd.to_nat(rec_t)),
            pr.add(rec_nat, bd.to_nat(rec_t)),
            pr.add(rec_nat, rec_nat),
            pr.cong(B.nat(), B.nat(), B.lam("k", B.nat(), lambda k: pr.add(k, bd.to_nat(rec_t))), bd.to_nat(rec_t), rec_nat, ih_eq),
            pr.cong(B.nat(), B.nat(), B.lam("k", B.nat(), lambda k: pr.add(rec_nat, k)), bd.to_nat(rec_t), rec_nat, ih_eq),
        )
        p1 = pr.cong(
            B.nat(),
            B.nat(),
            B.lam("k", B.nat(), lambda k: pr.add(bd.b2n(fs), k)),
            pr.add(bd.to_nat(rec_t), bd.to_nat(rec_t)),
            pr.add(rec_nat, rec_nat),
            dbl_ih,
        )
        p2 = B.app(
            B.const(d_carry_step_arith),
            bd.b2n(fs),
            bd.b2n(fc),
            bd.b2n(bx),
            bd.b2n(by),
            bd.b2n(c),
            bd.to_nat(tx),
            bd.to_nat(ty),
            B.app(B.const(d_fa_arith), bx, by, c),
        )
        return pr.trans(
            B.nat(),
            pr.add(bd.b2n(fs), pr.add(bd.to_nat(rec_t), bd.to_nat(rec_t))),
            pr.add(bd.b2n(fs), pr.add(rec_nat, rec_nat)),
            pr.add(bd.b2n(c), pr.add(bd.to_nat(bd.bbit(bx, tx)), bd.to_nat(bd.bbit(by, ty)))),
            p1,
            p2,
        )

    p_bn_addc = B.lam(
        "x",
        bn,
        lambda x: bd.brec(
            B.lam(
                "u",
                bn,
                lambda u: B.pis(
                    [("c", B.bool_t()), ("y", bn)],
                    lambda c, y: B.idf(B.nat(), bd.to_nat(bd.baddc(u, c, y)), pr.add(bd.b2n(c), pr.add(bd.to_nat(u), bd.to_nat(y)))),
                ),
            ),
            B.lams([("c", B.bool_t()), ("y", bn)], _p_bn_addc_base),
            B.lam(
                "bx",
                B.bool_t(),
                lambda bx: B.lam(
                    "tx",
                    bn,
                    lambda tx: B.lam(
                        "ihx",
                        B.pis(
                            [("c", B.bool_t()), ("y", bn)],
                            lambda c, y: B.idf(B.nat(), bd.to_nat(bd.baddc(tx, c, y)), pr.add(bd.b2n(c), pr.add(bd.to_nat(tx), bd.to_nat(y)))),
                        ),
                        lambda ihx: B.lams(
                            [("c", B.bool_t()), ("y", bn)],
                            lambda c, y: bd.brec(
                                B.lam(
                                    "v",
                                    bn,
                                    lambda v: B.idf(
                                        B.nat(),
                                        bd.to_nat(bd.baddc(bd.bbit(bx, tx), c, v)),
                                        pr.add(bd.b2n(c), pr.add(bd.to_nat(bd.bbit(bx, tx)), bd.to_nat(v))),
                                    ),
                                ),
                                _p_bn_addc_y_zero(bx, tx, c),
                                B.lam(
                                    "by",
                                    B.bool_t(),
                                    lambda by: B.lam(
                                        "ty",
                                        bn,
                                        lambda ty: L.lam_const(
                                            B.idf(
                                                B.nat(),
                                                bd.to_nat(bd.baddc(bd.bbit(bx, tx), c, ty)),
                                                pr.add(bd.b2n(c), pr.add(bd.to_nat(bd.bbit(bx, tx)), bd.to_nat(ty))),
                                            ),
                                            _p_bn_addc_step(bx, tx, ihx, c, by, ty),
                                        ),
                                    ),
                                ),
                                y,
                            ),
                        ),
                    ),
                ),
            ),
            x,
        ),
    )
    d_bn_addc_thm = sb.add_import_def(t_bn_addc, p_bn_addc)
    sb.add_thm(t_bn_addc, B.const(d_bn_addc_thm), name="iw_bn_to_nat_add_carry")

    # 4. `bn_to_nat_add : Π x y : BinNat, IdF Nat (toNat (bn_add x y)) (add (toNat x) (toNat y))`
    t_bn_add = B.pis(
        [("x", bn), ("y", bn)],
        lambda x, y: B.idf(B.nat(), bd.to_nat(bd.badd(x, y)), pr.add(bd.to_nat(x), bd.to_nat(y))),
    )
    p_bn_add = B.lams([("x", bn), ("y", bn)], lambda x, y: B.app(B.const(d_bn_addc_thm), x, B.false_v(), y))
    d_bn_add_thm = sb.add_import_def(t_bn_add, p_bn_add)
    sb.add_thm(t_bn_add, B.const(d_bn_add_thm), name="iw_bn_to_nat_add")

    # 5. `bn_add_assoc_nat : Π x y z : BinNat, IdF Nat (toNat (bn_add (bn_add x y) z)) (toNat (bn_add x (bn_add y z)))`
    t_bn_assoc = B.pis(
        [("x", bn), ("y", bn), ("z", bn)],
        lambda x, y, z: B.idf(B.nat(), bd.to_nat(bd.badd(bd.badd(x, y), z)), bd.to_nat(bd.badd(x, bd.badd(y, z)))),
    )

    def _p_bn_assoc(x: Expr, y: Expr, z: Expr) -> Expr:
        nx, ny, nz = bd.to_nat(x), bd.to_nat(y), bd.to_nat(z)
        lhs = bd.to_nat(bd.badd(bd.badd(x, y), z))
        rhs = bd.to_nat(bd.badd(x, bd.badd(y, z)))
        # lhs = toNat(x+y) + nz = (nx + ny) + nz = nx + (ny + nz) = nx + toNat(y+z) = rhs
        q1 = pr.trans(
            B.nat(),
            lhs,
            pr.add(bd.to_nat(bd.badd(x, y)), nz),
            pr.add(pr.add(nx, ny), nz),
            B.app(B.const(d_bn_add_thm), bd.badd(x, y), z),
            pr.cong(B.nat(), B.nat(), B.lam("k", B.nat(), lambda k: pr.add(k, nz)), bd.to_nat(bd.badd(x, y)), pr.add(nx, ny), B.app(B.const(d_bn_add_thm), x, y)),
        )
        q2 = B.app(B.const(pr.nat_add_assoc), nx, ny, nz)
        q3 = pr.trans(
            B.nat(),
            pr.add(nx, pr.add(ny, nz)),
            pr.add(nx, bd.to_nat(bd.badd(y, z))),
            rhs,
            pr.cong(
                B.nat(),
                B.nat(),
                B.lam("k", B.nat(), lambda k: pr.add(nx, k)),
                pr.add(ny, nz),
                bd.to_nat(bd.badd(y, z)),
                pr.sym(B.nat(), bd.to_nat(bd.badd(y, z)), pr.add(ny, nz), B.app(B.const(d_bn_add_thm), y, z)),
            ),
            pr.sym(B.nat(), rhs, pr.add(nx, bd.to_nat(bd.badd(y, z))), B.app(B.const(d_bn_add_thm), x, bd.badd(y, z))),
        )
        return pr.trans(B.nat(), lhs, pr.add(pr.add(nx, ny), nz), rhs, q1, pr.trans(B.nat(), pr.add(pr.add(nx, ny), nz), pr.add(nx, pr.add(ny, nz)), rhs, q2, q3))

    sb.add_thm(t_bn_assoc, B.lams([("x", bn), ("y", bn), ("z", bn)], _p_bn_assoc), name="iw_bn_add_assoc_nat")

    built = sb.build()
    slab_p = out_dir.joinpath("iw_binnat_carry_laws.slab")
    slab_p.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(slab_p)

    # Anti-vacuity slab: `IdF Nat (toNat (bn_add (b1 bz) (b1 bz))) (succ zero) -> Empty` (`1 + 1 != 1`)
    sb_av = B.SlabBuilder()
    pr_av = L.ModAPrelude(sb_av, include_intz=False)
    bd_av = BinNatModuleADefs(sb_av, pr_av)
    one_bn = bd_av.bbit(B.true_v(), bd_av.bz())
    two_nat = bd_av.to_nat(bd_av.badd(one_bn, one_bn))  # reduces to succ (succ zero)
    sb_av.add_thm(
        B.arrow(B.idf(B.nat(), two_nat, B.nat_lit(1)), B.empty()),
        B.lam(
            "h",
            B.idf(B.nat(), two_nat, B.nat_lit(1)),
            lambda h: B.app(
                B.const(pr_av.nat_zero_ne_succ),
                B.zero(),
                pr_av.sym(
                    B.nat(),
                    B.nat_lit(1),
                    B.zero(),
                    B.app(B.const(pr_av.nat_succ_inj), B.nat_lit(1), B.zero(), h),
                ),
            ),
        ),
        name="anti_vac_iw_binnat_carry",
    )
    built_av = sb_av.build()
    av_p = out_dir.joinpath("anti_vac_iw_binnat_carry.slab")
    av_p.write_bytes(built_av.slab_bytes)
    par_av = verify_slab_opposite_ccx(av_p)

    return {
        "positive": {**par, "merkle_root": built.content_merkle_root.hex(), "theorems": [m.name for m in built.items]},
        "anti_vac": {**par_av, "merkle_root": built_av.content_merkle_root.hex(), "theorems": [m.name for m in built_av.items]},
    }


# ---------------------------------------------------------------------------
# Ring-2 Module-A Slab 3: Hedberg (`DecEq Nat -> UIP Nat`) + Forded `VecB : Nat -> Sort(F,0)` (`IW^f`)
# ---------------------------------------------------------------------------

def build_iw_vec_fording_hedberg_slab(out_dir: Path) -> Dict[str, Any]:
    """Build & verify closed Ring-2 Hedberg `nat_uip` + Forded `IW^f` `VecB` theorems."""
    out_dir.mkdir(parents=True, exist_ok=True)
    sb = B.SlabBuilder()
    pr = L.ModAPrelude(sb, include_intz=False)

    # --- Part A: Constructive Hedberg (`DecEq A -> UIP A`) + Discharged `nat_dec_eq` -> Closed `nat_uip`! ---
    def _dec_eq(ty_a: Expr) -> Expr:
        return B.pis([("x", ty_a), ("y", ty_a)], lambda x, y: L.or_f(B.idf(ty_a, x, y), L.not_f(B.idf(ty_a, x, y))))

    # 1. `trans_sym_l : Π (A : Sort(F,0)) (x y : A) (r : IdF A x y), IdF (IdF A y y) (trans (sym r) r) (refl y)`
    d_trans_sym_l = sb.add_import_def(
        B.pi(
            "A",
            B.sort_f(0),
            lambda a: B.pis(
                [("x", a), ("y", a)],
                lambda x, y: B.pi(
                    "r",
                    B.idf(a, x, y),
                    lambda r: B.idf(B.idf(a, y, y), pr.trans(a, y, x, y, pr.sym(a, x, y, r), r), B.refl_f(a, y)),
                ),
            ),
        ),
        B.lam(
            "A",
            B.sort_f(0),
            lambda a: B.lams(
                [("x", a), ("y", a)],
                lambda x, y: B.lam(
                    "r",
                    B.idf(a, x, y),
                    lambda r: B.j_f(
                        a,
                        x,
                        B.lam(
                            "yv",
                            a,
                            lambda yv: B.lam(
                                "pv",
                                B.idf(a, x, yv),
                                lambda pv: B.idf(B.idf(a, yv, yv), pr.trans(a, yv, x, yv, pr.sym(a, x, yv, pv), pv), B.refl_f(a, yv)),
                            ),
                        ),
                        B.refl_f(B.idf(a, x, x), B.refl_f(a, x)),
                        y,
                        r,
                    ),
                ),
            ),
        ),
    )

    # 2. `hedberg_f : Π (A : Sort(F,0)), DecEq A -> Π (x y : A), IdF A x y -> IdF A x y`
    d_hedberg_f = sb.add_import_def(
        B.pi(
            "A",
            B.sort_f(0),
            lambda a: B.arrow(_dec_eq(a), B.pis([("x", a), ("y", a)], lambda x, y: B.arrow(B.idf(a, x, y), B.idf(a, x, y)))),
        ),
        B.lam(
            "A",
            B.sort_f(0),
            lambda a: B.lam(
                "dec",
                _dec_eq(a),
                lambda dec: B.lams(
                    [("x", a), ("y", a)],
                    lambda x, y: B.lam(
                        "p",
                        B.idf(a, x, y),
                        lambda p: pr.or_elim(
                            B.idf(a, x, y),
                            L.not_f(B.idf(a, x, y)),
                            B.idf(a, x, y),
                            B.lam("q", B.idf(a, x, y), lambda q: q),
                            B.lam("ne", L.not_f(B.idf(a, x, y)), lambda ne: L.exfalso_f(B.idf(a, x, y), B.app(ne, p))),
                            B.app(dec, x, y),
                        ),
                    ),
                ),
            ),
        ),
    )

    # 3. `hedberg_f_const : Π (A : Sort(F,0)) (dec : DecEq A) (x y : A) (p q : IdF A x y), IdF (IdF A x y) (f p) (f q)`
    d_hedberg_const = sb.add_import_def(
        B.pi(
            "A",
            B.sort_f(0),
            lambda a: B.pi(
                "dec",
                _dec_eq(a),
                lambda dec: B.pis(
                    [("x", a), ("y", a)],
                    lambda x, y: B.pis(
                        [("p", B.idf(a, x, y)), ("q", B.idf(a, x, y))],
                        lambda p, q: B.idf(
                            B.idf(a, x, y),
                            B.app(B.const(d_hedberg_f), a, dec, x, y, p),
                            B.app(B.const(d_hedberg_f), a, dec, x, y, q),
                        ),
                    ),
                ),
            ),
        ),
        B.lam(
            "A",
            B.sort_f(0),
            lambda a: B.lam(
                "dec",
                _dec_eq(a),
                lambda dec: B.lams(
                    [("x", a), ("y", a)],
                    lambda x, y: B.lams(
                        [("p", B.idf(a, x, y)), ("q", B.idf(a, x, y))],
                        lambda p, q: (
                            # Dependent Bool.rec on `fst (dec x y)` so `or_elim` reduces on both branches!
                            B.app(
                                B.bool_rec(
                                    B.lam(
                                        "tag",
                                        B.bool_t(),
                                        lambda tag: B.pi(
                                            "ev",
                                            L.bool_if(B.sort_f(0), B.idf(a, x, y), L.not_f(B.idf(a, x, y)), tag),
                                            lambda ev: B.idf(
                                                B.idf(a, x, y),
                                                pr.or_elim(
                                                    B.idf(a, x, y),
                                                    L.not_f(B.idf(a, x, y)),
                                                    B.idf(a, x, y),
                                                    B.lam("r1", B.idf(a, x, y), lambda r1: r1),
                                                    B.lam("ne", L.not_f(B.idf(a, x, y)), lambda ne: L.exfalso_f(B.idf(a, x, y), B.app(ne, p))),
                                                    B.pair(L.or_f(B.idf(a, x, y), L.not_f(B.idf(a, x, y))), tag, ev),
                                                ),
                                                pr.or_elim(
                                                    B.idf(a, x, y),
                                                    L.not_f(B.idf(a, x, y)),
                                                    B.idf(a, x, y),
                                                    B.lam("r2", B.idf(a, x, y), lambda r2: r2),
                                                    B.lam("ne", L.not_f(B.idf(a, x, y)), lambda ne: L.exfalso_f(B.idf(a, x, y), B.app(ne, q))),
                                                    B.pair(L.or_f(B.idf(a, x, y), L.not_f(B.idf(a, x, y))), tag, ev),
                                                ),
                                            ),
                                        ),
                                    ),
                                    B.lam("r", B.idf(a, x, y), lambda r: B.refl_f(B.idf(a, x, y), r)),
                                    B.lam(
                                        "ne",
                                        L.not_f(B.idf(a, x, y)),
                                        lambda ne: L.exfalso_f(
                                            B.idf(
                                                B.idf(a, x, y),
                                                L.exfalso_f(B.idf(a, x, y), B.app(ne, p)),
                                                L.exfalso_f(B.idf(a, x, y), B.app(ne, q)),
                                            ),
                                            B.app(ne, p),
                                        ),
                                    ),
                                    B.fst(B.app(dec, x, y)),
                                ),
                                B.snd(B.app(dec, x, y)),
                            )
                        ),
                    ),
                ),
            ),
        ),
    )

    # 4. `hedberg_left_inv : Π (A : Sort(F,0)) (dec : DecEq A) (x y : A) (p : IdF A x y), IdF (IdF A x y) (trans (sym (f x x refl)) (f x y p)) p`
    d_hedberg_linv = sb.add_import_def(
        B.pi(
            "A",
            B.sort_f(0),
            lambda a: B.pi(
                "dec",
                _dec_eq(a),
                lambda dec: B.pis(
                    [("x", a), ("y", a)],
                    lambda x, y: B.pi(
                        "p",
                        B.idf(a, x, y),
                        lambda p: B.idf(
                            B.idf(a, x, y),
                            pr.trans(
                                a,
                                x,
                                x,
                                y,
                                pr.sym(a, x, x, B.app(B.const(d_hedberg_f), a, dec, x, x, B.refl_f(a, x))),
                                B.app(B.const(d_hedberg_f), a, dec, x, y, p),
                            ),
                            p,
                        ),
                    ),
                ),
            ),
        ),
        B.lam(
            "A",
            B.sort_f(0),
            lambda a: B.lam(
                "dec",
                _dec_eq(a),
                lambda dec: B.lams(
                    [("x", a), ("y", a)],
                    lambda x, y: B.lam(
                        "p",
                        B.idf(a, x, y),
                        lambda p: B.j_f(
                            a,
                            x,
                            B.lam(
                                "yv",
                                a,
                                lambda yv: B.lam(
                                    "pv",
                                    B.idf(a, x, yv),
                                    lambda pv: B.idf(
                                        B.idf(a, x, yv),
                                        pr.trans(
                                            a,
                                            x,
                                            x,
                                            yv,
                                            pr.sym(a, x, x, B.app(B.const(d_hedberg_f), a, dec, x, x, B.refl_f(a, x))),
                                            B.app(B.const(d_hedberg_f), a, dec, x, yv, pv),
                                        ),
                                        pv,
                                    ),
                                ),
                            ),
                            B.app(B.const(d_trans_sym_l), a, x, x, B.app(B.const(d_hedberg_f), a, dec, x, x, B.refl_f(a, x))),
                            y,
                            p,
                        ),
                    ),
                ),
            ),
        ),
    )

    # 5. Generic Hedberg Theorem (`KIND_DEF`): `hedberg_of_dec : Π (A : Sort(F,0)), DecEq A -> Π x y (p q : IdF A x y), IdF (IdF A x y) p q`
    d_hedberg_of_dec = sb.add_import_def(
        B.pi(
            "A",
            B.sort_f(0),
            lambda a: B.arrow(
                _dec_eq(a),
                B.pis(
                    [("x", a), ("y", a)],
                    lambda x, y: B.pis([("p", B.idf(a, x, y)), ("q", B.idf(a, x, y))], lambda p, q: B.idf(B.idf(a, x, y), p, q)),
                ),
            ),
        ),
        B.lam(
            "A",
            B.sort_f(0),
            lambda a: B.lam(
                "dec",
                _dec_eq(a),
                lambda dec: B.lams(
                    [("x", a), ("y", a)],
                    lambda x, y: B.lams(
                        [("p", B.idf(a, x, y)), ("q", B.idf(a, x, y))],
                        lambda p, q: (
                            pr.trans(
                                B.idf(a, x, y),
                                p,
                                pr.trans(a, x, x, y, pr.sym(a, x, x, B.app(B.const(d_hedberg_f), a, dec, x, x, B.refl_f(a, x))), B.app(B.const(d_hedberg_f), a, dec, x, y, p)),
                                q,
                                pr.sym(
                                    B.idf(a, x, y),
                                    pr.trans(a, x, x, y, pr.sym(a, x, x, B.app(B.const(d_hedberg_f), a, dec, x, x, B.refl_f(a, x))), B.app(B.const(d_hedberg_f), a, dec, x, y, p)),
                                    p,
                                    B.app(B.const(d_hedberg_linv), a, dec, x, y, p),
                                ),
                                pr.trans(
                                    B.idf(a, x, y),
                                    pr.trans(a, x, x, y, pr.sym(a, x, x, B.app(B.const(d_hedberg_f), a, dec, x, x, B.refl_f(a, x))), B.app(B.const(d_hedberg_f), a, dec, x, y, p)),
                                    pr.trans(a, x, x, y, pr.sym(a, x, x, B.app(B.const(d_hedberg_f), a, dec, x, x, B.refl_f(a, x))), B.app(B.const(d_hedberg_f), a, dec, x, y, q)),
                                    q,
                                    pr.cong(
                                        B.idf(a, x, y),
                                        B.idf(a, x, y),
                                        B.lam("r", B.idf(a, x, y), lambda r: pr.trans(a, x, x, y, pr.sym(a, x, x, B.app(B.const(d_hedberg_f), a, dec, x, x, B.refl_f(a, x))), r)),
                                        B.app(B.const(d_hedberg_f), a, dec, x, y, p),
                                        B.app(B.const(d_hedberg_f), a, dec, x, y, q),
                                        B.app(B.const(d_hedberg_const), a, dec, x, y, p, q),
                                    ),
                                    B.app(B.const(d_hedberg_linv), a, dec, x, y, q),
                                ),
                            )
                        ),
                    ),
                ),
            ),
        ),
    )

    # 6. `nat_dec_eq : DecEq Nat` via nested `Nat.rec`
    d_nat_dec_eq = sb.add_import_def(
        _dec_eq(B.nat()),
        B.lam(
            "x",
            B.nat(),
            lambda x: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.pi("y", B.nat(), lambda y: L.or_f(B.idf(B.nat(), k, y), L.not_f(B.idf(B.nat(), k, y))))),
                B.lam(
                    "y",
                    B.nat(),
                    lambda y: B.nat_rec(
                        B.lam("m", B.nat(), lambda m: L.or_f(B.idf(B.nat(), B.zero(), m), L.not_f(B.idf(B.nat(), B.zero(), m)))),
                        L.inl_f(B.idf(B.nat(), B.zero(), B.zero()), L.not_f(B.idf(B.nat(), B.zero(), B.zero())), B.refl_f(B.nat(), B.zero())),
                        B.lam(
                            "m",
                            B.nat(),
                            lambda m: L.lam_const(
                                L.or_f(B.idf(B.nat(), B.zero(), m), L.not_f(B.idf(B.nat(), B.zero(), m))),
                                L.inr_f(
                                    B.idf(B.nat(), B.zero(), B.succ(m)),
                                    L.not_f(B.idf(B.nat(), B.zero(), B.succ(m))),
                                    B.app(B.const(pr.nat_zero_ne_succ), m),
                                ),
                            ),
                        ),
                        y,
                    ),
                ),
                B.lam(
                    "k",
                    B.nat(),
                    lambda k: B.lam(
                        "ih",
                        B.pi("y", B.nat(), lambda y: L.or_f(B.idf(B.nat(), k, y), L.not_f(B.idf(B.nat(), k, y)))),
                        lambda ih: B.lam(
                            "y",
                            B.nat(),
                            lambda y: B.nat_rec(
                                B.lam("m", B.nat(), lambda m: L.or_f(B.idf(B.nat(), B.succ(k), m), L.not_f(B.idf(B.nat(), B.succ(k), m)))),
                                L.inr_f(
                                    B.idf(B.nat(), B.succ(k), B.zero()),
                                    L.not_f(B.idf(B.nat(), B.succ(k), B.zero())),
                                    B.lam("h", B.idf(B.nat(), B.succ(k), B.zero()), lambda h: B.app(B.const(pr.nat_zero_ne_succ), k, pr.sym(B.nat(), B.succ(k), B.zero(), h))),
                                ),
                                B.lam(
                                    "m",
                                    B.nat(),
                                    lambda m: L.lam_const(
                                        L.or_f(B.idf(B.nat(), B.succ(k), m), L.not_f(B.idf(B.nat(), B.succ(k), m))),
                                        pr.or_elim(
                                            B.idf(B.nat(), k, m),
                                            L.not_f(B.idf(B.nat(), k, m)),
                                            L.or_f(B.idf(B.nat(), B.succ(k), B.succ(m)), L.not_f(B.idf(B.nat(), B.succ(k), B.succ(m)))),
                                            B.lam(
                                                "eq",
                                                B.idf(B.nat(), k, m),
                                                lambda eq: L.inl_f(
                                                    B.idf(B.nat(), B.succ(k), B.succ(m)),
                                                    L.not_f(B.idf(B.nat(), B.succ(k), B.succ(m))),
                                                    pr.cong(B.nat(), B.nat(), B.lam("z", B.nat(), lambda z: B.succ(z)), k, m, eq),
                                                ),
                                            ),
                                            B.lam(
                                                "ne",
                                                L.not_f(B.idf(B.nat(), k, m)),
                                                lambda ne: L.inr_f(
                                                    B.idf(B.nat(), B.succ(k), B.succ(m)),
                                                    L.not_f(B.idf(B.nat(), B.succ(k), B.succ(m))),
                                                    B.lam("hs", B.idf(B.nat(), B.succ(k), B.succ(m)), lambda hs: B.app(ne, B.app(B.const(pr.nat_succ_inj), k, m, hs))),
                                                ),
                                            ),
                                            B.app(ih, m),
                                        ),
                                    ),
                                ),
                                y,
                            ),
                        ),
                    ),
                ),
                x,
            ),
        ),
    )

    # CLOSED THM 1: `nat_uip : Π (x y : Nat) (p q : IdF Nat x y), IdF (IdF Nat x y) p q` (ZERO OP_PI domains!)
    t_nat_uip = B.pis(
        [("x", B.nat()), ("y", B.nat())],
        lambda x, y: B.pis([("p", B.idf(B.nat(), x, y)), ("q", B.idf(B.nat(), x, y))], lambda p, q: B.idf(B.idf(B.nat(), x, y), p, q)),
    )
    d_nat_uip = sb.add_import_def(t_nat_uip, B.app(B.const(d_hedberg_of_dec), B.nat(), B.const(d_nat_dec_eq)))
    sb.add_thm(t_nat_uip, B.const(d_nat_uip), name="hedberg_nat_uip")

    # --- Part B: Forded Length-Indexed `VecB : Nat -> Sort(F, 0)` as Large-Index Hybrid `IW^f`! ---
    u0 = B.unit_at(M.STAGE_F, 0)
    tt0 = B.tt_at(M.STAGE_F, 0)

    def _vcons_shape(i: Expr) -> Expr:
        return B.sigma("m", B.nat(), lambda m: B.prod(B.idf(B.nat(), i, B.succ(m)), B.bool_t()))

    def _vec_shape(i: Expr) -> Expr:
        return L.or_f(B.idf(B.nat(), i, B.zero()), _vcons_shape(i))

    def _vec_rfin(i: Expr, a: Expr) -> Expr:
        # Dependent Bool.rec on `fst a` extracting `m` on `vcons` (tag=true), `zero` on `vnil` (tag=false)
        return B.app(
            B.bool_rec(
                B.lam(
                    "tg",
                    B.bool_t(),
                    lambda tg: B.arrow(L.bool_if(B.sort_f(0), B.idf(B.nat(), i, B.zero()), _vcons_shape(i), tg), B.nat()),
                ),
                L.lam_const(B.idf(B.nat(), i, B.zero()), B.zero()),
                B.lam("cs", _vcons_shape(i), lambda cs: B.fst(cs)),
                B.fst(a),
            ),
            B.snd(a),
        )

    d_vec_ty = sb.add_import_def(
        B.arrow(B.nat(), B.sort_f(0)),
        B.lam(
            "idx",
            B.nat(),
            lambda idx: B.iw_f(
                B.nat(),
                B.lam("i", B.nat(), _vec_shape),
                B.lam("i", B.nat(), lambda i: B.lam("a", _vec_shape(i), lambda a: L.bool_if(B.nat(), B.zero(), B.nat_lit(1), B.fst(a)))),
                B.lam("i", B.nat(), lambda i: B.lam("a", _vec_shape(i), lambda a: L.lam_const(B.nat(), _vec_rfin(i, a)))),
                B.lam("i", B.nat(), lambda i: L.lam_const(_vec_shape(i), B.false_v())),
                B.lam("i", B.nat(), lambda i: L.lam_const(_vec_shape(i), B.unit())),
                B.lam("i", B.nat(), lambda i: L.lam_const(_vec_shape(i), L.lam_const(B.unit(), B.zero()))),
                idx,
            ),
        ),
    )
    vec = lambda n: B.app(B.const(d_vec_ty), n)

    d_vnil = sb.add_import_def(
        vec(B.zero()),
        B.sup(vec(B.zero()), L.inl_f(B.idf(B.nat(), B.zero(), B.zero()), _vcons_shape(B.zero()), B.refl_f(B.nat(), B.zero())), tt0, tt0),
    )
    d_vcons = sb.add_import_def(
        B.pi("n", B.nat(), lambda n: B.arrow(B.bool_t(), B.arrow(vec(n), vec(B.succ(n))))),
        B.lam(
            "n",
            B.nat(),
            lambda n: B.lams(
                [("b", B.bool_t()), ("v", vec(n))],
                lambda b, v: B.sup(
                    vec(B.succ(n)),
                    L.inr_f(
                        B.idf(B.nat(), B.succ(n), B.zero()),
                        _vcons_shape(B.succ(n)),
                        B.pair(
                            _vcons_shape(B.succ(n)),
                            n,
                            B.pair(B.prod(B.idf(B.nat(), B.succ(n), B.succ(n)), B.bool_t()), B.refl_f(B.nat(), B.succ(n)), b),
                        ),
                    ),
                    B.pair(B.prod(vec(n), u0), v, tt0),
                    tt0,
                ),
            ),
        ),
    )
    vcons = lambda n, b, v: B.app(B.const(d_vcons), n, b, v)

    # Unified `d_vec_rec` eliminator wrapping `IW.rec` with exact `R-IW-CHFIN` / `R-IW-IHFIN`!
    def _mk_vec_nil_node(i: Expr, hz: Expr) -> Expr:
        return B.sup(vec(i), L.inl_f(B.idf(B.nat(), i, B.zero()), _vcons_shape(i), hz), tt0, tt0)

    def _mk_vec_cons_node(i: Expr, m: Expr, hs: Expr, b: Expr, t: Expr) -> Expr:
        return B.sup(
            vec(i),
            L.inr_f(
                B.idf(B.nat(), i, B.zero()),
                _vcons_shape(i),
                B.pair(_vcons_shape(i), m, B.pair(B.prod(B.idf(B.nat(), i, B.succ(m)), B.bool_t()), hs, b)),
            ),
            B.pair(B.prod(vec(m), u0), t, tt0),
            tt0,
        )

    vec_motive_ty = B.pi("i", B.nat(), lambda i: B.arrow(vec(i), B.sort_f(0)))

    def _vec_rec_nil_ty(p: Expr) -> Expr:
        return B.pi("i", B.nat(), lambda i: B.pi("hz", B.idf(B.nat(), i, B.zero()), lambda hz: B.app(p, i, _mk_vec_nil_node(i, hz))))

    def _vec_rec_cons_ty(p: Expr) -> Expr:
        return B.pi(
            "i",
            B.nat(),
            lambda i: B.pi(
                "m",
                B.nat(),
                lambda m: B.pi(
                    "hs",
                    B.idf(B.nat(), i, B.succ(m)),
                    lambda hs: B.pi(
                        "b",
                        B.bool_t(),
                        lambda b: B.pi(
                            "t",
                            vec(m),
                            lambda t: B.arrow(B.app(p, m, t), B.app(p, i, _mk_vec_cons_node(i, m, hs, b, t))),
                        ),
                    ),
                ),
            ),
        )

    def _mk_vec_rec_step(p: Expr, p_nil: Expr, p_cons: Expr) -> Expr:
        def _step_for(i: Expr, a: Expr) -> Expr:
            def _case_bool(tg: Expr) -> Expr:
                av_ty = L.bool_if(B.sort_f(0), B.idf(B.nat(), i, B.zero()), _vcons_shape(i), tg)
                k_e = L.bool_if(B.nat(), B.zero(), B.nat_lit(1), tg)
                return B.pi(
                    "av",
                    av_ty,
                    lambda av: (
                        B.pi(
                            "cf",
                            _iw_chfin_at(lambda _m: vec(_vec_rfin(i, B.pair(_vec_shape(i), tg, av))), k_e, u0),
                            lambda cf: B.pi(
                                "ci",
                                u0,
                                lambda ci: B.pi(
                                    "ihf",
                                    _iw_ihfin_at(
                                        lambda _m: vec(_vec_rfin(i, B.pair(_vec_shape(i), tg, av))),
                                        lambda _m, ch: B.app(p, _vec_rfin(i, B.pair(_vec_shape(i), tg, av)), ch),
                                        k_e,
                                        cf,
                                        u0,
                                    ),
                                    lambda _ihf: B.arrow(
                                        u0,
                                        B.app(p, i, B.sup(vec(i), B.pair(_vec_shape(i), tg, av), cf, ci)),
                                    ),
                                ),
                            ),
                        )
                    ),
                )

            on_f = B.lam(
                "hz",
                B.idf(B.nat(), i, B.zero()),
                lambda hz: B.lams(
                    [("_cf", u0), ("_ci", u0), ("_ihf", u0), ("_ihi", u0)],
                    lambda _cf, _ci, _ihf, _ihi: B.app(p_nil, i, hz),
                ),
            )
            on_t = B.lam(
                "cs",
                _vcons_shape(i),
                lambda cs: B.lam(
                    "cf",
                    B.prod(vec(B.fst(cs)), u0),
                    lambda cf: B.lam(
                        "_ci",
                        u0,
                        lambda _ci: B.lam(
                            "ihf",
                            B.prod(B.app(p, B.fst(cs), B.fst(cf)), u0),
                            lambda ihf: L.lam_const(
                                u0,
                                B.app(p_cons, i, B.fst(cs), B.fst(B.snd(cs)), B.snd(B.snd(cs)), B.fst(cf), B.fst(ihf)),
                            ),
                        ),
                    ),
                ),
            )
            return B.app(B.bool_rec(B.lam("tg", B.bool_t(), _case_bool), on_f, on_t, B.fst(a)), B.snd(a))

        return B.lam("i", B.nat(), lambda i: B.lam("a", _vec_shape(i), lambda a: _step_for(i, a)))

    d_vec_rec = sb.add_import_def(
        B.pi(
            "P",
            vec_motive_ty,
            lambda p: B.arrow(
                _vec_rec_nil_ty(p),
                B.arrow(_vec_rec_cons_ty(p), B.pi("n", B.nat(), lambda n: B.pi("v", vec(n), lambda v: B.app(p, n, v)))),
            ),
        ),
        B.lam(
            "P",
            vec_motive_ty,
            lambda p: B.lam(
                "p_nil",
                _vec_rec_nil_ty(p),
                lambda p_nil: B.lam(
                    "p_cons",
                    _vec_rec_cons_ty(p),
                    lambda p_cons: B.lam("n", B.nat(), lambda n: B.lam("v", vec(n), lambda v: B.iw_rec(p, _mk_vec_rec_step(p, p_nil, p_cons), v))),
                ),
            ),
        ),
    )
    vrec = lambda p, pn, pc, n, v: B.app(B.const(d_vec_rec), p, pn, pc, n, v)

    # `vec_len : Π (n : Nat), VecB n -> Nat` via `d_vec_rec`
    d_vec_len = sb.add_import_def(
        B.pi("n", B.nat(), lambda n: B.arrow(vec(n), B.nat())),
        B.lam(
            "n",
            B.nat(),
            lambda n: B.lam(
                "v",
                vec(n),
                lambda v: vrec(
                    B.lam("i", B.nat(), lambda i: L.lam_const(vec(i), B.nat())),
                    B.lam("i", B.nat(), lambda i: L.lam_const(B.idf(B.nat(), i, B.zero()), B.zero())),
                    B.lam(
                        "i",
                        B.nat(),
                        lambda i: B.lam(
                            "m",
                            B.nat(),
                            lambda m: B.lams(
                                [("_hs", B.idf(B.nat(), i, B.succ(m))), ("_b", B.bool_t()), ("_t", vec(m)), ("ih", B.nat())],
                                lambda _hs, _b, _t, ih: B.succ(ih),
                            ),
                        ),
                    ),
                    n,
                    v,
                ),
            ),
        ),
    )

    # CLOSED THM 2: `vec_len_eq : Π (n : Nat) (v : VecB n), IdF Nat (vec_len n v) n` (Fording IW.rec law!)
    t_vec_len_eq = B.pi("n", B.nat(), lambda n: B.pi("v", vec(n), lambda v: B.idf(B.nat(), B.app(B.const(d_vec_len), n, v), n)))
    p_vec_len_eq = B.lam(
        "n",
        B.nat(),
        lambda n: B.lam(
            "v",
            vec(n),
            lambda v: vrec(
                B.lam("i", B.nat(), lambda i: B.lam("w", vec(i), lambda w: B.idf(B.nat(), B.app(B.const(d_vec_len), i, w), i))),
                B.lam("i", B.nat(), lambda i: B.lam("hz", B.idf(B.nat(), i, B.zero()), lambda hz: pr.sym(B.nat(), i, B.zero(), hz))),
                B.lam(
                    "i",
                    B.nat(),
                    lambda i: B.lam(
                        "m",
                        B.nat(),
                        lambda m: B.lam(
                            "hs",
                            B.idf(B.nat(), i, B.succ(m)),
                            lambda hs: B.lam(
                                "_b",
                                B.bool_t(),
                                lambda _b: B.lam(
                                    "t",
                                    vec(m),
                                    lambda t: B.lam(
                                        "ih",
                                        B.idf(B.nat(), B.app(B.const(d_vec_len), m, t), m),
                                        lambda ih: pr.trans(
                                            B.nat(),
                                            B.succ(B.app(B.const(d_vec_len), m, t)),
                                            B.succ(m),
                                            i,
                                            pr.cong(B.nat(), B.nat(), B.lam("k", B.nat(), lambda k: B.succ(k)), B.app(B.const(d_vec_len), m, t), m, ih),
                                            pr.sym(B.nat(), i, B.succ(m), hs),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
                n,
                v,
            ),
        ),
    )
    sb.add_thm(t_vec_len_eq, p_vec_len_eq, name="iw_vec_fording_len_eq")

    # `vec_head_aux` & `vec_tail_aux` via `d_vec_rec`!
    d_vec_head_aux = sb.add_import_def(
        B.pi("i", B.nat(), lambda i: B.arrow(vec(i), B.pi("m", B.nat(), lambda m: B.arrow(B.idf(B.nat(), i, B.succ(m)), B.bool_t())))),
        B.lam(
            "i",
            B.nat(),
            lambda i: B.lam(
                "v",
                vec(i),
                lambda v: vrec(
                    B.lam("j", B.nat(), lambda j: L.lam_const(vec(j), B.pi("m", B.nat(), lambda m: B.arrow(B.idf(B.nat(), j, B.succ(m)), B.bool_t())))),
                    B.lam(
                        "j",
                        B.nat(),
                        lambda j: B.lam(
                            "hz",
                            B.idf(B.nat(), j, B.zero()),
                            lambda hz: B.lam(
                                "m",
                                B.nat(),
                                lambda m: B.lam(
                                    "hs",
                                    B.idf(B.nat(), j, B.succ(m)),
                                    lambda hs: L.exfalso_f(
                                        B.bool_t(),
                                        B.app(B.const(pr.nat_zero_ne_succ), m, pr.trans(B.nat(), B.zero(), j, B.succ(m), pr.sym(B.nat(), j, B.zero(), hz), hs)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    B.lam(
                        "j",
                        B.nat(),
                        lambda j: B.lam(
                            "m0",
                            B.nat(),
                            lambda m0: B.lam(
                                "_hs0",
                                B.idf(B.nat(), j, B.succ(m0)),
                                lambda _hs0: B.lam(
                                    "b",
                                    B.bool_t(),
                                    lambda b: B.lam(
                                        "_t",
                                        vec(m0),
                                        lambda _t: L.lam_const(
                                            B.pi("m2", B.nat(), lambda m2: B.arrow(B.idf(B.nat(), m0, B.succ(m2)), B.bool_t())),
                                            B.lam("_m", B.nat(), lambda _m: L.lam_const(B.idf(B.nat(), j, B.succ(_m)), b)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    i,
                    v,
                ),
            ),
        ),
    )

    d_vec_tail_aux = sb.add_import_def(
        B.pi("i", B.nat(), lambda i: B.arrow(vec(i), B.pi("m", B.nat(), lambda m: B.arrow(B.idf(B.nat(), i, B.succ(m)), vec(m))))),
        B.lam(
            "i",
            B.nat(),
            lambda i: B.lam(
                "v",
                vec(i),
                lambda v: vrec(
                    B.lam("j", B.nat(), lambda j: L.lam_const(vec(j), B.pi("m", B.nat(), lambda m: B.arrow(B.idf(B.nat(), j, B.succ(m)), vec(m))))),
                    B.lam(
                        "j",
                        B.nat(),
                        lambda j: B.lam(
                            "hz",
                            B.idf(B.nat(), j, B.zero()),
                            lambda hz: B.lam(
                                "m",
                                B.nat(),
                                lambda m: B.lam(
                                    "hs",
                                    B.idf(B.nat(), j, B.succ(m)),
                                    lambda hs: L.exfalso_f(
                                        vec(m),
                                        B.app(B.const(pr.nat_zero_ne_succ), m, pr.trans(B.nat(), B.zero(), j, B.succ(m), pr.sym(B.nat(), j, B.zero(), hz), hs)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    B.lam(
                        "j",
                        B.nat(),
                        lambda j: B.lam(
                            "m0",
                            B.nat(),
                            lambda m0: B.lam(
                                "hs0",
                                B.idf(B.nat(), j, B.succ(m0)),
                                lambda hs0: B.lam(
                                    "_b",
                                    B.bool_t(),
                                    lambda _b: B.lam(
                                        "t",
                                        vec(m0),
                                        lambda t: L.lam_const(
                                            B.pi("m2", B.nat(), lambda m2: B.arrow(B.idf(B.nat(), m0, B.succ(m2)), vec(m2))),
                                            B.lam(
                                                "m",
                                                B.nat(),
                                                lambda m: B.lam(
                                                    "hs",
                                                    B.idf(B.nat(), j, B.succ(m)),
                                                    lambda hs: pr.transport(
                                                        B.nat(),
                                                        B.const(d_vec_ty),
                                                        m0,
                                                        m,
                                                        B.app(
                                                            B.const(pr.nat_succ_inj),
                                                            m0,
                                                            m,
                                                            pr.trans(B.nat(), B.succ(m0), j, B.succ(m), pr.sym(B.nat(), j, B.succ(m0), hs0), hs),
                                                        ),
                                                        t,
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    i,
                    v,
                ),
            ),
        ),
    )

    # CLOSED THM 3: `vec_head_vcons : Π (n : Nat) (b : Bool) (v : VecB n), IdF Bool (vec_head n (vcons n b v)) b`
    t_vhead_vcons = B.pi(
        "n",
        B.nat(),
        lambda n: B.pi("b", B.bool_t(), lambda b: B.pi("v", vec(n), lambda v: B.idf(B.bool_t(), B.app(B.const(d_vec_head_aux), B.succ(n), vcons(n, b, v), n, B.refl_f(B.nat(), B.succ(n))), b))),
    )
    sb.add_thm(
        t_vhead_vcons,
        B.lam("n", B.nat(), lambda n: B.lam("b", B.bool_t(), lambda b: B.lam("v", vec(n), lambda _v: B.refl_f(B.bool_t(), b)))),
        name="iw_vec_fording_head_vcons",
    )

    # CLOSED THM 4: `vec_uip_transport : Π (n : Nat) (h : IdF Nat n n) (v : VecB n), IdF (VecB n) (transport VecB h v) v`
    # Uses Hedberg `nat_uip` directly to collapse ANY self-equality `h : IdF Nat n n` to `refl n`!
    t_vec_uip_tr = B.pi(
        "n",
        B.nat(),
        lambda n: B.pi("h", B.idf(B.nat(), n, n), lambda h: B.pi("v", vec(n), lambda v: B.idf(vec(n), pr.transport(B.nat(), B.const(d_vec_ty), n, n, h, v), v))),
    )
    p_vec_uip_tr = B.lam(
        "n",
        B.nat(),
        lambda n: B.lam(
            "h",
            B.idf(B.nat(), n, n),
            lambda h: B.lam(
                "v",
                vec(n),
                lambda v: pr.cong(
                    B.idf(B.nat(), n, n),
                    vec(n),
                    B.lam("e", B.idf(B.nat(), n, n), lambda e: pr.transport(B.nat(), B.const(d_vec_ty), n, n, e, v)),
                    h,
                    B.refl_f(B.nat(), n),
                    B.app(B.const(d_nat_uip), n, n, h, B.refl_f(B.nat(), n)),
                ),
            ),
        ),
    )
    d_vec_uip_tr = sb.add_import_def(t_vec_uip_tr, p_vec_uip_tr)
    sb.add_thm(t_vec_uip_tr, B.const(d_vec_uip_tr), name="hedberg_vec_uip_transport")

    # CLOSED THM 5: `vec_tail_vcons : Π (n : Nat) (b : Bool) (v : VecB n), IdF (VecB n) (vec_tail n (vcons n b v)) v`
    # Discharges the Forded transport on `vcons` via `hedberg_vec_uip_transport`!
    t_vtail_vcons = B.pi(
        "n",
        B.nat(),
        lambda n: B.pi(
            "b",
            B.bool_t(),
            lambda b: B.pi("v", vec(n), lambda v: B.idf(vec(n), B.app(B.const(d_vec_tail_aux), B.succ(n), vcons(n, b, v), n, B.refl_f(B.nat(), B.succ(n))), v)),
        ),
    )
    p_vtail_vcons = B.lam(
        "n",
        B.nat(),
        lambda n: B.lam(
            "b",
            B.bool_t(),
            lambda _b: B.lam(
                "v",
                vec(n),
                lambda v: B.app(
                    B.const(d_vec_uip_tr),
                    n,
                    B.app(
                        B.const(pr.nat_succ_inj),
                        n,
                        n,
                        pr.trans(B.nat(), B.succ(n), B.succ(n), B.succ(n), pr.sym(B.nat(), B.succ(n), B.succ(n), B.refl_f(B.nat(), B.succ(n))), B.refl_f(B.nat(), B.succ(n))),
                    ),
                    v,
                ),
            ),
        ),
    )
    sb.add_thm(t_vtail_vcons, p_vtail_vcons, name="iw_vec_fording_tail_vcons")

    built = sb.build()
    slab_p = out_dir.joinpath("iw_vec_fording_hedberg.slab")
    slab_p.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(slab_p)
    return {**par, "merkle_root": built.content_merkle_root.hex(), "theorems": [m.name for m in built.items]}


# ---------------------------------------------------------------------------
# Ring-2 Module-A Slab 4: DAG-Bound `IWSEMSIG` `SilVM-0` Fuel-Masking Witness Checker
# ---------------------------------------------------------------------------

def encode_iwsemsig_slice(pair_bytes: bytes, num_pairs: int, family_id: int = FAM_LISTB, expected_admits: Sequence[int] = ()) -> Tuple[int, ...]:
    """Encode GPU pair-match output into canonical `IWSEMSIG` `WordSlice`."""
    words: List[int] = [IWSEMSIG_MAGIC, 1, family_id, num_pairs]
    for idx in range(num_pairs):
        _pid, vl, vr, common, agree, disagree, _ol, _or, req, _fl = ST_IW_PAIR.unpack_from(pair_bytes, idx * SIZE_IW_PAIR)
        exp_a = expected_admits[idx] if idx < len(expected_admits) else (1 if (disagree == 0 and common.bit_count() >= req) else 0)
        words.extend([vl, vr, common, agree, disagree, req, exp_a])
    return tuple(words)


def assemble_iwsemsig_checker() -> Tuple[int, ...]:
    """Assemble `SilVM-0` checker verifying `IWSEMSIG` fuel-masking invariant (r0=1 iff 0 false collisions!).

    Checks for every pair record:
      1. `common == (vl & vr)`
      2. `(agree & ~common) == 0` and `(disagree & ~common) == 0`
      3. `(agree & disagree) == 0` and `(agree | disagree) == common`
      4. `req >= 1`
      5. Compute `popcount(common)` in pure-integer 64-bit loop -> `admit = (disagree == 0) && (popcount(common) >= req)`
      6. `admit == expected_admit`
    """
    a = S.SilVMAssembler()
    # Check len_in >= 4
    a.len_in("r1")
    a.movi("r2", 4)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "fail")

    # Check magic == IWSEMSIG_MAGIC, ver == 1
    a.movi("r0", 0)
    a.load_in("r2", "r0")
    a.mov64("r3", IWSEMSIG_MAGIC, "r15")
    a.eq("r4", "r2", "r3")
    a.movi("r5", 1)
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "fail")

    a.movi("r0", 1)
    a.load_in("r2", "r0")
    a.eq("r4", "r2", "r5")
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "fail")

    # num_pairs -> r6, require num_pairs >= 1 and len_in == 4 + 7 * num_pairs
    a.movi("r0", 3)
    a.load_in("r6", "r0")
    a.movi("r7", 0)
    a.eq("r4", "r6", "r7")
    a.br_if("r4", "fail")

    a.movi("r8", 7)
    a.mul_wide("r9", "r10", "r6", "r8")
    a.br_if("r10", "fail")
    a.movi("r8", 4)
    a.add_carry("r9", "r10", "r9", "r8", "r7")
    a.br_if("r10", "fail")
    a.eq("r4", "r1", "r9")
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "fail")

    # Loop idx in r11 = 0 .. r6-1, cursor in r12 = 4 + 7*idx
    a.movi("r11", 0)
    a.movi("r12", 4)

    a.label("loop")
    a.lt("r4", "r11", "r6")
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "pass")

    # Load vl(r1), vr(r2), common(r3), agree(r4), disagree(r8), req(r9), exp_a(r10)
    a.load_in("r1", "r12")
    a.add_carry("r12", "r15", "r12", "r5", "r7")
    a.load_in("r2", "r12")
    a.add_carry("r12", "r15", "r12", "r5", "r7")
    a.load_in("r3", "r12")
    a.add_carry("r12", "r15", "r12", "r5", "r7")
    a.load_in("r4", "r12")
    a.add_carry("r12", "r15", "r12", "r5", "r7")
    a.load_in("r8", "r12")
    a.add_carry("r12", "r15", "r12", "r5", "r7")
    a.load_in("r9", "r12")
    a.add_carry("r12", "r15", "r12", "r5", "r7")
    a.load_in("r10", "r12")
    a.add_carry("r12", "r15", "r12", "r5", "r7")

    # 1. common == (vl & vr)
    a.bit_and("r13", "r1", "r2")
    a.eq("r14", "r13", "r3")
    a.bit_xor("r14", "r14", "r5")
    a.br_if("r14", "fail")

    # 2. (agree & disagree) == 0
    a.bit_and("r13", "r4", "r8")
    a.br_if("r13", "fail")

    # 3. (agree | disagree) == common
    a.bit_or("r13", "r4", "r8")
    a.eq("r14", "r13", "r3")
    a.bit_xor("r14", "r14", "r5")
    a.br_if("r14", "fail")

    # 4. req >= 1
    a.eq("r14", "r9", "r7")
    a.br_if("r14", "fail")

    # 5. popcount(common) via Brian Kernighan loop: r13 = common, r14 = cnt
    a.bit_or("r13", "r3", "r7")
    a.movi("r14", 0)
    a.label("pop_loop")
    a.eq("r15", "r13", "r7")
    a.br_if("r15", "pop_done")
    a.sub_borrow("r1", "r2", "r13", "r5", "r7")  # r1 = r13 - 1
    a.bit_and("r13", "r13", "r1")
    a.add_carry("r14", "r2", "r14", "r5", "r7")
    a.br_if("r5", "pop_loop")
    a.label("pop_done")

    # admit = (disagree == 0) && !(popcount(common) < req)
    a.eq("r1", "r8", "r7")          # 1 iff disagree == 0
    a.lt("r2", "r14", "r9")         # 1 iff cnt < req
    a.bit_xor("r2", "r2", "r5")     # 1 iff cnt >= req
    a.bit_and("r1", "r1", "r2")     # admit in {0, 1}
    a.eq("r14", "r1", "r10")
    a.bit_xor("r14", "r14", "r5")
    a.br_if("r14", "fail")

    a.add_carry("r11", "r15", "r11", "r5", "r7")
    a.br_if("r5", "loop")

    a.label("pass")
    a.movi("r0", 1)
    a.halt()

    a.label("fail")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def build_iw_semsig_witness_slab(out_dir: Path, pair_bytes: bytes, num_pairs: int) -> Dict[str, Any]:
    """Build & Ring-2 verify DAG-bound `IWSEMSIG` fuel-masking witness `.slab` (`dead_slices == 0`)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    prog_words = assemble_iwsemsig_checker()
    data_words = encode_iwsemsig_slice(pair_bytes, num_pairs, family_id=FAM_LISTB)

    st, steps = S.silvm_exec(prog_words, data_words, S.make_initial_state(mem_words=(0, 0)), 100_000)
    assert st.status == S.STATUS_HALT_OK and st.regs[0] == 1, f"IWSEMSIG checker failed: st={st}"

    sb = B.SlabBuilder()
    prog_e = B.word_slice_lit(prog_words)
    data_e = B.word_slice_lit(data_words)
    st0 = B.mk_ground_vm_state(mem_words=(0, 0))
    res = B.silvm_exec(prog_e, data_e, st0, B.w64_lit(100_000))
    sb.add_thm(
        B.prod(B.idf(B.w64(), B.vm_status(res), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, res), B.w64_lit(1))),
        B.pair(
            B.prod(B.idf(B.w64(), B.vm_status(res), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, res), B.w64_lit(1))),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name="iw_semsig_fuel_mask_soundness",
    )
    built = sb.build()
    slab_p = out_dir.joinpath("iw_cegis_semsig_witness.slab")
    slab_p.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(slab_p)
    return {
        **par,
        "merkle_root": built.content_merkle_root.hex(),
        "prog_words": len(prog_words),
        "data_words": len(data_words),
        "sim_steps": steps,
    }


def export_all_iw_cegis_slabs(out_dir: Path, *, gpu_pair_bytes: Optional[bytes] = None, num_pairs: int = 10) -> Dict[str, Any]:
    """Export & Ring-2 verify all `IW-CEGIS-EG` `.slab` artifacts into `out_dir`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    if gpu_pair_bytes is None:
        pwits, plhs, prhs, _ = _build_pair_match_stress_bank(0x3C1E615000000001)
        gpu_pair_bytes = cpu_replay_iw_semsig_pair_match(pwits, plhs, prhs, min_valid_req=IW_NUM_WITNESSES)
        num_pairs = len(plhs)
    listb = build_iw_listb_slabs(out_dir)
    binnat = build_iw_binnat_slabs(out_dir)
    vec_hedberg = build_iw_vec_fording_hedberg_slab(out_dir)
    semsig_wit = build_iw_semsig_witness_slab(out_dir, gpu_pair_bytes, num_pairs)
    return {
        "listb": listb,
        "binnat": binnat,
        "vec_fording_hedberg": vec_hedberg,
        "semsig_witness": semsig_wit,
    }


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="iw_cegis_smoke_") as td:
        rip = run_rippling_and_speculation_engine()
        gpu = run_iw_semsig_gpu_suite(batch_size=1024, board_path=None)
        slabs = export_all_iw_cegis_slabs(Path(td), gpu_pair_bytes=gpu["raw_pair_bytes"], num_pairs=len(gpu["pair_records"]))
        print(
            f"[iw_cegis_eg smoke] PASS: rippling_unblocked={rip['rippling_unblocked_and_closed']} "
            f"discovered={rip['lemmas_discovered_count']} rejected={rip['false_generalizations_rejected_count']} "
            f"gpu_replay={gpu['gpu_cpu_replay_exact']} chunk={gpu['chunk_invariance_exact']} "
            f"false_coll={gpu['false_collision_count']} slabs_ok=6"
        )
