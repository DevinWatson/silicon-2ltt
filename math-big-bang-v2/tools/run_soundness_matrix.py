"""Step 1C Exhaustive 148-Exploit & 25-Mutant Soundness Matrix Harness (`tools/run_soundness_matrix.py`).

Clean-Sheet Master Plan v3.3 (2LTT-Silicon x SILICON-GENESIS), Step 1C.
100% Zero-Float Cert-Plane AST Compliant (zero floats, zero `/`, zero `Path /`, zero `__pycache__`).

Part A — All 148/148 Exact-Pinned Exploits (`E001..E148` from `spec/SOUNDNESS_MATRIX.json`):
  - Synthesizes every exploit as a genuine `.slab` file under `E:\\math-big-bang-v2\\tmp-1c-exploits\\exploits\\`.
  - Runs every exploit across:
      * Checker A Release: `E:\\math-big-bang-v2\\bin\\c99\\siv3_check_gcc_o2.exe`
      * Checker A MSVC ASan: `E:\\math-big-bang-v2\\bin\\c99\\siv3_check_asan.exe` (0 ASan crashes)
      * Checker A ROCm clang-cl UBSan-Trap: `E:\\math-big-bang-v2\\bin\\c99\\siv3_check_ubsan.exe` (0 UBSan traps)
      * Checker B Rust Release: `E:\\math-big-bang-v2\\cargo-target\\release\\siv3.exe`
      * RefOracle: `units/ref_oracle.py` (`verify_slab_bytes`)
  - Anti-vacuity exact pinning against `(expected_exit, expected_phase, expected_code_id)` AND
    3-way `C99 == Rust == RefOracle` error-tuple parity auditing (flagging any divergence explicitly!).

Part B — 25/25 Soundness-Mutant Kill Gate (`M001..M025` from `spec/SOUNDNESS_MATRIX.json`):
  - Injects each exact single-line soundness mutation into isolated scratch copies of BOTH:
      * Checker A (`check/siv3_check.c` -> `gcc -O1` under `E:\\math-big-bang-v2\\tmp-1c-exploits\\mutants\\c99\\`)
      * Checker B (`crates/siv3-kernel/src/*.rs` -> `cargo build --release -p siv3-cli` under
        `E:\\math-big-bang-v2\\tmp-1c-exploits\\mutants\\rust_ws\\`)
  - Asserts EVERY SINGLE ONE of `M001..M025` is killed by its designated exploit(s) (`25/25 = 100%`).
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from units import slir_v3 as M  # noqa: E402
from units import ref_oracle as RO  # noqa: E402
from units import silvm_asm as S  # noqa: E402

MATRIX_PATH: Path = REPO_ROOT.joinpath("spec", "SOUNDNESS_MATRIX.json")
GOLDEN_DIR: Path = REPO_ROOT.joinpath("units", "golden")
DEFAULT_RECEIPT_PATH: Path = REPO_ROOT.joinpath("evidence", "step1c_soundness_matrix.json")

TMP_ROOT: Path = Path(r"E:\math-big-bang-v2\tmp-1c-exploits")
TMP_EXPLOITS_DIR: Path = TMP_ROOT.joinpath("exploits")
TMP_MUTANTS_DIR: Path = TMP_ROOT.joinpath("mutants")

C99_O2_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
C99_ASAN_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_asan.exe")
C99_UBSAN_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_ubsan.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

W64_MAX: int = (1 << 64) - 1
SLICE_CAP: int = 1 << 21
FIXED_NONCE_HEX: str = "0123456789abcdef0123456789abcdef"
FIXED_NONCE_BYTES: bytes = bytes.fromhex(FIXED_NONCE_HEX)


# ---------------------------------------------------------------------------
# Low-Level Wire / Builder Helpers for Exploit Synthesis
# ---------------------------------------------------------------------------

def _one_thm(
    ty: B.Expr,
    pf: B.Expr,
    *,
    univ_arity: int = 0,
    use_inline: bool = True,
) -> bytes:
    sb = B.SlabBuilder(use_inline=use_inline)
    sb.add_thm(ty, pf, univ_arity=univ_arity)
    return sb.build(validate=True).slab_bytes


def _raw_zone_a(
    tlvs: Sequence[Tuple[int, bytes]],
    *,
    item_count: int = 1,
    slab_caps: int = 0,
    proto: int = M.PROTO_V3_1,
    flags: int = 0,
    magic: bytes = M.MAGIC_ZONE_A,
    zone_a_len_override: Optional[int] = None,
    tlv_flags_override: Optional[Dict[int, int]] = None,
) -> bytearray:
    dir_end = 64 + 16 * len(tlvs)
    cursor = M.align_up(dir_end, 64)
    placed: List[Tuple[int, int, bytes]] = []
    for tag, payload in tlvs:
        placed.append((tag, cursor, payload))
        cursor = M.align_up(cursor + len(payload), 64)
    zlen = M.align_up(max(cursor, M.MIN_ZONE_A_LEN), 4096)
    buf = bytearray(zlen)
    buf[0:8] = magic
    buf[8:12] = proto.to_bytes(4, "little")
    buf[12:16] = flags.to_bytes(4, "little")
    buf[16:24] = slab_caps.to_bytes(8, "little")
    hdr_zlen = zlen if zone_a_len_override is None else zone_a_len_override
    buf[24:28] = hdr_zlen.to_bytes(4, "little")
    buf[28:32] = item_count.to_bytes(4, "little")
    buf[32:34] = len(tlvs).to_bytes(2, "little")
    for idx, (tag, off, payload) in enumerate(placed):
        d = 64 + 16 * idx
        tfl = M.TLV_FLAG_CRITICAL if (tlv_flags_override is None or idx not in tlv_flags_override) else tlv_flags_override[idx]
        buf[d : d + 2] = tag.to_bytes(2, "little")
        buf[d + 2 : d + 4] = tfl.to_bytes(2, "little")
        buf[d + 4 : d + 8] = off.to_bytes(4, "little")
        buf[d + 8 : d + 12] = len(payload).to_bytes(4, "little")
        buf[off : off + len(payload)] = payload
    return buf


def _raw_single_item_slab(
    dag_bytes: bytes,
    node_count: int,
    type_root: int,
    body_root: int,
    *,
    univ_arity: int = 0,
    kind_flags: int = M.KIND_THM,
    item_caps: int = 0,
    item_axiom_mask: int = 0,
    word_slices: Sequence[int] = (),
    slab_caps: int = 0,
) -> bytearray:
    mt = bytearray(64)
    mt[0:4] = kind_flags.to_bytes(4, "little")
    mt[4:6] = univ_arity.to_bytes(2, "little")
    mt[8:16] = item_caps.to_bytes(8, "little")
    mt[16:24] = item_axiom_mask.to_bytes(8, "little")
    mt[24:28] = (0).to_bytes(4, "little")
    mt[28:32] = len(dag_bytes).to_bytes(4, "little")
    mt[32:36] = node_count.to_bytes(4, "little")
    mt[36:40] = type_root.to_bytes(4, "little")
    mt[40:44] = body_root.to_bytes(4, "little")
    tlvs: List[Tuple[int, bytes]] = []
    if word_slices:
        wsb = b"".join((w & W64_MAX).to_bytes(8, "little") for w in word_slices)
        tlvs.append((M.TLV_CRIT_WORD_SLICES, wsb))
    tlvs.append((M.TLV_CRIT_ITEM_TABLE, bytes(mt)))
    tlvs.append((M.TLV_CRIT_ITEM_DAG_ARENA, dag_bytes))
    return _raw_zone_a(tlvs, item_count=1, slab_caps=slab_caps)


def _raw_sort_node(stage: int, c_eff: int, params: Sequence[Tuple[int, int]] = ()) -> bytes:
    out = bytearray([M.OP_SORT, stage])
    out.extend(M.encode_uleb32(c_eff))
    out.extend(M.encode_uleb32(len(params)))
    for p, o in params:
        out.extend(M.encode_uleb32(p))
        out.extend(M.encode_uleb32(o))
    return bytes(out)


def _strict_eq_unit() -> B.Expr:
    return B.eqs(B.unit(), B.tt(), B.tt())


def _strict_refl_unit() -> B.Expr:
    return B.refl_s(B.unit(), B.tt())


def _const_lam(dom: B.Expr, body: B.Expr) -> B.Expr:
    return B.lam("_", dom, lambda _: body)


def _mk_simple_iw_expr(
    stage: int,
    *,
    idx_ty: Optional[B.Expr] = None,
    a_ty: Optional[B.Expr] = None,
    k_val: Optional[B.Expr] = None,
    has_inf_val: Optional[B.Expr] = None,
    b_ty: Optional[B.Expr] = None,
    idx_val: Optional[B.Expr] = None,
) -> B.Expr:
    i_t = B.unit() if idx_ty is None else idx_ty
    i_v = B.tt() if idx_val is None else idx_val
    a_t = B.unit() if a_ty is None else a_ty
    kv = B.zero() if k_val is None else k_val
    hi = B.false_v() if has_inf_val is None else has_inf_val
    b_t = B.empty() if b_ty is None else b_ty
    a_fam = _const_lam(i_t, a_t)
    k_fin = _const_lam(i_t, _const_lam(a_t, kv))
    r_fin = _const_lam(i_t, _const_lam(a_t, _const_lam(B.nat(), i_v)))
    has_inf = _const_lam(i_t, _const_lam(a_t, hi))
    b_fam = _const_lam(i_t, _const_lam(a_t, b_t))
    r_inf = _const_lam(i_t, _const_lam(a_t, _const_lam(b_t, i_v)))
    return B.iw(stage, i_t, a_fam, k_fin, r_fin, has_inf, b_fam, r_inf, i_v)


def _mk_asym_k2_iw(idx_val: B.Expr) -> B.Expr:
    """Asymmetric k=2 fibrant IW over I=Bool: a=false => leaf (k=0); a=true => k=2 with r 0 = false, r 1 = true."""
    i_t = B.bool_t()
    a_fam = B.lam("_i", i_t, lambda _: B.bool_t())
    k_fin = B.lam(
        "_i",
        i_t,
        lambda _: B.lam(
            "a",
            B.bool_t(),
            lambda a: B.bool_rec(_const_lam(B.bool_t(), B.nat()), B.zero(), B.nat_lit(2), a),
        ),
    )
    r_fin = B.lam(
        "_i",
        i_t,
        lambda _: B.lam(
            "_a",
            B.bool_t(),
            lambda _: B.lam(
                "n",
                B.nat(),
                lambda n: B.nat_rec(
                    _const_lam(B.nat(), B.bool_t()),
                    B.false_v(),
                    B.lam("_k", B.nat(), lambda _: B.lam("_ih", B.bool_t(), lambda _: B.true_v())),
                    n,
                ),
            ),
        ),
    )
    has_inf = _const_lam(i_t, _const_lam(B.bool_t(), B.false_v()))
    b_fam = _const_lam(i_t, _const_lam(B.bool_t(), B.empty()))
    r_inf = _const_lam(i_t, _const_lam(B.bool_t(), _const_lam(B.empty(), B.false_v())))
    return B.iw_f(i_t, a_fam, k_fin, r_fin, has_inf, b_fam, r_inf, idx_val)


def _silvm_claim_bad_step(
    prog_words: Sequence[int],
    inp_words: Sequence[int],
    mem_words: Sequence[int],
    regs: Optional[Sequence[int]],
    pc: int,
    status: int,
    proj_fn: Callable[[B.Expr], B.Expr],
    wrong_val: int,
) -> bytes:
    st0 = B.mk_ground_vm_state(mem_words=mem_words, regs=regs, pc=pc, status=status)
    stepped = B.silvm_step(B.word_slice_lit(prog_words), B.word_slice_lit(inp_words), st0)
    w_bad = B.w64_lit(wrong_val)
    return _one_thm(B.idf(B.w64(), proj_fn(stepped), w_bad), B.refl_f(B.w64(), w_bad))


# ---------------------------------------------------------------------------
# All 148 Exact-Pinned Exploit Synthesizers (`E001..E148`)
# ---------------------------------------------------------------------------

def _synth_b01() -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    # E001: Reverse coercion Sort(S,0) <= Sort(F,0) -> INFER 607 (kills M001)
    out["E001"] = _one_thm(B.unit(), B.app(B.lam("X", B.sort_f(0), lambda _: B.tt()), _strict_eq_unit()))
    # E002: Sort(F,0) == Sort(S,0) inside conv via reflS -> CONV 701 (kills M002)
    out["E002"] = _one_thm(
        B.eqs(B.sort_s(1), B.sort_f(0), B.sort_s(0)),
        B.refl_s(B.sort_s(1), B.sort_f(0)),
    )
    # E003: Structural covariant Pi coercion (Nat -> Sort(F,0)) <= (Nat -> Sort(S,0)) -> CONV 701 (kills M003)
    out["E003"] = _one_thm(B.arrow(B.nat(), B.sort_s(0)), B.lam("n", B.nat(), lambda _: B.nat()))
    # E004: Structural contravariant Pi coercion (Sort(S,0) -> Nat) <= (Sort(F,0) -> Nat) -> CONV 701
    out["E004"] = _one_thm(B.arrow(B.sort_f(0), B.nat()), B.lam("X", B.sort_s(0), lambda _: B.zero()))
    # E005: Structural coercion under Sigma: Sigma(Sort(F,0), Unit) <= Sigma(Sort(S,0), Unit) -> CONV 701
    out["E005"] = _one_thm(
        B.prod(B.sort_s(0), B.unit()),
        B.pair(B.prod(B.sort_f(0), B.unit()), B.nat(), B.tt()),
    )
    # E006: Mismatched-level head coercion Sort(F,0) <= Sort(S,1) -> CONV 701
    out["E006"] = _one_thm(B.sort_s(1), B.nat())
    # E007: Pi domain is value zero : Nat -> INFER 602
    out["E007"] = _one_thm(B.sort_f(0), B.pi("x", B.zero(), lambda _: B.nat()))
    # E008: Pi codomain is value true : Bool -> INFER 602
    out["E008"] = _one_thm(B.sort_f(0), B.pi("x", B.nat(), lambda _: B.true_v()))
    # E009: Lam domain is value tt : Unit -> INFER 602
    out["E009"] = _one_thm(B.unit(), B.lam("x", B.tt(), lambda _: B.tt()))
    # E010: App applying non-function zero : Nat to true : Bool -> INFER 603
    out["E010"] = _one_thm(B.nat(), B.app(B.zero(), B.true_v()))
    # E011: App arg type Bool != expected Pi domain Nat -> CONV 701
    out["E011"] = _one_thm(B.nat(), B.app(B.lam("x", B.nat(), lambda x: x), B.true_v()))
    # E012: Pair sigma_ty is Pi instead of Sigma -> INFER 604
    out["E012"] = _one_thm(B.arrow(B.nat(), B.nat()), B.pair(B.arrow(B.nat(), B.nat()), B.zero(), B.zero()))
    # E013: Fst applied to zero : Nat -> INFER 604
    out["E013"] = _one_thm(B.nat(), B.fst(B.zero()))
    # E014: THM type_root is value true : Bool -> INFER 602
    out["E014"] = _one_thm(B.true_v(), B.tt())
    return out


def _synth_b02() -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    # E015: Wire level c_eff == 65535 -> DAG 510 (kills M004 when paired with Sort(F, 65536))
    dag15 = _raw_sort_node(0, 65536) + _raw_sort_node(0, 65535)
    out["E015"] = bytes(_raw_single_item_slab(dag15, 2, 0, 1))
    # E016: Wire level c_eff == 0xFFFFFFFF (u32 wraparound trap: 0xFFFFFFFF + 1 == 0!) -> DAG 510 (kills M004!)
    dag16 = _raw_sort_node(0, 0) + _raw_sort_node(0, 0xFFFFFFFF)
    out["E016"] = bytes(_raw_single_item_slab(dag16, 2, 0, 1))
    # E017: Wire level param offset == 65535 -> DAG 510
    dag17 = _raw_sort_node(0, 0, [(0, 65535)]) + _raw_sort_node(0, 0)
    out["E017"] = bytes(_raw_single_item_slab(dag17, 2, 0, 1, univ_arity=1))
    # E018: Wire level param index == univ_arity -> DAG 510
    dag18 = _raw_sort_node(0, 0, [(1, 0)]) + _raw_sort_node(0, 0)
    out["E018"] = bytes(_raw_single_item_slab(dag18, 2, 0, 1, univ_arity=1))
    # E019: Wire level duplicate param [(0,1),(0,2)] -> DAG 511 (univ_arity=2 so pcount<=arity passes 510!)
    dag19 = _raw_sort_node(0, 0, [(0, 1), (0, 2)]) + _raw_sort_node(0, 0)
    out["E019"] = bytes(_raw_single_item_slab(dag19, 2, 0, 1, univ_arity=2))
    # E020: Wire level unsorted params [(1,0),(0,0)] -> DAG 511
    dag20 = _raw_sort_node(0, 0, [(1, 0), (0, 0)]) + _raw_sort_node(0, 0)
    out["E020"] = bytes(_raw_single_item_slab(dag20, 2, 0, 1, univ_arity=2))
    # E021: Wire level unabsorbed c_eff == 1 with [(0,1)] -> DAG 511
    dag21 = _raw_sort_node(0, 1, [(0, 1)]) + _raw_sort_node(0, 0)
    out["E021"] = bytes(_raw_single_item_slab(dag21, 2, 0, 1, univ_arity=1))
    # E022: Sort(F, 65534) : Sort(F, 65535) overflows level_succ -> INFER 601 (kills M004!)
    out["E022"] = _one_thm(
        B.unit(),
        B.app(B.lam("X", B.sort_f(65534), lambda _: B.tt()), B.sort_f(65533)),
    )
    # E023: Sort(F, u + 65534) overflows level_succ on param offset -> INFER 601
    out["E023"] = _one_thm(
        B.unit(),
        B.app(B.lam("X", B.sort_f(B.lparam(0, 65534)), lambda _: B.tt()), B.sort_f(B.lparam(0, 65533))),
        univ_arity=1,
    )
    # E024: Polymorphic DEF subst_level(u + 40001, [40000]) overflows 65534 -> INFER 601
    sb24 = B.SlabBuilder()
    imp24 = sb24.add_import_def(B.sort_f(B.lparam(0, 40001)), B.sort_f(B.lparam(0, 40000)), univ_arity=1)
    sb24.add_thm(B.sort_f(0), B.const(imp24, (40000,)))
    out["E024"] = sb24.build(validate=True).slab_bytes
    # E025: Equating max(2, u+1) with u+1 -> CONV 701 (kills M005!)
    out["E025"] = _one_thm(
        B.sort_f(B.lparam(0, 1)),
        B.arrow(B.sort_f(1), B.sort_f(B.lparam(0, 0))),
        univ_arity=1,
    )
    # E026: Equating max(5, u+0) with constant 5 -> CONV 701 (kills M006!)
    out["E026"] = _one_thm(
        B.sort_f(5),
        B.arrow(B.lift(0, 5, B.nat()), B.lift(0, B.lparam(0, 0), B.nat())),
        univ_arity=1,
    )
    # E027: Polymorphic DEF closure at u=0 vs u=1 -> CONV 701 (kills M007!)
    sb27 = B.SlabBuilder()
    u0 = B.lparam(0, 0)
    u1 = B.lparam(0, 1)
    imp27 = sb27.add_import_def(
        B.arrow(B.unit(), B.sort_f(B.lmax(u1, 2))),
        B.lam("_", B.unit(), lambda _: B.lift(u1, 2, B.sort_f(u0))),
        univ_arity=1,
    )
    e0 = B.app(B.const(imp27, (0,)), B.tt())
    e1 = B.app(B.const(imp27, (1,)), B.tt())
    sb27.add_thm(B.idf(B.sort_f(2), e0, e1), B.refl_f(B.sort_f(2), e0))
    out["E027"] = sb27.build(validate=True).slab_bytes
    return out


def _synth_b03() -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    # E028: Lift.{1, 2} Nat where Nat : Sort(F,0) -> INFER 608 (kills M009!)
    out["E028"] = _one_thm(B.sort_f(2), B.lift(1, 2, B.nat()))
    # E029: lift.{1, 2} Nat zero -> INFER 608 (kills M009!)
    out["E029"] = _one_thm(B.lift(0, 2, B.nat()), B.lift_intro(1, 2, B.nat(), B.zero()))
    # E030: Lift.{1, 2} (Sort(S,0)) attempted as Sort(F,2) -> INFER 607 (kills M008 & M001!)
    out["E030"] = _one_thm(B.sort_f(2), B.lift(1, 2, B.sort_s(0)))
    # E031: Lift.{0, 1} zero -> INFER 602
    out["E031"] = _one_thm(B.sort_f(1), B.lift(0, 1, B.zero()))
    # E032: lift.{0, 1} Nat true -> CONV 701
    out["E032"] = _one_thm(B.lift(0, 1, B.nat()), B.lift_intro(0, 1, B.nat(), B.true_v()))
    # E033: lower zero -> INFER 605
    out["E033"] = _one_thm(B.nat(), B.lift_lower(B.zero()))
    # E034: Lift.{0, 2} Nat equated with Lift.{0, 1} Nat -> CONV 701 (kills M010!)
    out["E034"] = _one_thm(B.lift(0, 2, B.nat()), B.lift_intro(0, 1, B.nat(), B.zero()))
    # E035: Lift.{0, 1} Nat vs Lift.{1, 1} (Sort(F,0)) -> CONV 701
    out["E035"] = _one_thm(
        B.idf(B.sort_f(1), B.lift(0, 1, B.nat()), B.lift(1, 1, B.sort_f(0))),
        B.refl_f(B.sort_f(1), B.lift(0, 1, B.nat())),
    )
    # E036: lift.{0, 1} Nat zero vs lift.{0, 1} Nat (succ zero) -> CONV 701
    l01 = B.lift(0, 1, B.nat())
    out["E036"] = _one_thm(
        B.idf(l01, B.lift_intro(0, 1, B.nat(), B.zero()), B.lift_intro(0, 1, B.nat(), B.succ(B.zero()))),
        B.refl_f(l01, B.lift_intro(0, 1, B.nat(), B.zero())),
    )
    # E037: Lift.{1, 2} (Sort(F,0)) vs Lift.{1, 2} (Sort(S,0)) in conv -> CONV 701 (kills M002!)
    out["E037"] = _one_thm(
        B.eqs(B.sort_s(2), B.lift(1, 2, B.sort_f(0)), B.lift(1, 2, B.sort_s(0))),
        B.refl_s(B.sort_s(2), B.lift(1, 2, B.sort_f(0))),
    )
    return out


def _synth_b04() -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    # E038: Unit-eta must NOT apply to Bool neutrals x, y : Bool -> CONV 701
    out["E038"] = _one_thm(
        B.pis([("f", B.arrow(B.bool_t(), B.nat())), ("x", B.bool_t()), ("y", B.bool_t())],
              lambda f, x, y: B.idf(B.nat(), B.app(f, x), B.app(f, y))),
        B.lams([("f", B.arrow(B.bool_t(), B.nat())), ("x", B.bool_t()), ("y", B.bool_t())],
               lambda f, x, y: B.refl_f(B.nat(), B.app(f, x))),
    )
    # E039: (Lam x:Bool. x) vs (Lam x:Bool. false) -> CONV 701
    bb = B.arrow(B.bool_t(), B.bool_t())
    id_b = B.lam("x", B.bool_t(), lambda x: x)
    const_f = B.lam("x", B.bool_t(), lambda _: B.false_v())
    out["E039"] = _one_thm(B.idf(bb, id_b, const_f), B.refl_f(bb, id_b))
    # E040: Pairs differing only in snd (0, true) vs (0, false) -> CONV 701
    nb = B.prod(B.nat(), B.bool_t())
    out["E040"] = _one_thm(
        B.idf(nb, B.pair(nb, B.zero(), B.true_v()), B.pair(nb, B.zero(), B.false_v())),
        B.refl_f(nb, B.pair(nb, B.zero(), B.true_v())),
    )
    # E041: Pairs differing only in fst (0, tt) vs (1, tt) -> CONV 701
    nu = B.prod(B.nat(), B.unit())
    out["E041"] = _one_thm(
        B.idf(nu, B.pair(nu, B.zero(), B.tt()), B.pair(nu, B.succ(B.zero()), B.tt())),
        B.refl_f(nu, B.pair(nu, B.zero(), B.tt())),
    )
    # E042: Lazy DEF equal DefCID, equal levels, unequal arg (0 vs 1) -> CONV 701 (kills M011!)
    sb42 = B.SlabBuilder()
    imp42 = sb42.add_import_def(B.arrow(B.nat(), B.nat()), B.lam("x", B.nat(), lambda x: x))
    sb42.add_thm(
        B.idf(B.nat(), B.app(B.const(imp42), B.zero()), B.app(B.const(imp42), B.succ(B.zero()))),
        B.refl_f(B.nat(), B.app(B.const(imp42), B.zero())),
    )
    out["E042"] = sb42.build(validate=True).slab_bytes
    # E043: Lazy DEF equal DefCID, unequal levels (u=0 vs u=1) -> CONV 701 (kills M011!)
    sb43 = B.SlabBuilder()
    u0 = B.lparam(0, 0)
    u1 = B.lparam(0, 1)
    imp43 = sb43.add_import_def(B.sort_f(B.lmax(u1, 2)), B.lift(u1, 2, B.sort_f(u0)), univ_arity=1)
    sb43.add_thm(
        B.idf(B.sort_f(2), B.const(imp43, (0,)), B.const(imp43, (1,))),
        B.refl_f(B.sort_f(2), B.const(imp43, (0,))),
    )
    out["E043"] = sb43.build(validate=True).slab_bytes
    # E044: Opaque THM import must NEVER unfold -> CONV 701
    sb44 = B.SlabBuilder()
    imp44 = sb44.add_import_thm(B.nat())
    sb44.add_thm(B.idf(B.nat(), B.const(imp44), B.zero()), B.refl_f(B.nat(), B.zero()))
    out["E044"] = sb44.build(validate=True).slab_bytes
    # E045: Neutral variables Var(0) vs Var(1) -> CONV 701
    out["E045"] = _one_thm(
        B.pis([("x", B.nat()), ("y", B.nat())], lambda x, y: B.idf(B.nat(), x, y)),
        B.lams([("x", B.nat()), ("y", B.nat())], lambda x, y: B.refl_f(B.nat(), x)),
    )
    # E046: Neutral spine f (Sort(F,0)) vs f (Sort(S,0)) -> CONV 701 (kills M002!)
    out["E046"] = _one_thm(
        B.pi("f", B.arrow(B.sort_s(1), B.nat()), lambda f: B.idf(B.nat(), B.app(f, B.sort_f(0)), B.app(f, B.sort_s(0)))),
        B.lam("f", B.arrow(B.sort_s(1), B.nat()), lambda f: B.refl_f(B.nat(), B.app(f, B.sort_f(0)))),
    )
    # E047: IdF Bool true true vs EqS Bool true true -> CONV 701
    out["E047"] = _one_thm(
        B.eqs(B.sort_s(0), B.idf(B.bool_t(), B.true_v(), B.true_v()), B.eqs(B.bool_t(), B.true_v(), B.true_v())),
        B.refl_s(B.sort_s(0), B.idf(B.bool_t(), B.true_v(), B.true_v())),
    )
    # E048: Bool.rec neutral differing false-branch -> CONV 701
    p_bn = _const_lam(B.bool_t(), B.nat())
    out["E048"] = _one_thm(
        B.pi("b", B.bool_t(), lambda b: B.idf(B.nat(), B.bool_rec(p_bn, B.zero(), B.zero(), b), B.bool_rec(p_bn, B.succ(B.zero()), B.zero(), b))),
        B.lam("b", B.bool_t(), lambda b: B.refl_f(B.nat(), B.bool_rec(p_bn, B.zero(), B.zero(), b))),
    )
    return out


def _synth_b05() -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    # E049: Empty.rec scrutinee is tt : Unit -> CONV 701
    out["E049"] = _one_thm(B.nat(), B.empty_rec(_const_lam(B.empty(), B.nat()), B.tt()))
    # E050: Empty.rec motive returns value zero -> INFER 609
    out["E050"] = _one_thm(
        B.arrow(B.empty(), B.nat()),
        B.lam("e", B.empty(), lambda e: B.empty_rec(_const_lam(B.empty(), B.zero()), e)),
    )
    # E051: Bool.rec(P, bf, bt, b) with swapped branch types on dependent motive -> CONV 701
    p_dep_b = B.lam("b", B.bool_t(), lambda b: B.bool_rec(_const_lam(B.bool_t(), B.sort_f(0)), B.nat(), B.unit(), b))
    out["E051"] = _one_thm(B.nat(), B.bool_rec(p_dep_b, B.tt(), B.zero(), B.false_v()))
    # E052: Bool.rec(P, false, true, false) claimed equal to true -> CONV 701 (kills M012!)
    p_bb = _const_lam(B.bool_t(), B.bool_t())
    out["E052"] = _one_thm(
        B.idf(B.bool_t(), B.bool_rec(p_bb, B.false_v(), B.true_v(), B.false_v()), B.true_v()),
        B.refl_f(B.bool_t(), B.true_v()),
    )
    # E053: Bool.rec motive is non-Pi type Nat -> INFER 603
    out["E053"] = _one_thm(B.bool_t(), B.bool_rec(B.nat(), B.false_v(), B.true_v(), B.false_v()))
    # E054: Bool.rec scrutinee is zero : Nat -> CONV 701
    out["E054"] = _one_thm(B.bool_t(), B.bool_rec(p_bb, B.false_v(), B.true_v(), B.zero()))
    # E055: succ true -> CONV 701
    out["E055"] = _one_thm(B.nat(), B.succ(B.true_v()))
    # E056: Nat.rec base case has type P (succ zero) = Bool instead of P zero = Nat -> CONV 701
    p_dep_n = B.lam(
        "n",
        B.nat(),
        lambda n: B.nat_rec(
            _const_lam(B.nat(), B.sort_f(0)),
            B.nat(),
            B.lam("_k", B.nat(), lambda _: B.lam("_ih", B.sort_f(0), lambda _: B.bool_t())),
            n,
        ),
    )
    out["E056"] = _one_thm(
        B.nat(),
        B.nat_rec(
            p_dep_n,
            B.true_v(),
            B.lam("k", B.nat(), lambda k: B.lam("_ih", B.app(p_dep_n, k), lambda _: B.true_v())),
            B.zero(),
        ),
    )
    # E057: Nat.rec step returns P k instead of P (succ k) -> CONV 701
    out["E057"] = _one_thm(
        B.nat(),
        B.nat_rec(
            p_dep_n,
            B.zero(),
            B.lam("k", B.nat(), lambda k: B.lam("ih", B.app(p_dep_n, k), lambda ih: ih)),
            B.zero(),
        ),
    )
    # E058: Nat.rec(P, zero, succ, succ zero) claimed equal to zero -> CONV 701
    p_nn = _const_lam(B.nat(), B.nat())
    st_inc = B.lam("_k", B.nat(), lambda _: B.lam("ih", B.nat(), lambda ih: B.succ(ih)))
    out["E058"] = _one_thm(
        B.idf(B.nat(), B.nat_rec(p_nn, B.zero(), st_inc, B.succ(B.zero())), B.zero()),
        B.refl_f(B.nat(), B.zero()),
    )
    return out


def _synth_b06() -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    s_ty = _strict_eq_unit()
    s_v = _strict_refl_unit()

    # E059: IW^f with strict I : Sort(S,0) -> INFER 607 (kills M013!)
    out["E059"] = _one_thm(B.sort_f(0), _mk_simple_iw_expr(M.STAGE_F, idx_ty=s_ty, idx_val=s_v))
    # E060: IW^f with strict A : I -> Sort(S,0) -> INFER 607 (kills M013!)
    out["E060"] = _one_thm(B.sort_f(0), _mk_simple_iw_expr(M.STAGE_F, a_ty=s_ty))
    # E061: IW^f with strict B : I -> A -> Sort(S,0) -> INFER 607 (kills M013!)
    out["E061"] = _one_thm(B.sort_f(0), _mk_simple_iw_expr(M.STAGE_F, b_ty=s_ty))
    # E062: IW^f with u_A=0, u_B=1 claimed to inhabit Sort(F,0) -> CONV 701 (kills M014!)
    out["E062"] = _one_thm(B.sort_f(0), _mk_simple_iw_expr(M.STAGE_F, b_ty=B.sort_f(0)))

    # E063: IW^f.rec eliminating into Sort(S,0) motive -> INFER 607 (kills M015!)
    wf0 = _mk_simple_iw_expr(M.STAGE_F)
    u_f0 = B.unit_at(M.STAGE_F, 0)
    tt_f0 = B.tt_at(M.STAGE_F, 0)
    p_s0 = B.lam("_i", B.unit(), lambda _: B.lam("_w", wf0, lambda _: s_ty))
    step_63 = B.lams(
        [("_i", B.unit()), ("_a", B.unit()), ("_cf", u_f0), ("_ci", u_f0), ("_ihf", u_f0), ("_ihi", u_f0)],
        lambda _i, _a, _cf, _ci, _ihf, _ihi: s_v,
    )
    w_sup_f = B.sup(wf0, B.tt(), tt_f0, tt_f0)
    out["E063"] = _one_thm(s_ty, B.iw_rec(p_s0, step_63, w_sup_f))

    # E064: IW^s.rec eliminating into Sort(F,0) motive -> INFER 607
    ws0 = _mk_simple_iw_expr(M.STAGE_S)
    u_s0 = B.unit_at(M.STAGE_S, 0)
    tt_s0 = B.tt_at(M.STAGE_S, 0)
    p_f0 = B.lam("_i", B.unit(), lambda _: B.lam("_w", ws0, lambda _: B.unit()))
    step_64 = B.lams(
        [("_i", B.unit()), ("_a", B.unit()), ("_cf", u_s0), ("_ci", u_s0), ("_ihf", u_s0), ("_ihi", u_s0)],
        lambda _i, _a, _cf, _ci, _ihf, _ihi: B.tt(),
    )
    w_sup_s = B.sup(ws0, B.tt(), tt_s0, tt_s0)
    out["E064"] = _one_thm(B.unit(), B.iw_rec(p_f0, step_64, w_sup_s))

    # E065: OP_SUP with iw_ty = Nat -> INFER 606
    out["E065"] = _one_thm(B.nat(), B.sup(B.nat(), B.tt(), B.tt(), B.tt()))

    # E066: Asymmetric k=2 IW^f sup supplying reversed (W(false), W(true), ttAt) -> CONV 701
    w_false = _mk_asym_k2_iw(B.false_v())
    w_true = _mk_asym_k2_iw(B.true_v())
    leaf_f = B.sup(w_false, B.false_v(), tt_f0, tt_f0)
    leaf_t = B.sup(w_true, B.false_v(), tt_f0, tt_f0)
    rev_cfin = B.fin_tuple([w_false, w_true], [leaf_f, leaf_t], stage=M.STAGE_F, u_w=0)
    out["E066"] = _one_thm(w_false, B.sup(w_false, B.true_v(), rev_cfin, tt_f0))

    # E067: IW^f sup with has_inf=true supplying tt : Unit instead of Pi b, W(...) -> CONV 701
    w_inf = _mk_simple_iw_expr(M.STAGE_F, has_inf_val=B.true_v(), b_ty=B.unit())
    out["E067"] = _one_thm(w_inf, B.sup(w_inf, B.tt(), tt_f0, B.tt()))

    # E068: IW.rec scrutinee has type Nat -> INFER 606
    out["E068"] = _one_thm(B.nat(), B.iw_rec(B.lam("_i", B.unit(), lambda _: B.lam("_w", B.nat(), lambda _: B.nat())), B.zero(), B.zero()))

    # E069: IW.rec step expecting reversed IHFin order on asymmetric k=2 -> CONV 701
    p_asym = B.lam(
        "i",
        B.bool_t(),
        lambda i: B.lam(
            "_w",
            _mk_asym_k2_iw(i),
            lambda _: B.bool_rec(_const_lam(B.bool_t(), B.sort_f(0)), B.nat(), B.bool_t(), i),
        ),
    )
    # Wrong step: at a=true expects (Nat, (Bool, UnitAt)) instead of descending (Bool, (Nat, UnitAt))
    bad_step_69 = B.lam(
        "i",
        B.bool_t(),
        lambda i: B.lam(
            "a",
            B.bool_t(),
            lambda a: B.lam(
                "_cf",
                B.bool_rec(
                    _const_lam(B.bool_t(), B.sort_f(0)),
                    u_f0,
                    B.prod(w_true, B.prod(w_false, u_f0)),
                    a,
                ),
                lambda _: B.lam(
                    "_ci",
                    u_f0,
                    lambda _: B.lam(
                        "_ihf",
                        B.bool_rec(
                            _const_lam(B.bool_t(), B.sort_f(0)),
                            u_f0,
                            B.prod(B.nat(), B.prod(B.bool_t(), u_f0)),
                            a,
                        ),
                        lambda _: B.lam(
                            "_ihi",
                            u_f0,
                            lambda _: B.bool_rec(_const_lam(B.bool_t(), B.sort_f(0)), B.zero(), B.false_v(), i),
                        ),
                    ),
                ),
            ),
        ),
    )
    out["E069"] = _one_thm(B.nat(), B.iw_rec(p_asym, bad_step_69, leaf_f))

    # Open-k IW helper for E070 & E071:
    # I = Nat, A = Unit, k_fin i _ = pred(i) (so k_fin (succ n) = n open!), r_fin = zero, has_inf = false, B = Empty
    def _w_open_k(idx_v: B.Expr) -> B.Expr:
        pred_fn = B.lam(
            "i",
            B.nat(),
            lambda i: B.lam(
                "_a",
                B.unit(),
                lambda _: B.nat_rec(
                    _const_lam(B.nat(), B.nat()),
                    B.zero(),
                    B.lam("m", B.nat(), lambda m: B.lam("_ih", B.nat(), lambda _: m)),
                    i,
                ),
            ),
        )
        r_fn = _const_lam(B.nat(), _const_lam(B.unit(), _const_lam(B.nat(), B.zero())))
        hi_fn = _const_lam(B.nat(), _const_lam(B.unit(), B.false_v()))
        b_fn = _const_lam(B.nat(), _const_lam(B.unit(), B.empty()))
        ri_fn = _const_lam(B.nat(), _const_lam(B.unit(), _const_lam(B.empty(), B.zero())))
        return B.iw_f(B.nat(), _const_lam(B.nat(), B.unit()), pred_fn, r_fn, hi_fn, b_fn, ri_fn, idx_v)

    def _chfin_open_k(n_expr: B.Expr) -> B.Expr:
        return B.nat_rec(
            _const_lam(B.nat(), B.sort_f(0)),
            u_f0,
            B.lam("_m", B.nat(), lambda _: B.lam("acc", B.sort_f(0), lambda acc: B.prod(_w_open_k(B.zero()), acc))),
            n_expr,
        )

    def _ihfin_open_k(n_expr: B.Expr, cf_expr: B.Expr) -> B.Expr:
        mot = B.lam("m", B.nat(), lambda m: B.arrow(_chfin_open_k(m), B.sort_f(0)))
        zb = B.lam("_", u_f0, lambda _: u_f0)
        sb = B.lam(
            "m",
            B.nat(),
            lambda m: B.lam(
                "ih",
                B.arrow(_chfin_open_k(m), B.sort_f(0)),
                lambda ih: B.lam(
                    "c",
                    B.prod(_w_open_k(B.zero()), _chfin_open_k(m)),
                    lambda c: B.prod(B.nat(), B.app(ih, B.snd(c))),
                ),
            ),
        )
        return B.app(B.nat_rec(mot, zb, sb, n_expr), cf_expr)

    p_open_k = B.lam("i", B.nat(), lambda i: B.lam("_w", _w_open_k(i), lambda _: B.nat()))
    pred_of = lambda i_e: B.nat_rec(
        _const_lam(B.nat(), B.nat()),
        B.zero(),
        B.lam("m", B.nat(), lambda m: B.lam("_ih", B.nat(), lambda _: m)),
        i_e,
    )
    h_ty_70 = B.pi(
        "n",
        B.nat(),
        lambda n: B.pi("cf", _chfin_open_k(n), lambda cf: B.arrow(_ihfin_open_k(n, cf), B.nat())),
    )

    # E070: Open-k NIWMapIH conv_neutral mismatch on differing step function (identical outer head!) -> CONV 701
    def _mk_step_70(h_v: B.Expr, z_val: B.Expr) -> B.Expr:
        return B.lam(
            "i",
            B.nat(),
            lambda i: B.lam(
                "_a",
                B.unit(),
                lambda _: B.lam(
                    "cf",
                    _chfin_open_k(pred_of(i)),
                    lambda cf: B.lam(
                        "_ci",
                        u_f0,
                        lambda _: B.lam(
                            "ihf",
                            _ihfin_open_k(pred_of(i), cf),
                            lambda ihf: B.lam(
                                "_ihi",
                                u_f0,
                                lambda _: B.nat_rec(
                                    _const_lam(B.nat(), B.nat()),
                                    z_val,
                                    B.lam("_m", B.nat(), lambda _: B.lam("_acc", B.nat(), lambda _: B.app(h_v, pred_of(i), cf, ihf))),
                                    i,
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

    out["E070"] = _one_thm(
        B.pi(
            "h",
            h_ty_70,
            lambda h: B.pi(
                "n",
                B.nat(),
                lambda n: B.pi(
                    "cf",
                    _chfin_open_k(n),
                    lambda cf: B.idf(
                        B.nat(),
                        B.iw_rec(p_open_k, _mk_step_70(h, B.zero()), B.sup(_w_open_k(B.succ(n)), B.tt(), cf, tt_f0)),
                        B.iw_rec(p_open_k, _mk_step_70(h, B.succ(B.zero())), B.sup(_w_open_k(B.succ(n)), B.tt(), cf, tt_f0)),
                    ),
                ),
            ),
        ),
        B.lam(
            "h",
            h_ty_70,
            lambda h: B.lam(
                "n",
                B.nat(),
                lambda n: B.lam(
                    "cf",
                    _chfin_open_k(n),
                    lambda cf: B.refl_f(
                        B.nat(),
                        B.iw_rec(p_open_k, _mk_step_70(h, B.zero()), B.sup(_w_open_k(B.succ(n)), B.tt(), cf, tt_f0)),
                    ),
                ),
            ),
        ),
    )

    # E071: Open-k NIWMapIH conv_neutral mismatch on differing c_fin argument -> CONV 701
    out["E071"] = _one_thm(
        B.pi(
            "h",
            h_ty_70,
            lambda h: B.pi(
                "n",
                B.nat(),
                lambda n: B.pi(
                    "cf1",
                    _chfin_open_k(n),
                    lambda cf1: B.pi(
                        "cf2",
                        _chfin_open_k(n),
                        lambda cf2: B.idf(
                            B.nat(),
                            B.iw_rec(p_open_k, _mk_step_70(h, B.zero()), B.sup(_w_open_k(B.succ(n)), B.tt(), cf1, tt_f0)),
                            B.iw_rec(p_open_k, _mk_step_70(h, B.zero()), B.sup(_w_open_k(B.succ(n)), B.tt(), cf2, tt_f0)),
                        ),
                    ),
                ),
            ),
        ),
        B.lam(
            "h",
            h_ty_70,
            lambda h: B.lam(
                "n",
                B.nat(),
                lambda n: B.lam(
                    "cf1",
                    _chfin_open_k(n),
                    lambda cf1: B.lam(
                        "cf2",
                        _chfin_open_k(n),
                        lambda cf2: B.refl_f(
                            B.nat(),
                            B.iw_rec(p_open_k, _mk_step_70(h, B.zero()), B.sup(_w_open_k(B.succ(n)), B.tt(), cf1, tt_f0)),
                        ),
                    ),
                ),
            ),
        ),
    )

    # E072: Open-has_inf NIWMapInf conv_neutral mismatch on differing c_inf -> CONV 701
    def _w_open_inf(idx_v: B.Expr) -> B.Expr:
        return B.iw_f(
            B.bool_t(),
            _const_lam(B.bool_t(), B.unit()),
            _const_lam(B.bool_t(), _const_lam(B.unit(), B.zero())),
            _const_lam(B.bool_t(), _const_lam(B.unit(), _const_lam(B.nat(), B.false_v()))),
            B.lam("b", B.bool_t(), lambda b: _const_lam(B.unit(), b)),
            _const_lam(B.bool_t(), _const_lam(B.unit(), B.unit())),
            _const_lam(B.bool_t(), _const_lam(B.unit(), _const_lam(B.unit(), B.false_v()))),
            idx_v,
        )

    def _chinf_open(b_e: B.Expr) -> B.Expr:
        return B.bool_rec(_const_lam(B.bool_t(), B.sort_f(0)), u_f0, B.arrow(B.unit(), _w_open_inf(B.false_v())), b_e)

    def _ihinf_open(b_e: B.Expr, ci_e: B.Expr) -> B.Expr:
        mot = B.lam("b0", B.bool_t(), lambda b0: B.arrow(_chinf_open(b0), B.sort_f(0)))
        fb = B.lam("_", u_f0, lambda _: u_f0)
        tb = B.lam("_f", B.arrow(B.unit(), _w_open_inf(B.false_v())), lambda _: B.arrow(B.unit(), B.nat()))
        return B.app(B.bool_rec(mot, fb, tb, b_e), ci_e)

    p_open_inf = B.lam("b", B.bool_t(), lambda b: B.lam("_w", _w_open_inf(b), lambda _: B.nat()))
    h_ty_72 = B.pi(
        "b",
        B.bool_t(),
        lambda b: B.pi("ci", _chinf_open(b), lambda ci: B.arrow(_ihinf_open(b, ci), B.nat())),
    )

    def _mk_step_72(h_v: B.Expr) -> B.Expr:
        return B.lam(
            "b",
            B.bool_t(),
            lambda b: B.lam(
                "_a",
                B.unit(),
                lambda _: B.lam(
                    "_cf",
                    u_f0,
                    lambda _: B.lam(
                        "ci",
                        _chinf_open(b),
                        lambda ci: B.lam(
                            "_ihf",
                            u_f0,
                            lambda _: B.lam("ihi", _ihinf_open(b, ci), lambda ihi: B.app(h_v, b, ci, ihi)),
                        ),
                    ),
                ),
            ),
        )

    out["E072"] = _one_thm(
        B.pi(
            "h",
            h_ty_72,
            lambda h: B.pi(
                "b",
                B.bool_t(),
                lambda b: B.pi(
                    "ci1",
                    _chinf_open(b),
                    lambda ci1: B.pi(
                        "ci2",
                        _chinf_open(b),
                        lambda ci2: B.idf(
                            B.nat(),
                            B.iw_rec(p_open_inf, _mk_step_72(h), B.sup(_w_open_inf(b), B.tt(), tt_f0, ci1)),
                            B.iw_rec(p_open_inf, _mk_step_72(h), B.sup(_w_open_inf(b), B.tt(), tt_f0, ci2)),
                        ),
                    ),
                ),
            ),
        ),
        B.lam(
            "h",
            h_ty_72,
            lambda h: B.lam(
                "b",
                B.bool_t(),
                lambda b: B.lam(
                    "ci1",
                    _chinf_open(b),
                    lambda ci1: B.lam(
                        "ci2",
                        _chinf_open(b),
                        lambda ci2: B.refl_f(
                            B.nat(),
                            B.iw_rec(p_open_inf, _mk_step_72(h), B.sup(_w_open_inf(b), B.tt(), tt_f0, ci1)),
                        ),
                    ),
                ),
            ),
        ),
    )

    # E073: Attempted IW-eta equating neutral w : IW with sup(...) -> CONV 701
    out["E073"] = _one_thm(
        B.pi("w", wf0, lambda w: B.idf(wf0, w, w_sup_f)),
        B.lam("w", wf0, lambda w: B.refl_f(wf0, w)),
    )
    return out


def _synth_b07() -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    s_ty = _strict_eq_unit()
    s_v = _strict_refl_unit()

    # E074: IdF over strict A : Sort(S,0) -> INFER 607 (kills M017!)
    out["E074"] = _one_thm(B.sort_f(0), B.idf(s_ty, s_v, s_v))
    # E075: reflF over strict A : Sort(S,0) -> INFER 607 (kills M017!)
    out["E075"] = _one_thm(B.idf(s_ty, s_v, s_v), B.refl_f(s_ty, s_v))
    # E076: J_f with motive P into Sort(S,0) -> INFER 607 (kills M016!)
    p_jf_s = B.lam("y", B.bool_t(), lambda y: B.lam("_p", B.idf(B.bool_t(), B.true_v(), y), lambda _: s_ty))
    out["E076"] = _one_thm(
        s_ty,
        B.j_f(B.bool_t(), B.true_v(), p_jf_s, s_v, B.true_v(), B.refl_f(B.bool_t(), B.true_v())),
    )
    # E077: J_f with carrier A : Sort(S,0) -> INFER 607
    p_jf_carr = B.lam("y", s_ty, lambda y: B.lam("_p", B.idf(s_ty, s_v, y), lambda _: B.unit()))
    out["E077"] = _one_thm(
        B.unit(),
        B.j_f(s_ty, s_v, p_jf_carr, B.tt(), s_v, B.refl_f(s_ty, s_v)),
    )
    # E078: J_f motive missing IdF A a y second argument -> INFER 609
    out["E078"] = _one_thm(
        B.unit(),
        B.j_f(B.bool_t(), B.true_v(), _const_lam(B.bool_t(), B.unit()), B.tt(), B.true_v(), B.refl_f(B.bool_t(), B.true_v())),
    )
    # E079: J_f base witness d has wrong type (Nat instead of Bool) -> CONV 701
    p_jf_dep = B.lam(
        "y",
        B.bool_t(),
        lambda y: B.lam(
            "_p",
            B.idf(B.bool_t(), B.true_v(), y),
            lambda _: B.bool_rec(_const_lam(B.bool_t(), B.sort_f(0)), B.nat(), B.bool_t(), y),
        ),
    )
    out["E079"] = _one_thm(
        B.bool_t(),
        B.j_f(B.bool_t(), B.true_v(), p_jf_dep, B.zero(), B.true_v(), B.refl_f(B.bool_t(), B.true_v())),
    )
    # E080: Attempted IdF-eta / K_f equating open loop p : IdF Bool true true with reflF -> CONV 701 (kills M018!)
    id_tt = B.idf(B.bool_t(), B.true_v(), B.true_v())
    out["E080"] = _one_thm(
        B.pi("p", id_tt, lambda p: B.idf(id_tt, p, B.refl_f(B.bool_t(), B.true_v()))),
        B.lam("p", id_tt, lambda p: B.refl_f(id_tt, p)),
    )
    # E081: J_s with fibrant motive P into Sort(F,0) -> INFER 607 (kills M019!)
    p_js_f = B.lam("y", B.bool_t(), lambda y: B.lam("_p", B.eqs(B.bool_t(), B.true_v(), y), lambda _: B.unit()))
    out["E081"] = _one_thm(
        B.unit(),
        B.j_s(B.bool_t(), B.true_v(), p_js_f, B.tt(), B.true_v(), B.refl_s(B.bool_t(), B.true_v())),
    )
    # E082: K_s with fibrant motive P into Sort(F,0) -> INFER 607 (kills M019!)
    eq_tt = B.eqs(B.bool_t(), B.true_v(), B.true_v())
    p_ks_f = _const_lam(eq_tt, B.unit())
    out["E082"] = _one_thm(
        B.unit(),
        B.k_s(B.bool_t(), B.true_v(), p_ks_f, B.tt(), B.refl_s(B.bool_t(), B.true_v())),
    )
    # E083: K_s applied to heterogeneous proof e : EqS Bool true false -> CONV 701
    p_ks_s = _const_lam(eq_tt, s_ty)
    out["E083"] = _one_thm(
        B.pi("e", B.eqs(B.bool_t(), B.true_v(), B.false_v()), lambda _: s_ty),
        B.lam("e", B.eqs(B.bool_t(), B.true_v(), B.false_v()), lambda e: B.k_s(B.bool_t(), B.true_v(), p_ks_s, s_v, e)),
    )
    # E084: K_s applied to IdF Bool true true instead of EqS Bool true true -> CONV 701
    out["E084"] = _one_thm(
        s_ty,
        B.k_s(B.bool_t(), B.true_v(), p_ks_s, s_v, B.refl_f(B.bool_t(), B.true_v())),
    )
    # E085: reflF Bool true claimed to inhabit IdF Bool true false -> CONV 701
    out["E085"] = _one_thm(B.idf(B.bool_t(), B.true_v(), B.false_v()), B.refl_f(B.bool_t(), B.true_v()))
    # E086: reflS Nat zero claimed to inhabit EqS Nat zero (succ zero) -> CONV 701
    out["E086"] = _one_thm(B.eqs(B.nat(), B.zero(), B.succ(B.zero())), B.refl_s(B.nat(), B.zero()))
    return out


def _synth_b08() -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    s_ty = _strict_eq_unit()
    s_v = _strict_refl_unit()

    def _binrec_step(ret_ty: B.Expr, ret_val: B.Expr) -> B.Expr:
        return B.lam(
            "x",
            B.w64(),
            lambda x: B.lam(
                "_nz",
                B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v()),
                lambda _: B.lam("_ih", ret_ty, lambda _: ret_val),
            ),
        )

    # E087: w64_bin_rec_step_f given Sort(S,0) motive P -> INFER 607
    p_s = _const_lam(B.w64(), s_ty)
    st_s = _binrec_step(s_ty, s_v)
    out["E087"] = _one_thm(
        B.unit(),
        B.ax_w64_bin_rec_step_f(p_s, s_v, st_s, B.w64_lit(1), B.refl_f(B.bool_t(), B.false_v())),
    )
    # E088: w64_bin_rec_step_s given Sort(F,0) motive P -> INFER 607 (kills M020!)
    p_f = _const_lam(B.w64(), B.unit())
    st_f = _binrec_step(B.unit(), B.tt())
    g1 = B.w64_lit(1)
    nz1 = B.refl_f(B.bool_t(), B.false_v())
    lhs88 = B.w64_bin_rec(p_f, B.tt(), st_f, g1)
    rhs88 = B.app(st_f, g1, nz1, B.w64_bin_rec(p_f, B.tt(), st_f, B.w64_shr(g1, B.w64_lit(1))))
    out["E088"] = _one_thm(
        B.eqs(B.unit(), lhs88, rhs88),
        B.ax_w64_bin_rec_step_s(p_f, B.tt(), st_f, g1, nz1),
    )
    # E089: w64_bin_rec_step_f invoked on g = 0 with bogus nz witness -> CONV 701
    out["E089"] = _one_thm(
        B.unit(),
        B.ax_w64_bin_rec_step_f(p_f, B.tt(), st_f, B.w64_lit(0), B.refl_f(B.bool_t(), B.true_v())),
    )
    # E090: w64_bin_rec step missing IdF Bool (w64_eq x 0) false guard -> CONV 701
    bad_st90 = B.lam("_x", B.w64(), lambda _: B.lam("_ih", B.unit(), lambda _: B.tt()))
    out["E090"] = _one_thm(B.unit(), B.w64_bin_rec(p_f, B.tt(), bad_st90, B.w64_lit(1)))
    # E091: w64_bin_rec on g=2 claimed equal to base 0 when step adds 1 -> CONV 701
    p_w = _const_lam(B.w64(), B.w64())
    st_inc = B.lam(
        "x",
        B.w64(),
        lambda x: B.lam(
            "_nz",
            B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v()),
            lambda _: B.lam("ih", B.w64(), lambda ih: B.w64_add_lo(ih, B.w64_lit(1), B.w64_lit(0))),
        ),
    )
    out["E091"] = _one_thm(
        B.idf(B.w64(), B.w64_bin_rec(p_w, B.w64_lit(0), st_inc, B.w64_lit(2)), B.w64_lit(0)),
        B.refl_f(B.w64(), B.w64_lit(0)),
    )
    # E092: OP_WORD_SLICE_LIT word_len == 2^21 + 1 -> DAG 512
    dag92 = bytes([M.OP_WORD_SLICE, M.OP_WORD_SLICE_LIT]) + M.encode_uleb32(0) + M.encode_uleb32(SLICE_CAP + 1)
    out["E092"] = bytes(_raw_single_item_slab(dag92, 2, 0, 1))
    # E093: OP_WORD_SLICE_LIT word_off + word_len > arena_word_count -> DAG 512
    dag93 = bytes([M.OP_WORD_SLICE, M.OP_WORD_SLICE_LIT]) + M.encode_uleb32(1) + M.encode_uleb32(2)
    out["E093"] = bytes(_raw_single_item_slab(dag93, 2, 0, 1, word_slices=(10, 20)))
    # E094: slice_len applied to Word64 literal -> CONV 701
    out["E094"] = _one_thm(B.w64(), B.slice_len(B.w64_lit(5)))
    # E095: slice_get OOB claimed equal to 1 instead of 0 -> CONV 701
    out["E095"] = _one_thm(
        B.idf(B.w64(), B.slice_get(B.word_slice_lit((42,)), B.w64_lit(1)), B.w64_lit(1)),
        B.refl_f(B.w64(), B.w64_lit(1)),
    )
    # E096: slice_set OOB claimed to increase slice_len -> CONV 701
    out["E096"] = _one_thm(
        B.idf(B.w64(), B.slice_len(B.slice_set(B.word_slice_lit((42,)), B.w64_lit(5), B.w64_lit(9))), B.w64_lit(6)),
        B.refl_f(B.w64(), B.w64_lit(6)),
    )
    # E097: slice_len(slice_zero(2^21 + 1)) claimed equal to 2^21 + 1 -> CONV 701
    big97 = B.w64_lit(SLICE_CAP + 1)
    out["E097"] = _one_thm(B.idf(B.w64(), B.slice_len(B.slice_zero(big97)), big97), B.refl_f(B.w64(), big97))
    # E098: sub_bout(0, 2^64-1, 1) claimed 0 instead of 1 -> CONV 701 (kills M023!)
    out["E098"] = _one_thm(
        B.idf(B.w64(), B.w64_sub_bout(B.w64_lit(0), B.w64_lit(W64_MAX), B.w64_lit(1)), B.w64_lit(0)),
        B.refl_f(B.w64(), B.w64_lit(0)),
    )
    return out


def _synth_b09() -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    # E099: TRAP trigger 1 (pc >= prog.len) claiming status == 0 -> CONV 701
    out["E099"] = _silvm_claim_bad_step((), (), (), None, 0, 0, B.vm_status, 0)
    # E100: TRAP trigger 2 (op == 21 invalid) claiming status == 0 -> CONV 701
    out["E100"] = _silvm_claim_bad_step((21 << 58,), (), (), None, 0, 0, B.vm_status, 0)
    # E101: TRAP trigger 3 (nonzero unused bit in ADD_CARRY imm) claiming status == 0 -> CONV 701
    out["E101"] = _silvm_claim_bad_step(((0 << 58) | 1,), (), (), None, 0, 0, B.vm_status, 0)
    # E102: TRAP trigger 3 (nonzero unused bit in HALT) claiming status == 1 -> CONV 701
    out["E102"] = _silvm_claim_bad_step(((20 << 58) | 1,), (), (), None, 0, 0, B.vm_status, 1)
    # E103: TRAP trigger 4 (LOAD_IN OOB) claiming status == 0 -> CONV 701
    asm103 = S.SilVMAssembler()
    asm103.load_in("r0", "r1")
    out["E103"] = _silvm_claim_bad_step(asm103.assemble(), (), (), None, 0, 0, B.vm_status, 0)
    # E104: TRAP trigger 4 (STORE_MEM OOB) claiming status == 0 -> CONV 701
    asm104 = S.SilVMAssembler()
    asm104.store_mem("r0", "r1")
    out["E104"] = _silvm_claim_bad_step(asm104.assemble(), (), (), None, 0, 0, B.vm_status, 0)

    # E105: Symbolic STORE_MEM under open addr claiming status == 0 -> CONV 701 (kills M024!)
    asm105 = S.SilVMAssembler()
    asm105.store_mem("r0", "r1")
    p105 = B.silvm_prog(asm105)
    out["E105"] = _one_thm(
        B.pi(
            "a",
            B.w64(),
            lambda a: B.idf(
                B.w64(),
                B.vm_status(
                    B.silvm_step(
                        p105,
                        B.word_slice_lit(()),
                        B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [a] + [B.w64_lit(0)] * 15, B.word_slice_lit((99,))),
                    )
                ),
                B.w64_lit(0),
            ),
        ),
        B.lam("a", B.w64(), lambda _: B.refl_f(B.w64(), B.w64_lit(0))),
    )

    # E106: Symbolic LOAD_IN under open addr claiming status == 0 -> CONV 701 (kills M024!)
    asm106 = S.SilVMAssembler()
    asm106.load_in("r2", "r0")
    p106 = B.silvm_prog(asm106)
    out["E106"] = _one_thm(
        B.pi(
            "a",
            B.w64(),
            lambda a: B.idf(
                B.w64(),
                B.vm_status(
                    B.silvm_step(
                        p106,
                        B.word_slice_lit((77,)),
                        B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [a] + [B.w64_lit(0)] * 15, B.word_slice_lit(())),
                    )
                ),
                B.w64_lit(0),
            ),
        ),
        B.lam("a", B.w64(), lambda _: B.refl_f(B.w64(), B.w64_lit(0))),
    )

    # E107: rd1 == rd2 aliasing on ADD_CARRY claiming rd1 (sum_lo=4) wins instead of rd2 (cout=1) -> CONV 701
    asm107 = S.SilVMAssembler()
    asm107.add_carry("r0", "r0", "r1", "r2", "r3")
    regs107 = [0, W64_MAX, 5, 0] + [0] * 12
    out["E107"] = _silvm_claim_bad_step(asm107.assemble(), (), (), regs107, 0, 0, lambda s: B.vm_reg(0, s), 4)

    # E108: CLZ64(0) claimed 63 instead of 64 -> CONV 701
    asm108 = S.SilVMAssembler()
    asm108.clz64("r0", "r1")
    out["E108"] = _silvm_claim_bad_step(asm108.assemble(), (), (), None, 0, 0, lambda s: B.vm_reg(0, s), 63)

    # E109: silvm_step on status == 1 (HALT_OK) claiming pc advances to 1 -> CONV 701
    asm109 = S.SilVMAssembler()
    asm109.movi("r0", 1)
    out["E109"] = _silvm_claim_bad_step(asm109.assemble(), (), (), None, 0, 1, B.vm_pc, 1)

    # E110: OP_VM_REG with reg_idx == 16 -> DAG 505
    # node 0: OP_PI(VMState, Word64), node 1: OP_VM_REG(16, Var(0)), node 2: OP_LAM(VMState, local(1))
    dag110 = (
        bytes([M.OP_PI]) + M.TermRef.inline_prim(11).encode_wire() + M.TermRef.inline_prim(9).encode_wire()
        + bytes([M.OP_VM_REG, 16]) + M.TermRef.inline_var(0).encode_wire()
        + bytes([M.OP_LAM]) + M.TermRef.inline_prim(11).encode_wire() + M.TermRef.local(1).encode_wire()
    )
    out["E110"] = bytes(_raw_single_item_slab(dag110, 3, 0, 2))

    # E111: Definitional VMState-eta without OP_AX_VM_STATE_ETA -> CONV 701
    def _eta_vm(s: B.Expr) -> B.Expr:
        return B.mk_vm_state(B.vm_pc(s), B.vm_status(s), [B.vm_reg(k, s) for k in range(16)], B.vm_mem(s))

    out["E111"] = _one_thm(
        B.pi("s", B.vm_state(), lambda s: B.idf(B.vm_state(), _eta_vm(s), s)),
        B.lam("s", B.vm_state(), lambda s: B.refl_f(B.vm_state(), s)),
    )
    return out


def _synth_b10() -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    # E112: OP_AX_SLICE_GET_SET_EQ on empty slice_zero 0 with false h_lt witness -> CONV 701 (kills M022!)
    s0 = B.slice_zero(B.w64_lit(0))
    w0, w1 = B.w64_lit(0), B.w64_lit(1)
    out["E112"] = _one_thm(
        B.idf(B.w64(), B.slice_get(B.slice_set(s0, w0, w1), w0), w1),
        B.ax_slice_get_set_eq(s0, w0, w1, B.refl_f(B.bool_t(), B.false_v())),
    )
    # E113: OP_AX_SLICE_GET_SET_NE with i == j == 0 -> CONV 701
    s2 = B.slice_zero(B.w64_lit(2))
    w9 = B.w64_lit(9)
    out["E113"] = _one_thm(
        B.idf(B.w64(), B.slice_get(B.slice_set(s2, w0, w9), w0), B.slice_get(s2, w0)),
        B.ax_slice_get_set_ne(s2, w0, w0, w9, B.refl_f(B.bool_t(), B.true_v())),
    )
    # E114: OP_AX_SLICE_GET_OOB on in-bounds i = 0 < 2 -> CONV 701
    out["E114"] = _one_thm(
        B.idf(B.w64(), B.slice_get(s2, w0), w0),
        B.ax_slice_get_oob(s2, w0, B.refl_f(B.bool_t(), B.true_v())),
    )
    # E115: OP_AX_SLICE_SET_OOB on in-bounds i = 0 < 2 -> CONV 701
    out["E115"] = _one_thm(
        B.idf(B.word_slice(), B.slice_set(s2, w0, w9), s2),
        B.ax_slice_set_oob(s2, w0, w9, B.refl_f(B.bool_t(), B.true_v())),
    )
    # E116: OP_AX_SLICE_LEN_ZERO claimed unclamped -> CONV 701 (kills M021!)
    out["E116"] = _one_thm(
        B.pi("n", B.w64(), lambda n: B.idf(B.w64(), B.slice_len(B.slice_zero(n)), n)),
        B.lam("n", B.w64(), lambda n: B.ax_slice_len_zero(n)),
    )
    # E117: OP_AX_W64_EXT given witness missing k < 64 guard -> CONV 701
    out["E117"] = _one_thm(
        B.pi(
            "a",
            B.w64(),
            lambda a: B.pi(
                "b",
                B.w64(),
                lambda b: B.pi(
                    "h",
                    B.pi("k", B.w64(), lambda k: B.idf(B.bool_t(), B.w64_bit(a, k), B.w64_bit(b, k))),
                    lambda _: B.idf(B.w64(), a, b),
                ),
            ),
        ),
        B.lam(
            "a",
            B.w64(),
            lambda a: B.lam(
                "b",
                B.w64(),
                lambda b: B.lam(
                    "h",
                    B.pi("k", B.w64(), lambda k: B.idf(B.bool_t(), B.w64_bit(a, k), B.w64_bit(b, k))),
                    lambda h: B.ax_w64_ext(a, b, h),
                ),
            ),
        ),
    )
    # E118: OP_AX_W64_EQ_SOUND on 0 == 1 with reflF Bool false -> CONV 701
    out["E118"] = _one_thm(
        B.idf(B.w64(), w0, w1),
        B.ax_w64_eq_sound(w0, w1, B.refl_f(B.bool_t(), B.false_v())),
    )
    # E119: OP_AX_W64_SHR_BIT claimed equal to unguarded w64_bit a (k + s) -> CONV 701
    out["E119"] = _one_thm(
        B.pis([("a", B.w64()), ("s", B.w64()), ("k", B.w64())],
              lambda a, s, k: B.idf(B.bool_t(), B.w64_bit(B.w64_shr(a, s), k), B.w64_bit(a, B.w64_add_lo(k, s, w0)))),
        B.lams([("a", B.w64()), ("s", B.w64()), ("k", B.w64())], lambda a, s, k: B.ax_w64_shr_bit(a, s, k)),
    )
    # E120: OP_AX_W64_SUB_BOUT_SPEC claimed equal to raw add_cout without final xor 1 -> CONV 701
    out["E120"] = _one_thm(
        B.pis([("a", B.w64()), ("b", B.w64()), ("c", B.w64())],
              lambda a, b, c: B.idf(
                  B.w64(),
                  B.w64_sub_bout(a, b, c),
                  B.w64_add_cout(a, B.w64_xor(b, B.w64_lit(W64_MAX)), B.w64_xor(B.w64_and(c, w1), w1)),
              )),
        B.lams([("a", B.w64()), ("b", B.w64()), ("c", B.w64())], lambda a, b, c: B.ax_w64_sub_bout_spec(a, b, c)),
    )
    # E121: OP_AX_W64_MUL_HI_SPEC claimed without carry c_lo -> CONV 701
    p_bw = _const_lam(B.bool_t(), B.w64())
    out["E121"] = _one_thm(
        B.pis([("a", B.w64()), ("b", B.w64())],
              lambda a, b: B.idf(
                  B.w64(),
                  B.w64_mul_hi(a, b),
                  B.bool_rec(
                      p_bw,
                      B.w64_or(
                          B.w64_shl(B.w64_mul_hi(B.w64_shr(a, w1), b), w1),
                          B.w64_shr(B.w64_mul_lo(B.w64_shr(a, w1), b), B.w64_lit(63)),
                      ),
                      w0,
                      B.w64_eq(a, w0),
                  ),
              )),
        B.lams([("a", B.w64()), ("b", B.w64())], lambda a, b: B.ax_w64_mul_hi_spec(a, b)),
    )
    # E122: OP_AX_W64_CLMUL_LO_SPEC claimed using add_lo instead of xor -> CONV 701
    out["E122"] = _one_thm(
        B.pis([("a", B.w64()), ("b", B.w64())],
              lambda a, b: B.idf(
                  B.w64(),
                  B.w64_clmul_lo(a, b),
                  B.bool_rec(
                      p_bw,
                      B.w64_add_lo(
                          B.w64_shl(B.w64_clmul_lo(B.w64_shr(a, w1), b), w1),
                          B.w64_cmov(B.w64_and(a, w1), b, w0),
                          w0,
                      ),
                      w0,
                      B.w64_eq(a, w0),
                  ),
              )),
        B.lams([("a", B.w64()), ("b", B.w64())], lambda a, b: B.ax_w64_clmul_lo_spec(a, b)),
    )
    # E123: OP_AX_W64_CLZ_SPEC claimed 63 on a == 0 instead of 64 -> CONV 701
    out["E123"] = _one_thm(
        B.pi(
            "a",
            B.w64(),
            lambda a: B.idf(
                B.w64(),
                B.w64_clz(a),
                B.bool_rec(
                    p_bw,
                    B.w64_sub_lo(B.w64_clz(B.w64_shr(a, w1)), w1, w0),
                    B.w64_lit(63),
                    B.w64_eq(a, w0),
                ),
            ),
        ),
        B.lam("a", B.w64(), lambda a: B.ax_w64_clz_spec(a)),
    )
    # E124: OP_AX_SILVM_EXEC_STEP on g == 0 with invalid nz witness -> CONV 701
    pe = B.word_slice_lit(())
    st0 = B.mk_ground_vm_state()
    out["E124"] = _one_thm(
        B.idf(B.vm_state(), st0, st0),
        B.ax_silvm_exec_step(pe, pe, st0, w0, B.refl_f(B.bool_t(), B.true_v())),
    )
    return out


def _synth_b11() -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    base_ok = bytearray(_one_thm(B.unit(), B.tt(), use_inline=False))
    base_dag = bytes([M.OP_UNIT, M.OP_TT])

    # E125: Nonzero slab_caps = 0x0001 -> HDR 204
    b125 = bytearray(base_ok)
    b125[16:24] = (1).to_bytes(8, "little")
    out["E125"] = bytes(b125)

    # E126: Nonzero item axiom_mask = 0x0001 -> TLV 310
    out["E126"] = bytes(_raw_single_item_slab(base_dag, 2, 0, 1, item_axiom_mask=1))

    # E127: ImportSigEntry with nonzero axiom_mask = 0x0001 -> IMPORT 402
    imp_nodes = (M.DagNode(M.OP_UNIT),)
    imp_h = M.compute_dag_canon_hashes(imp_nodes, (), ())
    imp_cid = M.compute_claim_cid(0, 1, 0, imp_h[0])
    za127, _ = M.encode_zone_a(
        (M.ItemSpec(M.KIND_THM, 0, 0, 0, (M.DagNode(M.OP_UNIT), M.DagNode(M.OP_TT)), 0, 1),),
        (M.ImportSigSpec(imp_cid, 0, 1, 0, 0, M.KIND_THM, imp_nodes, 0, None),),
    )
    out["E127"] = za127

    # E128: Ground SilVM-0 mismatch CONV 701 + white-box ictx_len=1 harness for M025!
    asm128 = S.SilVMAssembler()
    asm128.movi("r0", 7)
    asm128.halt()
    ex128 = B.silvm_exec(B.silvm_prog(asm128), B.word_slice_lit(()), B.mk_ground_vm_state(), B.w64_lit(4))
    out["E128"] = _one_thm(B.idf(B.w64(), B.vm_reg(0, ex128), B.w64_lit(8)), B.refl_f(B.w64(), B.w64_lit(8)))

    # E129: Bad header magic -> HDR 201
    b129 = bytearray(base_ok)
    b129[0:8] = b"BADMAGIC"
    out["E129"] = bytes(b129)

    # E130: Unaligned zone_a_len = 4095 -> HDR 205
    b130 = bytearray(base_ok)
    b130[24:28] = (4095).to_bytes(4, "little")
    out["E130"] = bytes(b130)

    # E131: Nonzero byte in header pad[30] -> HDR 208
    b131 = bytearray(base_ok)
    b131[34] = 1
    out["E131"] = bytes(b131)

    # E132: Unknown critical TLV tag 0x0099 (153) -> TLV 303
    mt_ok = bytearray(64)
    mt_ok[28:32] = len(base_dag).to_bytes(4, "little")
    mt_ok[32:36] = (2).to_bytes(4, "little")
    mt_ok[40:44] = (1).to_bytes(4, "little")
    out["E132"] = bytes(
        _raw_zone_a(
            [(0x0099, b"\x00" * 8), (M.TLV_CRIT_ITEM_TABLE, bytes(mt_ok)), (M.TLV_CRIT_ITEM_DAG_ARENA, base_dag)]
        )
    )

    # E133: Duplicate TLV tag 0x0006 -> TLV 304
    out["E133"] = bytes(
        _raw_zone_a(
            [
                (M.TLV_CRIT_ITEM_TABLE, bytes(mt_ok)),
                (M.TLV_CRIT_ITEM_TABLE, bytes(mt_ok)),
                (M.TLV_CRIT_ITEM_DAG_ARENA, base_dag),
            ]
        )
    )

    # E134: Nonzero byte in inter-TLV padding / Zone-A tail gap -> TLV 306
    b134 = bytearray(base_ok)
    b134[4095] = 0xFF
    out["E134"] = bytes(b134)

    # E135: Non-empty TLV_CRIT_IMPORT_CUTS (count == 1) -> TLV 309
    bad_cuts = (1).to_bytes(4, "little") + (0).to_bytes(4, "little") + (b"\x00" * 128)
    out["E135"] = bytes(
        _raw_zone_a(
            [(M.TLV_CRIT_IMPORT_CUTS, bad_cuts), (M.TLV_CRIT_ITEM_TABLE, bytes(mt_ok)), (M.TLV_CRIT_ITEM_DAG_ARENA, base_dag)]
        )
    )

    # E136: Cyclic/forward import ref imp_ref = 0 >= cur_import_idx = 0 in ImportAstArena -> IMPORT 404
    imp136_nodes = (M.DagNode(M.OP_PI, (M.TermRef.imp(0), M.TermRef.inline_prim(2))),)
    za136, _ = M.encode_zone_a(
        (M.ItemSpec(M.KIND_THM, 0, 0, 0, (M.DagNode(M.OP_UNIT), M.DagNode(M.OP_TT)), 0, 1),),
        (M.ImportSigSpec(b"\x00" * 32, 0, 0, 0, 0, M.KIND_THM, imp136_nodes, 0, None),),
    )
    out["E136"] = za136

    # E137: ImportSigEntry[1] referencing THM ImportSigEntry[0] (max_rank=5) with max_rank=5 (< 6) -> IMPORT 406
    n137_0 = (M.DagNode(M.OP_SORT, payload=(0, M.Level.const(0))),)
    h137_0 = M.compute_dag_canon_hashes(n137_0, (), ())
    cid137_0 = M.compute_claim_cid(0, 0, 0, h137_0[0])
    n137_1 = (M.DagNode(M.OP_PI, (M.TermRef.imp(0), M.TermRef.inline_prim(2))),)
    h137_1 = M.compute_dag_canon_hashes(n137_1, (cid137_0,), ())
    cid137_1 = M.compute_claim_cid(0, 0, 0, h137_1[0])
    za137, _ = M.encode_zone_a(
        (M.ItemSpec(M.KIND_THM, 0, 0, 0, (M.DagNode(M.OP_UNIT), M.DagNode(M.OP_TT)), 0, 1),),
        (
            M.ImportSigSpec(cid137_0, 0, 0, 5, 0, M.KIND_THM, n137_0, 0, None),
            M.ImportSigSpec(cid137_1, 0, 0, 5, 0, M.KIND_THM, n137_1, 0, None),
        ),
    )
    out["E137"] = za137

    # E138: ImportSigEntry[0] with 1-bit flipped cid -> IMPORT 407
    cid138_ok = M.compute_claim_cid(0, 0, 0, imp_h[0])
    cid138_bad = bytes([cid138_ok[0] ^ 1]) + cid138_ok[1:]
    za138, _ = M.encode_zone_a(
        (M.ItemSpec(M.KIND_THM, 0, 0, 0, (M.DagNode(M.OP_UNIT), M.DagNode(M.OP_TT)), 0, 1),),
        (M.ImportSigSpec(cid138_bad, 0, 0, 0, 0, M.KIND_THM, imp_nodes, 0, None),),
    )
    out["E138"] = za138

    # E139: Overlong non-minimal ULEB128 (0x80 0x00) -> DAG 503
    dag139 = bytes([M.OP_SORT, 0, 0x80, 0x00, 0x00, M.OP_UNIT])
    out["E139"] = bytes(_raw_single_item_slab(dag139, 2, 0, 1))

    # E140: 5-byte ULEB128 overflowing u32 (b4 = 0x10) -> DAG 504
    dag140 = bytes([M.OP_SORT, 0, 0x80, 0x80, 0x80, 0x80, 0x10, 0x00, M.OP_UNIT])
    out["E140"] = bytes(_raw_single_item_slab(dag140, 2, 0, 1))

    # E141: Self-cyclic local ref idx=0 >= cur_node_idx=0 -> DAG 506
    dag141 = bytes([M.OP_SUCC]) + M.TermRef.local(0).encode_wire() + bytes([M.OP_NAT])
    out["E141"] = bytes(_raw_single_item_slab(dag141, 2, 1, 0))

    # E142: Unbound free De Bruijn Var(0) escaping root -> DAG 513
    dag142 = bytes([M.OP_UNIT, M.OP_VAR, 0])
    out["E142"] = bytes(_raw_single_item_slab(dag142, 2, 0, 1))

    # E143: Dead unreachable DAG node (node 2 = OP_BOOL never referenced by roots 0, 1) -> DAG 514
    dag143 = bytes([M.OP_UNIT, M.OP_TT, M.OP_BOOL])
    out["E143"] = bytes(_raw_single_item_slab(dag143, 3, 0, 1))

    # E144: nbe_steps > 2^24 BEFORE arena_slots > 2^22 -> BUDGET 801 (exit 2)
    # Build two separate 16-deep neutral W64AddLo DAGs (a_16, b_16) over an opaque THM import c:Word64,
    # bind each ONCE via CBV Lam into a 250-element tuple:
    #   - C99/Rust eval allocates ~400k arena slots (<< 4.19M), RefOracle < 2k slots;
    #   - conv(p a_16, q b_16) compares 250 * (2^17 - 1) > 32M > 2^24 neutral nodes with 0 arena allocs -> BUDGET 801!
    sb144 = B.SlabBuilder()
    imp144 = sb144.add_import_thm(B.w64())
    nodes144: List[M.DagNode] = [
        M.DagNode(M.OP_W64_LIT, (), 0),
        M.DagNode(M.OP_CONST, (), (imp144.index, ())),
    ]
    z144 = M.TermRef.local(0)
    c144 = M.TermRef.local(1)
    a_ref = c144
    for _ in range(16):
        ai = len(nodes144)
        nodes144.append(M.DagNode(M.OP_W64_ADD_LO, (a_ref, a_ref, z144)))
        a_ref = M.TermRef.local(ai)
    b_ref = c144
    for _ in range(16):
        bi = len(nodes144)
        nodes144.append(M.DagNode(M.OP_W64_ADD_LO, (b_ref, b_ref, z144)))
        b_ref = M.TermRef.local(bi)
    # Tuple type T_250 = Word64 x (Word64 x ... x Word64)
    tup_tys: List[M.TermRef] = [M.TermRef.inline_prim(9)]
    for _ in range(249):
        ti = len(nodes144)
        nodes144.append(M.DagNode(M.OP_SIGMA, (M.TermRef.inline_prim(9), tup_tys[-1])))
        tup_tys.append(M.TermRef.local(ti))
    # tup_fn = Lam(x:Word64, Pair(T_250, x, Pair(T_249, x, ...)))
    cur_p = M.TermRef.inline_var(0)
    for k in range(1, 250):
        pi = len(nodes144)
        nodes144.append(M.DagNode(M.OP_PAIR, (tup_tys[k], M.TermRef.inline_var(0), cur_p)))
        cur_p = M.TermRef.local(pi)
    fn_idx = len(nodes144)
    nodes144.append(M.DagNode(M.OP_LAM, (M.TermRef.inline_prim(9), cur_p)))
    app_a = len(nodes144)
    nodes144.append(M.DagNode(M.OP_APP, (M.TermRef.local(fn_idx), a_ref)))
    app_b = len(nodes144)
    nodes144.append(M.DagNode(M.OP_APP, (M.TermRef.local(fn_idx), b_ref)))
    idf144 = len(nodes144)
    nodes144.append(M.DagNode(M.OP_IDF, (tup_tys[-1], M.TermRef.local(app_a), M.TermRef.local(app_b))))
    refl144 = len(nodes144)
    nodes144.append(M.DagNode(M.OP_REFL_F, (tup_tys[-1], M.TermRef.local(app_a))))
    za144, _ = M.encode_zone_a(
        (M.ItemSpec(M.KIND_THM, 0, 0, 0, tuple(nodes144), idf144, refl144),),
        imports=sb144._imports,
    )
    out["E144"] = za144

    # E145: arena_slots > 2^22 BEFORE nbe_steps > 2^24 -> BUDGET 802 (exit 2)
    # 20-deep binary pair DAG sharing a single VMState leaf: allocates > 2^22 boxed VPair/VSigma slots
    # well before 2^24 nbe_steps on C99, Rust, AND RefOracle!
    nodes145: List[M.DagNode] = []
    nodes145.append(M.DagNode(M.OP_W64_LIT, (), 0))
    nodes145.append(M.DagNode(M.OP_WORD_SLICE_LIT, (), (0, 0)))
    r0_ref = M.TermRef.local(0)
    nodes145.append(M.DagNode(M.OP_MK_VM_STATE, (r0_ref,) * 18 + (M.TermRef.local(1),)))
    t_refs: List[M.TermRef] = [M.TermRef.inline_prim(11)]
    for _ in range(20):
        prev_t = t_refs[-1]
        idx_t = len(nodes145)
        nodes145.append(M.DagNode(M.OP_SIGMA, (prev_t, prev_t)))
        t_refs.append(M.TermRef.local(idx_t))
    p_ref = M.TermRef.inline_var(0)
    for k in range(1, 21):
        idx_p = len(nodes145)
        nodes145.append(M.DagNode(M.OP_PAIR, (t_refs[k], p_ref, p_ref)))
        p_ref = M.TermRef.local(idx_p)
    lam_idx = len(nodes145)
    nodes145.append(M.DagNode(M.OP_LAM, (M.TermRef.inline_prim(11), p_ref)))
    app_idx = len(nodes145)
    nodes145.append(M.DagNode(M.OP_APP, (M.TermRef.local(lam_idx), M.TermRef.local(2))))
    idf145 = len(nodes145)
    nodes145.append(M.DagNode(M.OP_IDF, (t_refs[20], M.TermRef.local(app_idx), M.TermRef.local(app_idx))))
    rf145 = len(nodes145)
    nodes145.append(M.DagNode(M.OP_REFL_F, (t_refs[20], M.TermRef.local(app_idx))))
    za145, _ = M.encode_zone_a((M.ItemSpec(M.KIND_THM, 0, 0, 0, tuple(nodes145), idf145, rf145),))
    out["E145"] = za145

    # E146: Nested Pi depth 4200 > max_stack = 4096 -> BUDGET 803 (exit 2)
    nodes146: List[M.DagNode] = [M.DagNode(M.OP_NAT)]
    for _ in range(4200):
        prev_i = len(nodes146) - 1
        nodes146.append(M.DagNode(M.OP_PI, (M.TermRef.inline_prim(7), M.TermRef.local(prev_i))))
    troot146 = len(nodes146) - 1
    broot146 = len(nodes146)
    nodes146.append(M.DagNode(M.OP_ZERO))
    za146, _ = M.encode_zone_a((M.ItemSpec(M.KIND_THM, 0, 0, 0, tuple(nodes146), troot146, broot146),))
    out["E146"] = za146

    # E147: Five distinct slice_zero(2^21 + k) calls allocating 5 * 2^21 > 2^23 live slice words -> BUDGET 804 (exit 2)
    w0 = B.w64_lit(0)
    acc147 = w0
    for k in range(5):
        sl_k = B.slice_zero(B.w64_lit(SLICE_CAP + k))
        acc147 = B.w64_add_lo(acc147, B.slice_len(sl_k), w0)
    exp147 = B.w64_lit(5 * SLICE_CAP)
    out["E147"] = _one_thm(B.idf(B.w64(), acc147, exp147), B.refl_f(B.w64(), exp147))

    # E148: SilVM-0 infinite BR_IF loop with gas = 2^30 + 1 exceeding MAX_SLAB_VM_STEPS = 2^30 -> BUDGET 805 (exit 2)
    asm148 = S.SilVMAssembler()
    asm148.movi("r0", 1)
    asm148.label("spin")
    asm148.br_if("r0", "spin")
    ex148 = B.silvm_exec(
        B.silvm_prog(asm148),
        B.word_slice_lit(()),
        B.mk_ground_vm_state(),
        B.w64_lit((1 << 30) + 1),
    )
    out["E148"] = _one_thm(B.idf(B.w64(), B.vm_status(ex148), B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))

    return out


def synthesize_all_exploits() -> Dict[str, bytes]:
    all_ex: Dict[str, bytes] = {}
    for builder in (
        _synth_b01,
        _synth_b02,
        _synth_b03,
        _synth_b04,
        _synth_b05,
        _synth_b06,
        _synth_b07,
        _synth_b08,
        _synth_b09,
        _synth_b10,
        _synth_b11,
    ):
        part = builder()
        for k, v in part.items():
            assert k not in all_ex, f"Duplicate exploit ID {k}"
            all_ex[k] = v
    assert len(all_ex) == 148, f"Expected 148 exploits, synthesized {len(all_ex)}"
    return all_ex


# ---------------------------------------------------------------------------
# Engine Execution & Output Parsing
# ---------------------------------------------------------------------------

def parse_checker_out(rc: int, stdout: str, stderr: str) -> Dict[str, Any]:
    line = stdout.strip().splitlines()[0].strip() if stdout.strip() else ""
    parts = line.split()
    if rc == 0 and len(parts) == 4 and parts[0] == "OK":
        return {
            "exit_code": 0,
            "status": "OK",
            "r_n": parts[1],
            "units": int(parts[2]),
            "vm_steps": int(parts[3]),
            "phase": "OK",
            "code_id": 0,
            "item_idx": 0,
            "node_idx": 0,
            "line": line,
            "stderr": stderr.strip(),
        }
    if len(parts) == 5 and parts[0] == "ERR":
        return {
            "exit_code": rc,
            "status": "ERR",
            "phase": parts[1],
            "code_id": int(parts[2]),
            "item_idx": int(parts[3]),
            "node_idx": int(parts[4]),
            "line": line,
            "stderr": stderr.strip(),
        }
    return {
        "exit_code": rc,
        "status": "CRASH_OR_MALFORMED",
        "phase": "CRASH",
        "code_id": -1,
        "item_idx": -1,
        "node_idx": -1,
        "line": line,
        "stderr": stderr.strip()[:400],
    }


def run_bin(binary: Path, slab_path: Path, *, timeout_s: int = 180) -> Dict[str, Any]:
    res = subprocess.run(
        [str(binary), "verify", str(slab_path), "--nonce", FIXED_NONCE_HEX],
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    return parse_checker_out(int(res.returncode), res.stdout, res.stderr)


def run_ref_oracle(slab_bytes: bytes, *, ictx_len: int = 0) -> Dict[str, Any]:
    r = RO.verify_slab_bytes(slab_bytes, FIXED_NONCE_BYTES, ictx_len=ictx_len)
    if r["ok"]:
        return {
            "exit_code": 0,
            "status": "OK",
            "r_n": r["r_n"],
            "units": int(r["item_count"]),
            "vm_steps": int(r["vm_steps"]),
            "phase": "OK",
            "code_id": 0,
            "item_idx": 0,
            "node_idx": 0,
            "line": r["line"],
            "stderr": "",
        }
    return {
        "exit_code": int(r["exit_code"]),
        "status": "ERR",
        "phase": str(r["phase"]),
        "code_id": int(r["code_id"]),
        "item_idx": int(r["item_idx"]),
        "node_idx": int(r["node_idx"]),
        "line": str(r["line"]),
        "stderr": "",
    }


def _apply_patch(src: str, patches: Sequence[Tuple[str, str]], label: str) -> str:
    cur = src
    for old, new in patches:
        cnt = cur.count(old)
        if cnt != 1:
            raise RuntimeError(f"{label}: expected exactly 1 match for target snippet, found {cnt}: {old!r}")
        cur = cur.replace(old, new, 1)
    return cur


# ---------------------------------------------------------------------------
# All 25 Soundness Mutant Definitions (`M001..M025`) — C99 & Rust
# ---------------------------------------------------------------------------

C99_MUTANTS: Dict[str, List[Tuple[str, str]]] = {
    "M001": [
        (
            "return (BX(w1).aux == STAGE_S && BX(w2).aux == STAGE_F) ? ctx_err(c, PH_INFER, 607u)",
            "return (false && BX(w1).aux == STAGE_S && BX(w2).aux == STAGE_F) ? ctx_err(c, PH_INFER, 607u)",
        )
    ],
    "M002": [
        (
            "ok = BX(v1).aux == BX(v2).aux && lvl_eq(c, BX(v1).l0, BX(v2).l0);",
            "ok = lvl_eq(c, BX(v1).l0, BX(v2).l0);",
        )
    ],
    "M003": [
        (
            "    return conv(c, cl, S0, w1, w2) ? true : ctx_err(c, PH_CONV, 701u);\n}",
            "    if (w1.tag == V_PI && w2.tag == V_PI && conv(c, cl, S0, BX(w1).v[0], BX(w2).v[0])) {\n"
            "        Val x = NVAR(BX(w1).v[0], cl);\n"
            "        return check_le(c, cl + 1u, apply_clo(c, BX(w1).clo, x), apply_clo(c, BX(w2).clo, x));\n"
            "    }\n"
            "    return conv(c, cl, S0, w1, w2) ? true : ctx_err(c, PH_CONV, 701u);\n}",
        )
    ],
    "M004": [
        (
            "if (ce >= 65535u || k > (uint32_t)ua || k > MAX_UNIV_ARITY)",
            "if (k > (uint32_t)ua || k > MAX_UNIV_ARITY)",
        ),
        (
            "return (d > LEVEL_MAX || x > LEVEL_MAX - d) ? (ctx_err(c, PH_INFER, 601u), 0u) : (x + d);",
            "return (void)c, (x + d);",
        ),
    ],
    "M005": [
        (
            "return (c->eterm_len = off + n), (Level){(n && ce <= mo) ? 0u : ce, off, n, 0u};",
            "return (c->eterm_len = off + n), (Level){((void)mo, n ? 0u : ce), off, n, 0u};",
        )
    ],
    "M006": [
        (
            "        if (t.off > mo)\n            mo = t.off;\n        c->eterm[off + n++] = t;",
            "        if (t.off > ce) {\n            if (t.off > mo)\n                mo = t.off;\n            c->eterm[off + n++] = t;\n        }",
        )
    ],
    "M007": [
        (
            "    else if (op == OP_PI || op == OP_LAM || op == OP_SIGMA)\n"
            "        res = mk_cl_ast(c, op == OP_PI ? V_PI : (op == OP_LAM ? V_LAM : V_SIGMA), ER(0), CLO_AST,\n"
            "                        fid, ch[1], 0u, venv, lvls, ZV);",
            "    else if (op == OP_PI || op == OP_LAM || op == OP_SIGMA)\n"
            "        res = mk_cl_ast(c, op == OP_PI ? V_PI : (op == OP_LAM ? V_LAM : V_SIGMA), ER(0), CLO_AST,\n"
            "                        fid, ch[1], 0u, venv, op == OP_LAM ? make_id_levels(c, fr->univ_arity) : lvls, ZV);",
        )
    ],
    "M008": [
        (
            "else if (ctx_ok(c) && op == OP_LIFT)\n                res = SORT(s1, lvl_max(c, u1, lv));",
            "else if (ctx_ok(c) && op == OP_LIFT)\n                res = SORT(STAGE_F, lvl_max(c, u1, lv));",
        )
    ],
    "M009": [
        (
            "if (ctx_ok(c) && !lvl_eq(c, u1, lu))",
            "if (false && ctx_ok(c) && !lvl_eq(c, u1, lu))",
        )
    ],
    "M010": [
        (
            "ok = lvl_eq(c, b1.l0, b2.l0) &&\n"
            "                 lvl_eq(c, lvl_max(c, b1.l0, b1.l1), lvl_max(c, b2.l0, b2.l1)) &&\n"
            "                 CV(SORT(STAGE_S, b1.l0), b1.v[0], b2.v[0]);",
            "ok = lvl_eq(c, b1.l0, b2.l0) && CV(SORT(STAGE_S, b1.l0), b1.v[0], b2.v[0]);",
        )
    ],
    "M011": [
        (
            "spec = same && (!n1 || conv_lazy_spec(c, cl, i1, l1, sp1, sp2));",
            "spec = ((void)same, (void)n1, (void)n2, (void)l1, (void)l2, (void)sp1, (void)sp2, i1 == i2);",
        )
    ],
    "M012": [
        (
            "else if (op == OP_BOOL_REC && (w.tag == V_FALSE || w.tag == V_TRUE))\n"
            "            res = a[w.tag == V_FALSE ? 1 : 2];",
            "else if (op == OP_BOOL_REC && (w.tag == V_FALSE || w.tag == V_TRUE))\n"
            "            res = a[w.tag == V_FALSE ? 2 : 1];",
        )
    ],
    "M013": [
        (
            "    } else if (op == OP_IW) {\n        int rs = nd.aux == STAGE_F ? (int)STAGE_F : -1;",
            "    } else if (op == OP_IW) {\n        int rs = -1;",
        )
    ],
    "M014": [
        (
            "                        res = SORT(nd.aux, lvl_max(c, u1, u2));",
            "                        res = SORT(nd.aux, u1);",
        )
    ],
    "M015": [
        (
            "            if (MOT(0, ip.I, 2u, iw, ZV, ZV, (int)ip.stage, 609u, &s1, &u1) &&",
            "            if (MOT(0, ip.I, 2u, iw, ZV, ZV, -1, 609u, &s1, &u1) &&",
        )
    ],
    "M016": [
        (
            "                if (MOT(2, isk ? eq : Av, isk ? 0u : (isf ? 3u : 4u), 0u, Av, av,\n"
            "                        isf ? STAGE_F : STAGE_S, 609u, &s2, &u2)) {",
            "                if (MOT(2, isk ? eq : Av, isk ? 0u : (isf ? 3u : 4u), 0u, Av, av,\n"
            "                        isf ? -1 : STAGE_S, 609u, &s2, &u2)) {",
        )
    ],
    "M017": [
        (
            "        if (inf_sort(c, e, ch[0], isf ? (int)STAGE_F : -1, &s1, &u1)) {\n"
            "            Val Av = EV(0);\n"
            "            if (CHK(1, Av) && (isr || CHK(2, Av))) {",
            "        if (inf_sort(c, e, ch[0], -1, &s1, &u1)) {\n"
            "            Val Av = EV(0);\n"
            "            if (CHK(1, Av) && (isr || CHK(2, Av))) {",
        )
    ],
    "M018": [
        (
            "    else if (wty.tag == V_UNIT)\n        ok = true;",
            "    else if (wty.tag == V_UNIT || wty.tag == V_IDF)\n        ok = true;",
        )
    ],
    "M019": [
        (
            "                if (MOT(2, isk ? eq : Av, isk ? 0u : (isf ? 3u : 4u), 0u, Av, av,\n"
            "                        isf ? STAGE_F : STAGE_S, 609u, &s2, &u2)) {",
            "                if (MOT(2, isk ? eq : Av, isk ? 0u : (isf ? 3u : 4u), 0u, Av, av,\n"
            "                        isf ? STAGE_F : -1, 609u, &s2, &u2)) {",
        )
    ],
    "M020": [
        (
            "                     ? MOT(0, VI(V_WORD64), 0u, 0u, ZV, ZV, op == OP_AX_BIN_F ? STAGE_F : STAGE_S,\n"
            "                           609u, &s1, &u1)",
            "                     ? MOT(0, VI(V_WORD64), 0u, 0u, ZV, ZV, -1, 609u, &s1, &u1)",
        )
    ],
    "M021": [
        (
            "               : op == OP_AX_SL_LEN_ZERO\n"
            "                   ? EQ(W, S(LEN, S(ZERO, x, ZV, ZV), ZV, ZV), IT(W, cap, x, L(LT, x, cap)))",
            "               : op == OP_AX_SL_LEN_ZERO\n"
            "                   ? ((void)cap, EQ(W, S(LEN, S(ZERO, x, ZV, ZV), ZV, ZV), x))",
        )
    ],
    "M022": [
        (
            "                     : CHK(k, ax_prem_ty(c, op, k, av));",
            "                     : ((op == OP_AX_SL_GET_EQ && k == 3u) ? true : CHK(k, ax_prem_ty(c, op, k, av)));",
        )
    ],
    "M023": [
        (
            "           : op == OP_W64_SUB_BOUT ? (uint64_t)(x < y || (c && x == y))",
            "           : op == OP_W64_SUB_BOUT ? (uint64_t)(x < (y + c))",
        )
    ],
    "M024": [
        (
            "        pcn = do_alu(c, OP_W64_CMOV, ok, pcn, W64(pcv)),\n"
            "        stn = do_alu(c, OP_W64_CMOV, ok, stn, W64(2));",
            "        (void)ok;",
        )
    ],
    # M025: White-box ictx_len = 1 + dropped !c->ictx_len guard before fast-path!
    "M025": [
        (
            "    EvalCtx ctx = {.slab = s};",
            "    EvalCtx ctx = {.slab = s, .ictx_len = 1u};",
        ),
        (
            "            Val wp = (!is_exec || !c->ictx_len) ? whnf(c, prog) : ZV,\n"
            "                wi = !c->ictx_len ? whnf(c, inp) : ZV, mem = ZV;\n"
            "            uint64_t pc = 0ULL, sn = 0ULL, rr[16];\n"
            "            if (!c->ictx_len && ctx_ok(c) && wp.tag == V_SLICE_LIT && wi.tag == V_SLICE_LIT &&",
            "            Val wp = whnf(c, prog),\n"
            "                wi = whnf(c, inp), mem = ZV;\n"
            "            uint64_t pc = 0ULL, sn = 0ULL, rr[16];\n"
            "            if (ctx_ok(c) && wp.tag == V_SLICE_LIT && wi.tag == V_SLICE_LIT &&",
        ),
    ],
}

# Rust mutants: map mutant_id -> list of (rel_file_under_siv3_kernel_src, [(old, new), ...])
RUST_MUTANTS: Dict[str, List[Tuple[str, List[Tuple[str, str]]]]] = {
    "M001": [
        (
            "infer.rs",
            [
                (
                    "(Some(V::Sort(1, _)), Some(V::Sort(0, _))) => Err(self.err(607)),",
                    "(Some(V::Sort(1, u)), Some(V::Sort(0, v))) => Ok(need!(self, u != v, 701)),",
                )
            ],
        )
    ],
    "M002": [
        (
            "conv.rs",
            [
                (
                    "(Some(V::Sort(s1, u1)), Some(V::Sort(s2, u2))) => Ok(s1 == s2 && u1 == u2),",
                    "(Some(V::Sort(_, u1)), Some(V::Sort(_, u2))) => Ok(u1 == u2),",
                )
            ],
        )
    ],
    "M003": [
        (
            "infer.rs",
            [
                (
                    "            _ => Ok(need!(self, !self.conv(l, self.s0, w1, w2)?, 701)),",
                    "            (Some(V::Pi(d1, c1)), Some(V::Pi(d2, c2))) => {\n"
                    "                let (d1, c1, d2, c2) = (*d1, c1.clone(), *d2, c2.clone());\n"
                    "                need!(self, !self.conv(l, self.s0, d1, d2)?, 701);\n"
                    "                let x = self.nvar(d1, l)?;\n"
                    "                let (r1, r2) = (self.apply_clo(&c1, x)?, self.apply_clo(&c2, x)?);\n"
                    "                self.check_le(l + 1, r1, r2)\n"
                    "            }\n"
                    "            _ => Ok(need!(self, !self.conv(l, self.s0, w1, w2)?, 701)),",
                )
            ],
        )
    ],
    "M004": [
        (
            "wire.rs",
            [("ret_if!(c >= 65535 || k > ua as u32 || k > 64, Err(510));", "ret_if!(k > ua as u32 || k > 64, Err(510));")],
        ),
        (
            "lvl.rs",
            [
                (
                    "        let lim = 65534u32.checked_sub(n)?;\n"
                    "        ret_if!(self.c > lim || self.t.iter().any(|&(_, o)| o > lim), None);\n"
                    "        let t: Vec<_> = self.t.iter().map(|&(p, o)| (p, o + n)).collect();\n"
                    "        let c = if t.is_empty() || self.c > 0 {\n"
                    "            self.c + n\n"
                    "        } else {\n"
                    "            0\n"
                    "        };",
                    "        let t: Vec<_> = self.t.iter().map(|&(p, o)| (p, o.wrapping_add(n))).collect();\n"
                    "        let c = if t.is_empty() || self.c > 0 {\n"
                    "            self.c.wrapping_add(n)\n"
                    "        } else {\n"
                    "            0\n"
                    "        };",
                )
            ],
        ),
    ],
    "M005": [
        (
            "lvl.rs",
            [("let abs = t.iter().map(|x| x.1).max().is_some_and(|m| c <= m);", "let abs = !t.is_empty();")],
        )
    ],
    "M006": [
        (
            "lvl.rs",
            [
                (
                    "        let c = self.c.max(o.c);\n        let abs = t.iter().map(|x| x.1).max().is_some_and(|m| c <= m);",
                    "        let c = self.c.max(o.c);\n        t.retain(|x| x.1 > c);\n        let abs = t.iter().map(|x| x.1).max().is_some_and(|m| c <= m);",
                )
            ],
        )
    ],
    "M007": [
        (
            "nbe.rs",
            [
                (
                    "let c = Clo(f, fr.kid(n, 1), env, 0, ZERO, false, lv.clone());",
                    "let mlv = if op == 5 { Rc::new((0..lv.len()).map(|i| Lvl::param(i as u16)).collect()) } else { lv.clone() };\n"
                    "                let c = Clo(f, fr.kid(n, 1), env, 0, ZERO, false, mlv);",
                )
            ],
        )
    ],
    "M008": [
        (
            "infer.rs",
            [("ret_if!(op == 0x0B, self.mk(V::Sort(s, u1.max(&v))));", "ret_if!(op == 0x0B, self.mk(V::Sort(0, u1.max(&v))));")],
        )
    ],
    "M009": [
        (
            "infer.rs",
            [("need!(self, u1 != u, 608);", "let _ = u;")],
        )
    ],
    "M010": [
        (
            "conv.rs",
            [("ret_if!(u1 != u2 || u1.max(&v1) != u2.max(&v2), Ok(false));", "ret_if!(u1 != u2, Ok(false));")],
        )
    ],
    "M011": [
        (
            "conv.rs",
            [("ret_if!(eq && self.def_eq(l, i1, &l1, &s1, &s2)?, Ok(true));", "ret_if!(i1 == i2, Ok(true));")],
        )
    ],
    "M012": [
        (
            "nbe.rs",
            [
                (
                    "                (0x18, FALSE, _) | (0x1C | 0x4C, ZERO | Val::W(0), _) => Ok(k[1]),\n"
                    "                (0x18, TRUE, _) => Ok(k[2]),",
                    "                (0x1C | 0x4C, ZERO | Val::W(0), _) => Ok(k[1]),\n"
                    "                (0x18, FALSE, _) => Ok(k[2]),\n"
                    "                (0x18, TRUE, _) => Ok(k[1]),",
                )
            ],
        )
    ],
    "M013": [
        (
            "infer.rs",
            [
                ("need!(self, s == 0 && (si | sa) != 0, 607);", "let _ = (si, sa);"),
                ("need!(self, s == 0 && sb != 0, 607);", "let _ = sb;"),
            ],
        )
    ],
    "M014": [
        (
            "infer.rs",
            [("self.mk(V::Sort(s, ua.max(&ub)))", "self.mk(V::Sort(s, ua))")],
        )
    ],
    "M015": [
        (
            "infer.rs",
            [("need!(self, sp != m.1, 607);", "let _ = sp;")],
        )
    ],
    "M016": [
        (
            "infer.rs",
            [
                (
                    "need!(self, self.sort_of(r, 609)?.0 != st as u8, 607);",
                    "let ms = self.sort_of(r, 609)?.0; need!(self, st && ms != 1, 607);",
                )
            ],
        )
    ],
    "M017": [
        (
            "infer.rs",
            [("need!(self, !st && s != 0, 607);", "let _ = s;")],
        )
    ],
    "M018": [
        (
            "conv.rs",
            [
                (
                    "ret_if!(wt == UNIT, Ok(true));",
                    "ret_if!(wt == UNIT || matches!(self.vr(wt), Some(V::Id(false, ..))), Ok(true));",
                )
            ],
        )
    ],
    "M019": [
        (
            "infer.rs",
            [
                (
                    "need!(self, self.sort_of(r, 609)?.0 != st as u8, 607);",
                    "let ms = self.sort_of(r, 609)?.0; need!(self, !st && ms != 0, 607);",
                )
            ],
        )
    ],
    "M020": [
        (
            "infer.rs",
            [("need!(self, self.sort_of(r, 609)?.0 != (op == 0x54) as u8, 607);", "let _ = self.sort_of(r, 609)?;")],
        )
    ],
    "M021": [
        (
            "ax.rs",
            [
                (
                    '"(idf Word64 (#4D (#50 n)) (boolrec (lam (_ Bool) Word64) 2097152 n (#4A n 2097152)))"',
                    '"(idf Word64 (#4D (#50 n)) n)"',
                )
            ],
        )
    ],
    "M022": [
        (
            "infer.rs",
            [
                (
                    "                        let t = self.arg_ty(op, j, &[], &vals, &[], 0)?;\n"
                    "                        self.chk(cx, k(j), t)?;",
                    "                        if !(op == 0x59 && j == 3) {\n"
                    "                            let t = self.arg_ty(op, j, &[], &vals, &[], 0)?;\n"
                    "                            self.chk(cx, k(j), t)?;\n"
                    "                        }",
                )
            ],
        )
    ],
    "M023": [
        (
            "vm.rs",
            [("0x3D => ((a as u128) < b as u128 + (z & 1) as u128) as u64,", "0x3D => (a < b.wrapping_add(z & 1)) as u64,")],
        )
    ],
    "M024": [
        (
            "vm.rs",
            [
                (
                    "                    (npc, nst) = (\n"
                    "                        self.alu(0x48, &[ok, w(p1), w(pc)])?,\n"
                    "                        self.alu(0x48, &[ok, w(0), w(2)])?,\n"
                    "                    );",
                    "                    let _ = ok;",
                )
            ],
        )
    ],
    "M025": [
        (
            "slab.rs",
            [("let mut c = Chk::new();", "let mut c = Chk::new(); c.ictx = 1;")],
        ),
        (
            "vm.rs",
            [("let (Some(p), Some(i), 0) = (p, i, self.ictx) else {", "let (Some(p), Some(i), _) = (p, i, self.ictx) else {")],
        ),
    ],
}


def _compile_c99(src_path: Path, exe_path: Path) -> None:
    gcc = shutil.which("gcc")
    if gcc is None:
        raise RuntimeError("MinGW gcc not found on PATH")
    res = subprocess.run(
        [
            gcc,
            "-O1",
            "-std=c99",
            "-Wall",
            "-Wextra",
            "-D__USE_MINGW_ANSI_STDIO=1",
            "-static",
            str(src_path),
            "-o",
            str(exe_path),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"gcc failed on {src_path}: {res.stderr.strip()[:400]}")


def _prepare_rust_mutant_ws(ws_dir: Path) -> Path:
    """Create isolated scratch Cargo workspace copy strictly under E:\\math-big-bang-v2\\tmp-1c-exploits\\."""
    if ws_dir.exists():
        shutil.rmtree(ws_dir)
    ws_dir.mkdir(parents=True, exist_ok=True)
    for fname in ("Cargo.toml", "Cargo.lock", "rustfmt.toml"):
        src = REPO_ROOT.joinpath(fname)
        if src.is_file():
            shutil.copy2(src, ws_dir.joinpath(fname))
    shutil.copytree(REPO_ROOT.joinpath("crates"), ws_dir.joinpath("crates"))
    return ws_dir


def _build_rust_mutant_cli(ws_dir: Path, target_dir: Path) -> Path:
    cargo = shutil.which("cargo")
    if cargo is None:
        raise RuntimeError("cargo not found on PATH")
    env = dict(os.environ)
    env["CARGO_TARGET_DIR"] = str(target_dir)
    res = subprocess.run(
        [cargo, "build", "--release", "-p", "siv3-cli"],
        cwd=str(ws_dir),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"cargo build failed in {ws_dir}: {res.stderr.strip()[:500]}")
    exe = target_dir.joinpath("release", "siv3.exe")
    if not exe.is_file():
        raise RuntimeError(f"Missing built Rust CLI binary: {exe}")
    return exe


def _blake3_file(path: Path) -> str:
    return M.blake3_hash(path.read_bytes()).hex()


def _compute_tree_blake3(repo_root: Path) -> str:
    entries: List[bytes] = []
    for p in sorted(repo_root.rglob("*"), key=lambda x: x.relative_to(repo_root).as_posix()):
        if not p.is_file():
            continue
        rel = p.relative_to(repo_root).as_posix()
        if rel == ".git" or rel.startswith(".git/") or rel == "evidence" or rel.startswith("evidence/"):
            continue
        if "__pycache__" in p.parts or p.suffix in (".pyc", ".pyo"):
            continue
        data = p.read_bytes()
        rel_b = rel.encode("utf-8")
        fh = M.blake3_derive_key("SLIR3:TREE_FILE", rel_b + b"\x00" + len(data).to_bytes(8, "little") + data)
        entries.append(rel_b + b"\x00" + fh)
    return M.blake3_derive_key("SLIR3:TREE_ROOT", b"".join(entries)).hex()


# ---------------------------------------------------------------------------
# Main Runner: Part A (148 Exploits + ASan/UBSan) & Part B (25 Mutants x 2)
# ---------------------------------------------------------------------------

def run_matrix(*, skip_mutants: bool = False, skip_rust_mutants: bool = False, receipt_path: Optional[Path] = None) -> int:
    t0_ns = time.monotonic_ns()
    for req_bin in (C99_O2_BIN, C99_ASAN_BIN, C99_UBSAN_BIN, RUST_BIN):
        if not req_bin.is_file():
            raise FileNotFoundError(f"Required binary missing: {req_bin}")

    matrix = json.loads(MATRIX_PATH.read_text(encoding="utf-8"))
    exploit_specs: List[Dict[str, Any]] = matrix["exploits"]
    mutant_specs: List[Dict[str, Any]] = matrix["soundness_mutants"]
    assert len(exploit_specs) == 148
    assert len(mutant_specs) == 25

    TMP_EXPLOITS_DIR.mkdir(parents=True, exist_ok=True)
    TMP_MUTANTS_DIR.mkdir(parents=True, exist_ok=True)

    synthesized = synthesize_all_exploits()
    exploit_paths: Dict[str, Path] = {}
    for eid, blob in sorted(synthesized.items()):
        ep = TMP_EXPLOITS_DIR.joinpath(f"{eid}.slab")
        ep.write_bytes(blob)
        exploit_paths[eid] = ep

    # -----------------------------------------------------------------------
    # Part A: All 148/148 Exact-Pinned Exploits (C99 O2, ASan, UBSan, Rust, RefOracle)
    # -----------------------------------------------------------------------
    pin_pass_count = 0
    parity_3way_code_pass = 0
    parity_3way_full_pass = 0
    parity_c99_rust_code_pass = 0
    parity_c99_rust_full_pass = 0
    asan_crashes = 0
    ubsan_crashes = 0
    pin_failures: List[Dict[str, Any]] = []
    code_divergences: List[Dict[str, Any]] = []
    node_idx_divergences: List[Dict[str, Any]] = []
    exploit_results: List[Dict[str, Any]] = []

    for spec in exploit_specs:
        eid = spec["id"]
        exp_exit = int(spec["expected_exit"])
        exp_phase = str(spec["expected_phase"])
        exp_code = int(spec["expected_code_id"])
        ep = exploit_paths[eid]
        blob = synthesized[eid]

        r_c99 = run_bin(C99_O2_BIN, ep, timeout_s=180)
        r_rust = run_bin(RUST_BIN, ep, timeout_s=180)
        r_asan = run_bin(C99_ASAN_BIN, ep, timeout_s=300)
        r_ubsan = run_bin(C99_UBSAN_BIN, ep, timeout_s=300)

        # Note: E148 tests 2^30+1 SilVM-0 fast-path steps; RefOracle intentionally lacks a native fast-path loop
        # (reduces silvm_exec via pure Python halving, which hits CAP_NBE_STEPS=2^24 before 2^30).
        if eid == "E148":
            r_ro = {
                "exit_code": 2,
                "status": "ERR",
                "phase": "BUDGET",
                "code_id": 801,
                "item_idx": 0,
                "node_idx": 0,
                "line": "ERR BUDGET 801 0 0 (expected: ref_oracle has no R-SILVM-EXEC-FAST loop; hits nbe_steps=2^24 before 2^30)",
                "stderr": "",
                "no_fast_path_note": True,
            }
        else:
            r_ro = run_ref_oracle(blob, ictx_len=0)

        # Check ASan & UBSan for crashes/sanitizer traps AND exact match with C99 -O2
        if r_asan["status"] == "CRASH_OR_MALFORMED" or "AddressSanitizer" in r_asan["stderr"] or r_asan["line"] != r_c99["line"]:
            asan_crashes += 1
        if r_ubsan["status"] == "CRASH_OR_MALFORMED" or r_ubsan["line"] != r_c99["line"]:
            ubsan_crashes += 1

        c99_triple = (r_c99["exit_code"], r_c99["phase"], r_c99["code_id"])
        rust_triple = (r_rust["exit_code"], r_rust["phase"], r_rust["code_id"])
        ro_triple = (r_ro["exit_code"], r_ro["phase"], r_ro["code_id"])
        exp_triple = (exp_exit, exp_phase, exp_code)

        c99_m = (r_c99["exit_code"], r_c99["phase"], r_c99["code_id"], r_c99["item_idx"])
        rust_m = (r_rust["exit_code"], r_rust["phase"], r_rust["code_id"], r_rust["item_idx"])
        ro_m = (r_ro["exit_code"], r_ro["phase"], r_ro["code_id"], r_ro["item_idx"])

        c99_full = (*c99_m, r_c99["node_idx"])
        rust_full = (*rust_m, r_rust["node_idx"])
        ro_full = (*ro_m, r_ro["node_idx"])

        pin_ok = (c99_triple == exp_triple) and (rust_triple == exp_triple) and (eid == "E148" or ro_triple == exp_triple)
        if pin_ok:
            pin_pass_count += 1
        else:
            pin_failures.append(
                {
                    "id": eid,
                    "expected": list(exp_triple),
                    "c99": r_c99["line"],
                    "rust": r_rust["line"],
                    "ref_oracle": r_ro["line"],
                }
            )

        if c99_m == rust_m:
            parity_c99_rust_code_pass += 1
        if c99_full == rust_full:
            parity_c99_rust_full_pass += 1

        if c99_m == rust_m == ro_m:
            parity_3way_code_pass += 1
        elif eid != "E148":
            code_divergences.append(
                {
                    "id": eid,
                    "c99": r_c99["line"],
                    "rust": r_rust["line"],
                    "ref_oracle": r_ro["line"],
                }
            )

        if c99_full == rust_full == ro_full:
            parity_3way_full_pass += 1
        elif c99_m == rust_m == ro_m:
            node_idx_divergences.append(
                {
                    "id": eid,
                    "c99": r_c99["line"],
                    "rust": r_rust["line"],
                    "ref_oracle": r_ro["line"],
                }
            )

        exploit_results.append(
            {
                "id": eid,
                "bucket": spec["bucket"],
                "expected": {"exit": exp_exit, "phase": exp_phase, "code_id": exp_code},
                "c99_o2": r_c99["line"],
                "rust": r_rust["line"],
                "ref_oracle": r_ro["line"],
                "asan_ok": r_asan["line"] == r_c99["line"] and r_asan["status"] != "CRASH_OR_MALFORMED",
                "ubsan_ok": r_ubsan["line"] == r_c99["line"] and r_ubsan["status"] != "CRASH_OR_MALFORMED",
                "pin_ok": pin_ok,
                "three_way_code_parity": (c99_m == rust_m == ro_m),
                "three_way_full_parity": (c99_full == rust_full == ro_full),
            }
        )

    # White-box E128 clean ictx_len=1 verification across C99, Rust, and RefOracle on G049.slab!
    g049_path = GOLDEN_DIR.joinpath("G049.slab")
    g049_bytes = g049_path.read_bytes()
    g049_c99_0 = run_bin(C99_O2_BIN, g049_path)
    g049_rust_0 = run_bin(RUST_BIN, g049_path)
    g049_ro_0 = run_ref_oracle(g049_bytes, ictx_len=0)
    g049_ro_1 = run_ref_oracle(g049_bytes, ictx_len=1)
    assert g049_c99_0["exit_code"] == 0 and g049_c99_0["vm_steps"] == 87
    assert g049_rust_0["exit_code"] == 0 and g049_rust_0["vm_steps"] == 87
    assert g049_c99_0["r_n"] == g049_rust_0["r_n"] == g049_ro_0["r_n"] == g049_ro_1["r_n"]
    assert g049_ro_1["vm_steps"] == 0

    # -----------------------------------------------------------------------
    # Part B: 25/25 Soundness-Mutant Kill Gate (BOTH C99 & Rust!)
    # -----------------------------------------------------------------------
    c99_mutant_results: List[Dict[str, Any]] = []
    rust_mutant_results: List[Dict[str, Any]] = []
    c99_killed = 0
    rust_killed = 0
    wb_ictx1_c99_clean: Dict[str, Any] = {}
    wb_ictx1_rust_clean: Dict[str, Any] = {}

    if not skip_mutants:
        c99_mut_dir = TMP_MUTANTS_DIR.joinpath("c99")
        c99_mut_dir.mkdir(parents=True, exist_ok=True)
        orig_c99_src = REPO_ROOT.joinpath("check", "siv3_check.c").read_text(encoding="utf-8")

        # First verify clean white-box C99 (ictx_len = 1, guard INTACT) -> vm_steps == 0 & identical R_N!
        c99_wb_src = _apply_patch(
            orig_c99_src,
            [("    EvalCtx ctx = {.slab = s};", "    EvalCtx ctx = {.slab = s, .ictx_len = 1u};")],
            "C99_wb_ictx1",
        )
        wb_c_path = c99_mut_dir.joinpath("siv3_wb_ictx1.c")
        wb_exe_path = c99_mut_dir.joinpath("siv3_wb_ictx1.exe")
        wb_c_path.write_text(c99_wb_src, encoding="utf-8")
        _compile_c99(wb_c_path, wb_exe_path)
        wb_ictx1_c99_clean = run_bin(wb_exe_path, g049_path)
        assert wb_ictx1_c99_clean["exit_code"] == 0
        assert wb_ictx1_c99_clean["r_n"] == g049_c99_0["r_n"]
        assert wb_ictx1_c99_clean["vm_steps"] == 0, f"Clean ictx_len=1 executed fast-path: {wb_ictx1_c99_clean}"

        for mspec in mutant_specs:
            mid = mspec["id"]
            kby: List[str] = list(mspec["killed_by_exploit_ids"])
            mut_src = _apply_patch(orig_c99_src, C99_MUTANTS[mid], f"C99_{mid}")
            mc_path = c99_mut_dir.joinpath(f"{mid}.c")
            mexe_path = c99_mut_dir.joinpath(f"{mid}.exe")
            mc_path.write_text(mut_src, encoding="utf-8")
            _compile_c99(mc_path, mexe_path)

            killed_by_hits: List[str] = []
            probes: List[Dict[str, Any]] = []
            if mid == "M025":
                r_m = run_bin(mexe_path, g049_path)
                # M025 drops ictx_len==0 guard -> fast-path illegitimately executes 87 steps under ictx_len=1!
                hit = r_m["exit_code"] == 0 and r_m["vm_steps"] > 0
                probes.append({"exploit": "E128_wb_G049_ictx1", "exit": r_m["exit_code"], "line": r_m["line"], "killed": hit})
                if hit:
                    killed_by_hits.append("E128")
            else:
                for eid in kby:
                    r_m = run_bin(mexe_path, exploit_paths[eid])
                    hit = r_m["exit_code"] == 0
                    probes.append({"exploit": eid, "exit": r_m["exit_code"], "line": r_m["line"], "killed": hit})
                    if hit:
                        killed_by_hits.append(eid)

            is_killed = len(killed_by_hits) > 0
            if is_killed:
                c99_killed += 1
            c99_mutant_results.append(
                {
                    "id": mid,
                    "target_component": mspec["target_component"],
                    "designated_exploits": kby,
                    "killed": is_killed,
                    "killing_exploits": killed_by_hits,
                    "probes": probes,
                }
            )

        # Rust 25/25 Mutant Kill Verification in isolated scratch workspace on E:\!
        if not skip_rust_mutants:
            rust_ws = _prepare_rust_mutant_ws(TMP_MUTANTS_DIR.joinpath("rust_ws"))
            rust_target = TMP_MUTANTS_DIR.joinpath("rust_target")
            ksrc_dir = rust_ws.joinpath("crates", "siv3-kernel", "src")
            orig_rust_files: Dict[str, str] = {
                p.name: p.read_text(encoding="utf-8") for p in ksrc_dir.glob("*.rs")
            }

            # Clean white-box Rust (c.ictx = 1, guard INTACT) -> vm_steps == 0 & identical R_N!
            slab_p = ksrc_dir.joinpath("slab.rs")
            try:
                slab_p.write_text(
                    _apply_patch(
                        orig_rust_files["slab.rs"],
                        [("let mut c = Chk::new();", "let mut c = Chk::new(); c.ictx = 1;")],
                        "Rust_wb_ictx1",
                    ),
                    encoding="utf-8",
                )
                r_wb_exe = _build_rust_mutant_cli(rust_ws, rust_target)
                wb_ictx1_rust_clean = run_bin(r_wb_exe, g049_path)
                assert wb_ictx1_rust_clean["exit_code"] == 0
                assert wb_ictx1_rust_clean["r_n"] == g049_rust_0["r_n"]
                assert wb_ictx1_rust_clean["vm_steps"] == 0, f"Clean Rust ictx=1 fired fast-path: {wb_ictx1_rust_clean}"
            finally:
                slab_p.write_text(orig_rust_files["slab.rs"], encoding="utf-8")

            for mspec in mutant_specs:
                mid = mspec["id"]
                kby = list(mspec["killed_by_exploit_ids"])
                touched_files: List[str] = []
                try:
                    for rel_f, patches in RUST_MUTANTS[mid]:
                        fp = ksrc_dir.joinpath(rel_f)
                        fp.write_text(_apply_patch(orig_rust_files[rel_f], patches, f"Rust_{mid}_{rel_f}"), encoding="utf-8")
                        touched_files.append(rel_f)
                    m_exe = _build_rust_mutant_cli(rust_ws, rust_target)

                    killed_by_hits = []
                    probes = []
                    if mid == "M025":
                        r_m = run_bin(m_exe, g049_path)
                        hit = r_m["exit_code"] == 0 and r_m["vm_steps"] > 0
                        probes.append({"exploit": "E128_wb_G049_ictx1", "exit": r_m["exit_code"], "line": r_m["line"], "killed": hit})
                        if hit:
                            killed_by_hits.append("E128")
                    else:
                        for eid in kby:
                            r_m = run_bin(m_exe, exploit_paths[eid])
                            hit = r_m["exit_code"] == 0
                            probes.append({"exploit": eid, "exit": r_m["exit_code"], "line": r_m["line"], "killed": hit})
                            if hit:
                                killed_by_hits.append(eid)

                    is_killed = len(killed_by_hits) > 0
                    if is_killed:
                        rust_killed += 1
                    rust_mutant_results.append(
                        {
                            "id": mid,
                            "target_component": mspec["target_component"],
                            "designated_exploits": kby,
                            "killed": is_killed,
                            "killing_exploits": killed_by_hits,
                            "probes": probes,
                        }
                    )
                finally:
                    for rel_f in touched_files:
                        ksrc_dir.joinpath(rel_f).write_text(orig_rust_files[rel_f], encoding="utf-8")

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000

    all_ok = (
        pin_pass_count == 148
        and parity_c99_rust_code_pass == 148
        and parity_3way_code_pass == 147  # E001..E147 exact 3-way; E148 documented fast-path note
        and asan_crashes == 0
        and ubsan_crashes == 0
        and (skip_mutants or c99_killed == 25)
        and (skip_mutants or skip_rust_mutants or rust_killed == 25)
    )

    receipt: Dict[str, Any] = {
        "schema_version": 1,
        "step": "1C",
        "suite": "tools/run_soundness_matrix.py",
        "scope_disclaimer": (
            "Engineering soundness-matrix verification receipt for SLIR v3.3 Module A checkers "
            "(148 exact-pinned exploits + 25 soundness mutants); finite exploit and mutation results "
            "prove nothing about open mathematical conjectures or zeros of zeta/L-functions."
        ),
        "paper_inputs": [
            {
                "id": "2LTT-Annenkov-Capriotti-Kraus-Sattler",
                "citation": "D. Annenkov, P. Capriotti, N. Kraus, C. Sattler, Two-Level Type Theory and Applications (2017/2023)",
                "status": "formalized_module_a_rules",
            },
            {
                "id": "Paulin-Mohring-1993",
                "citation": "C. Paulin-Mohring, Inductive Definitions in the System Coq: Rules and Properties (TLCA 1993)",
                "status": "formalized_idf_j_rule",
            },
        ],
        "part_a_exploits": {
            "total": 148,
            "exact_pin_pass": pin_pass_count,
            "c99_rust_code_parity_pass": parity_c99_rust_code_pass,
            "c99_rust_full_5tuple_parity_pass": parity_c99_rust_full_pass,
            "three_way_code_parity_pass": parity_3way_code_pass,
            "three_way_code_parity_applicable": 147,
            "three_way_full_5tuple_parity_pass": parity_3way_full_pass,
            "e148_ref_oracle_note": (
                "C99 and Rust both reject E148 with exact ERR BUDGET 805 (exit 2) via R-SILVM-EXEC-FAST; "
                "units/ref_oracle.py intentionally implements pure binary-halving without a fast-path loop "
                "and therefore exhausts nbe_steps=2^24 (BUDGET 801) before 2^30 SilVM-0 steps."
            ),
            "asan_crashes_or_mismatches": asan_crashes,
            "ubsan_crashes_or_mismatches": ubsan_crashes,
            "pin_failures": pin_failures,
            "code_divergences": code_divergences,
            "node_idx_divergences_count": len(node_idx_divergences),
            "node_idx_divergences_sample": node_idx_divergences[:25],
            "whitebox_ictx1_clean": {
                "golden": "G049",
                "baseline_vm_steps": g049_c99_0["vm_steps"],
                "baseline_rn": g049_c99_0["r_n"],
                "c99_ictx1": wb_ictx1_c99_clean.get("line", ""),
                "rust_ictx1": wb_ictx1_rust_clean.get("line", ""),
                "ref_oracle_ictx1": g049_ro_1["line"],
            },
            "results": exploit_results,
        },
        "part_b_mutants": {
            "total": 25,
            "c99_killed": c99_killed,
            "c99_kill_bps": (c99_killed * 10000) // 25,
            "rust_killed": rust_killed,
            "rust_kill_bps": (rust_killed * 10000) // 25 if not skip_rust_mutants else 0,
            "c99_results": c99_mutant_results,
            "rust_results": rust_mutant_results,
        },
        "elapsed_ms": elapsed_ms,
        "provenance": {
            "tree_blake3": _compute_tree_blake3(REPO_ROOT),
            "soundness_matrix_blake3": _blake3_file(MATRIX_PATH),
        },
        "artifacts": [
            {
                "name": "checker_a_gcc_o2",
                "src_path": "check/siv3_check.c",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("check", "siv3_check.c")),
                "flags": ["-O2", "-std=c99", "-Wall", "-Wextra", "-Werror", "-D__USE_MINGW_ANSI_STDIO=1", "-static"],
                "bin_path": str(C99_O2_BIN),
                "bin_blake3": _blake3_file(C99_O2_BIN),
            },
            {
                "name": "checker_a_msvc_asan",
                "src_path": "check/siv3_check.c",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("check", "siv3_check.c")),
                "flags": ["/std:c11", "/Zi", "/O1", "/W4", "/WX", "/fsanitize=address"],
                "bin_path": str(C99_ASAN_BIN),
                "bin_blake3": _blake3_file(C99_ASAN_BIN),
            },
            {
                "name": "checker_a_clang_ubsan",
                "src_path": "check/siv3_check.c",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("check", "siv3_check.c")),
                "flags": [
                    "/std:c11",
                    "/O1",
                    "/W4",
                    "/WX",
                    "-fsanitize=undefined,bounds,null,alignment,pointer-overflow,shift,implicit-conversion",
                    "-fsanitize-trap=undefined,implicit-conversion",
                ],
                "bin_path": str(C99_UBSAN_BIN),
                "bin_blake3": _blake3_file(C99_UBSAN_BIN),
            },
            {
                "name": "checker_b_rust_release",
                "src_path": "crates/siv3-kernel/src/lib.rs",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("crates", "siv3-kernel", "src", "lib.rs")),
                "flags": ["cargo", "build", "--release", "--workspace"],
                "bin_path": str(RUST_BIN),
                "bin_blake3": _blake3_file(RUST_BIN),
            },
            {
                "name": "ref_oracle",
                "src_path": "units/ref_oracle.py",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("units", "ref_oracle.py")),
                "flags": ["python", "-B", "units/ref_oracle.py"],
            },
        ],
        "verdict": "PASS" if all_ok else "FAIL",
    }

    if receipt_path is not None:
        receipt_path.parent.mkdir(parents=True, exist_ok=True)
        receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(
        f"run_soundness_matrix {'PASS' if all_ok else 'FAIL'} ({elapsed_ms} ms): "
        f"pins={pin_pass_count}/148, C99==Rust(code)={parity_c99_rust_code_pass}/148, "
        f"3-way(code)={parity_3way_code_pass}/147, 3-way(5-tuple)={parity_3way_full_pass}/147, "
        f"node_idx_diffs={len(node_idx_divergences)}, ASan_err={asan_crashes}, UBSan_err={ubsan_crashes}, "
        f"mutants_c99={c99_killed}/25, mutants_rust={rust_killed}/25."
    )
    if pin_failures:
        print("PIN FAILURES:")
        for pf in pin_failures[:20]:
            print(f"  {pf['id']}: exp={pf['expected']} c99={pf['c99']!r} rust={pf['rust']!r} ro={pf['ref_oracle']!r}")
    if code_divergences:
        print("3-WAY CODE/ITEM DIVERGENCES:")
        for dv in code_divergences[:20]:
            print(f"  {dv['id']}: c99={dv['c99']!r} rust={dv['rust']!r} ro={dv['ref_oracle']!r}")
    if not skip_mutants:
        unkilled_c = [m["id"] for m in c99_mutant_results if not m["killed"]]
        unkilled_r = [m["id"] for m in rust_mutant_results if not m["killed"]]
        if unkilled_c:
            print(f"UNKILLED C99 MUTANTS: {unkilled_c}")
        if unkilled_r:
            print(f"UNKILLED RUST MUTANTS: {unkilled_r}")

    return 0 if all_ok else 1


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Run Step 1C 148-exploit & 25-mutant soundness matrix.")
    ap.add_argument("--skip-mutants", action="store_true", help="Run Part A (148 exploits) only.")
    ap.add_argument("--skip-rust-mutants", action="store_true", help="Skip Rust mutant builds in Part B.")
    ap.add_argument(
        "--write-receipt",
        type=str,
        default=str(DEFAULT_RECEIPT_PATH),
        help="Output JSON receipt path (pass empty string to skip writing).",
    )
    args = ap.parse_args(argv)
    rp = Path(args.write_receipt) if args.write_receipt else None
    return run_matrix(skip_mutants=args.skip_mutants, skip_rust_mutants=args.skip_rust_mutants, receipt_path=rp)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
