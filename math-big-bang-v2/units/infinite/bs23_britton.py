r"""Phase 3C Baumslag-Solitar `BS(2, 3)` Exact Arbitrary-Precision Britton's Lemma Engine.

Presentation:
    BS(2, 3) = < a, b | a b^2 a^{-1} = b^3 >

Spec: `spec/INFINITE_ENGINES_3C.md` §2.1 & `spec/SEMANTIC_ORACLE_GATE.md` §§3.4, 4 (`SM-20`).
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, ZERO 64-bit truncation!).

Features:
  1. Arbitrary-precision Python Britton's Lemma canonical HNN normal-form reducer (`bs23_reduce`),
     supporting arbitrarily large exponents (tested across `k in {1, 2, 10, 40, 64, 106}` and beyond).
  2. Exact signed 256-bit (4-limb) overflow-checked `SilVM-0` Britton normal-form checker (`BS23V301`),
     running full HNN reduction directly inside `SilVM-0` with zero untrusted trace hints.
  3. Ring-2 opposite-CCX (`siv3_check_gcc_o2.exe == siv3.exe`, `axiom_mask = 0`, `caps = 0`,
     `dead_slices = 0`) `.slab` builders for positive identities, non-trivialities, and anti-vacuity
     `Spec_BS23_Trivial(a^{106} b^{2^{106}} a^{-106}) -> Empty`.
  4. Controlled `SM-20a` mutant emitter (64-bit `i64` exponent truncation bug that passes Ring-2
     `C99 == Rust` on the false identity `a^{106} b^{2^{106}} a^{-106} = 1`).
"""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import silvm_asm as S  # noqa: E402
from units.infinite import (  # noqa: E402
    MAGIC_BS23,
    MASK64,
    build_and_verify_silvm_slab,
    emit_load_mem_const,
    emit_store_mem_const,
    i256_limbs_to_int,
    int_to_i256_limbs,
)

# Token kinds on the `BS23V301` WordSlice wire:
TOK_B_POW: int = 0
TOK_A_POS: int = 1
TOK_A_NEG: int = 2

BS23_MEM_WORDS: int = 1056
BS23_MAX_TOKENS: int = 512

# Exact unsigned 64-bit division-by-3 reciprocal constants:
# 3 * 0x5555555555555555 == 2^64 - 1, and mul_hi(x, 0xAAAAAAAAAAAAAAAB) >> 1 == x // 3 for ALL u64 x!
_DIV3_MAGIC: int = 0xAAAAAAAAAAAAAAAB
_DIV3_C5: int = 0x5555555555555555


class BS23NormalForm(NamedTuple):
    """Unique Britton/HNN normal form `b^{r_0} a^{eps_1} ... b^{r_{m-1}} a^{eps_m} b^{tail_b}`."""

    stack: Tuple[Tuple[int, int], ...]  # tuple of (rem_before_a, eps in {+1, -1})
    tail_b: int

    @property
    def is_trivial(self) -> bool:
        return len(self.stack) == 0 and self.tail_b == 0


# ---------------------------------------------------------------------------
# Arbitrary-Precision Exact Python Britton's Lemma Normal-Form Reducer
# ---------------------------------------------------------------------------

def bs23_reduce(tokens: Sequence[Tuple[int, int]]) -> BS23NormalForm:
    """Compute the UNIQUE canonical Britton/HNN normal form of `tokens` in `BS(2, 3)`.

    Tokens are `(kind, exp)` where:
      - `(TOK_B_POW, e)` represents `b^e` for arbitrary Python big-int `e`.
      - `(TOK_A_POS, 0)` represents `a^{+1}`.
      - `(TOK_A_NEG, 0)` represents `a^{-1}`.

    Identities used (from `a b^2 a^{-1} = b^3`):
      - `b^{3q + r} a = b^r a b^{2q}`   with `r in {0, 1, 2}`
      - `b^{2q + r} a^{-1} = b^r a^{-1} b^{3q}` with `r in {0, 1}`
      - Pinch: `a^{-1} b^0 a = 1`, `a b^0 a^{-1} = 1`.
    """
    stack: List[Tuple[int, int]] = []  # (rem_left, eps in {+1, -1})
    cur_b: int = 0

    for kind, exp in tokens:
        if kind == TOK_B_POW:
            cur_b += int(exp)
        elif kind == TOK_A_POS:
            if exp != 0:
                raise ValueError(f"TOK_A_POS must have exp == 0, got {exp}")
            q, r = divmod(cur_b, 3)
            if stack and stack[-1][1] == -1 and r == 0:
                prev_r, _ = stack.pop()
                cur_b = prev_r + 2 * q
            else:
                stack.append((r, 1))
                cur_b = 2 * q
        elif kind == TOK_A_NEG:
            if exp != 0:
                raise ValueError(f"TOK_A_NEG must have exp == 0, got {exp}")
            q, r = divmod(cur_b, 2)
            if stack and stack[-1][1] == 1 and r == 0:
                prev_r, _ = stack.pop()
                cur_b = prev_r + 3 * q
            else:
                stack.append((r, -1))
                cur_b = 3 * q
        else:
            raise ValueError(f"Unknown BS(2,3) token kind: {kind}")

    return BS23NormalForm(stack=tuple(stack), tail_b=cur_b)


def ipow_int(base: int, exp: int) -> int:
    """Pure-integer exponentiation `base^exp` for non-negative `exp` (zero dynamic `**`)."""
    assert exp >= 0
    res = 1
    b = int(base)
    e = int(exp)
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def make_pinch_identity_word(k: int) -> List[Tuple[int, int]]:
    """Canonical depth-`k` pinch identity `a^k * b^{2^k} * a^{-k} * b^{-3^k} = 1` in `BS(2, 3)`."""
    assert k >= 1
    toks: List[Tuple[int, int]] = []
    for _ in range(k):
        toks.append((TOK_A_POS, 0))
    toks.append((TOK_B_POW, 1 << k))
    for _ in range(k):
        toks.append((TOK_A_NEG, 0))
    toks.append((TOK_B_POW, -ipow_int(3, k)))
    return toks


def make_pinch_conjugate_word(k: int) -> List[Tuple[int, int]]:
    """Non-trivial depth-`k` conjugate `a^k * b^{2^k} * a^{-k} = b^{3^k} != 1` (traps `i64` at `k >= 64`!)."""
    assert k >= 1
    toks: List[Tuple[int, int]] = []
    for _ in range(k):
        toks.append((TOK_A_POS, 0))
    toks.append((TOK_B_POW, 1 << k))
    for _ in range(k):
        toks.append((TOK_A_NEG, 0))
    return toks


def make_stuck_last_pinch_word(k: int) -> List[Tuple[int, int]]:
    """Non-trivial word `a^k * b^{2^{k-1}} * a^{-k}`: pinches `k-1` times to `a * b^{3^{k-1}} * a^{-1} != 1`."""
    assert k >= 1
    toks: List[Tuple[int, int]] = []
    for _ in range(k):
        toks.append((TOK_A_POS, 0))
    toks.append((TOK_B_POW, 1 << (k - 1)))
    for _ in range(k):
        toks.append((TOK_A_NEG, 0))
    return toks


def make_off_by_one_word(k: int) -> List[Tuple[int, int]]:
    """Non-trivial word `a^k * b^{2^k + 1} * a^{-k} * b^{-3^k} != 1` (zero pinches!)."""
    assert k >= 1
    toks: List[Tuple[int, int]] = []
    for _ in range(k):
        toks.append((TOK_A_POS, 0))
    toks.append((TOK_B_POW, (1 << k) + 1))
    for _ in range(k):
        toks.append((TOK_A_NEG, 0))
    toks.append((TOK_B_POW, -ipow_int(3, k)))
    return toks


# ---------------------------------------------------------------------------
# Frozen `BS23V301` WordSlice Encoding & Exact 256-Bit Signed `SilVM-0` Checker
# ---------------------------------------------------------------------------

def encode_bs23_slice(
    tokens: Sequence[Tuple[int, int]],
    *,
    claimed_is_trivial: bool,
    mode: int = 1,
) -> Tuple[int, ...]:
    """Encode `BS23V301` WordSlice: `[MAGIC_BS23, mode, word_len, claimed_is_trivial, (kind, e0..e3)...]`."""
    words: List[int] = [MAGIC_BS23, mode, len(tokens), 1 if claimed_is_trivial else 0]
    for kind, exp in tokens:
        e0, e1, e2, e3 = int_to_i256_limbs(int(exp))
        words.extend([int(kind) & MASK64, e0, e1, e2, e3])
    return tuple(words)


def _emit_add_i256_checked(
    a: S.SilVMAssembler,
    dst_base: int,
    lhs_base: int,
    rhs_base: int,
    reject_label: str,
) -> None:
    """Exact signed 256-bit `mem[dst..dst+3] = mem[lhs..lhs+3] + mem[rhs..rhs+3]` with overflow reject!"""
    # Carry chain across 4 limbs; r15 == 0 invariant
    a.movi("r13", 0)  # cin = 0
    for k in range(4):
        emit_load_mem_const(a, "r1", lhs_base + k, "r14")
        emit_load_mem_const(a, "r2", rhs_base + k, "r14")
        a.add_carry("r3", "r4", "r1", "r2", "r13")
        emit_store_mem_const(a, dst_base + k, "r3", "r14")
        a.movi("r13", 0)
        a.add_carry("r13", "r5", "r4", "r15", "r15")
    # Overflow check on top limb: ((x3 ^ z3) & (y3 ^ z3)) >> 63 != 0
    # After loop: r1 = lhs[3], r2 = rhs[3], r3 = dst[3]
    a.bit_xor("r4", "r1", "r3")
    a.bit_xor("r5", "r2", "r3")
    a.bit_and("r4", "r4", "r5")
    a.movi("r6", 63)
    a.shr("r4", "r4", "r6")
    a.br_if("r4", reject_label)


def _emit_neg_i256_checked(
    a: S.SilVMAssembler,
    dst_base: int,
    src_base: int,
    reject_label: str,
) -> None:
    """Exact signed 256-bit `mem[dst..dst+3] = -mem[src..src+3]` rejecting `-2^255` overflow."""
    a.movi("r13", 0)  # borrow = 0
    for k in range(4):
        emit_load_mem_const(a, "r1", src_base + k, "r14")
        a.sub_borrow("r2", "r3", "r15", "r1", "r13")
        emit_store_mem_const(a, dst_base + k, "r2", "r14")
        a.movi("r13", 0)
        a.add_carry("r13", "r4", "r3", "r15", "r15")
    # Signed overflow iff src[3] and dst[3] BOTH have sign bit 1 (i.e. src == -2^255)
    a.bit_and("r4", "r1", "r2")
    a.movi("r5", 63)
    a.shr("r4", "r4", "r5")
    a.br_if("r4", reject_label)


def _emit_copy_i256(a: S.SilVMAssembler, dst_base: int, src_base: int) -> None:
    for k in range(4):
        emit_load_mem_const(a, "r1", src_base + k, "r14")
        emit_store_mem_const(a, dst_base + k, "r1", "r14")


def assemble_bs23_checker(*, truncate_i64_mutant: bool = False) -> Tuple[int, ...]:
    """Assemble exact 256-bit signed `SilVM-0` `BS(2, 3)` Britton normal-form verifier.

    When `truncate_i64_mutant=True`, injects the `SM-20a` semantic bug: drops limbs `e1..e3`
    and reduces purely mod `2^64` in signed 64-bit arithmetic (which genuinely passes Ring-2
    `C99 == Rust` on the FALSE claim `a^{106} b^{2^{106}} a^{-106} = 1`!).
    """
    a = S.SilVMAssembler()
    # Memory map:
    #   mem[0..3]   : cur_b (256-bit signed)
    #   mem[4]      : stack height m
    #   mem[5]      : token index idx
    #   mem[6]      : word_len L
    #   mem[7]      : claimed_is_trivial
    #   mem[8..11]  : tmpA (256-bit)
    #   mem[12..15] : tmpB (256-bit)
    #   mem[16..19] : tmpC (256-bit)
    #   mem[20]     : tmp_rem
    #   mem[21]     : tmp_sign
    #   mem[24 + 2*k]     : stack[k].eps (1=+1, 2=-1)
    #   mem[24 + 2*k + 1] : stack[k].rem (0..2)
    M_B = 0
    M_SP = 4
    M_IDX = 5
    M_LEN = 6
    M_CLAIM = 7
    M_TA = 8
    M_TB = 12
    M_TC = 16
    M_REM = 20
    M_SIGN = 21
    M_STACK = 24

    a.movi("r15", 0)

    # Validate len_in >= 4 and magic
    a.len_in("r1")
    a.movi("r2", 4)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "reject")

    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_BS23, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    # mode == 1
    a.movi("r14", 1)
    a.load_in("r1", "r14")
    a.movi("r2", 1)
    a.eq("r1", "r1", "r2")
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    # word_len in [1..512], exact len_in == 4 + 5 * word_len
    a.movi("r14", 2)
    a.load_in("r1", "r14")  # L
    a.eq("r2", "r1", "r15")
    a.br_if("r2", "reject")
    a.movi("r2", BS23_MAX_TOKENS + 1)
    a.lt("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    emit_store_mem_const(a, M_LEN, "r1", "r14")

    a.movi("r2", 5)
    a.mul_wide("r3", "r4", "r1", "r2")
    a.movi("r2", 4)
    a.add_carry("r3", "r4", "r3", "r2", "r15")
    a.len_in("r5")
    a.eq("r3", "r3", "r5")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")

    # claimed_is_trivial in {0, 1}
    a.movi("r14", 3)
    a.load_in("r1", "r14")
    a.movi("r2", 2)
    a.lt("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    emit_store_mem_const(a, M_CLAIM, "r1", "r14")

    # Initialize cur_b = 0, sp = 0, idx = 0
    for k in range(4):
        emit_store_mem_const(a, M_B + k, "r15", "r14")
    emit_store_mem_const(a, M_SP, "r15", "r14")
    emit_store_mem_const(a, M_IDX, "r15", "r14")

    # Main token loop
    a.label("tok_loop")
    emit_load_mem_const(a, "r1", M_IDX, "r14")
    emit_load_mem_const(a, "r2", M_LEN, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "finish")

    # tok_off = 4 + 5 * idx -> r4
    a.movi("r3", 5)
    a.mul_wide("r4", "r5", "r1", "r3")
    a.movi("r3", 4)
    a.add_carry("r4", "r5", "r4", "r3", "r15")

    a.load_in("r6", "r4")  # kind
    a.eq("r7", "r6", "r15")
    a.br_if("r7", "do_b_pow")
    a.movi("r3", 1)
    a.eq("r7", "r6", "r3")
    a.br_if("r7", "do_a_pos")
    a.movi("r3", 2)
    a.eq("r7", "r6", "r3")
    a.br_if("r7", "do_a_neg")
    a.movi("r3", 1)
    a.br_if("r3", "reject")

    # --- Case 0: TOK_B_POW ---
    a.label("do_b_pow")
    for k in range(4):
        a.movi("r3", k + 1)
        a.add_carry("r5", "r7", "r4", "r3", "r15")
        a.load_in("r8", "r5")
        if truncate_i64_mutant and k > 0:
            # SM-20a BUG: sign-extend limb 0 only, silently truncating upper 192 bits!
            emit_load_mem_const(a, "r9", M_TA, "r14")
            a.movi("r10", 63)
            a.shr("r9", "r9", "r10")
            a.sub_borrow("r8", "r10", "r15", "r9", "r15")  # 0 or 0xFFFFFFFFFFFFFFFF
        emit_store_mem_const(a, M_TA + k, "r8", "r14")
    _emit_add_i256_checked(a, M_B, M_B, M_TA, "reject")
    if truncate_i64_mutant:
        # Keep cur_b truncated to 64-bit signed value
        emit_load_mem_const(a, "r9", M_B, "r14")
        a.movi("r10", 63)
        a.shr("r9", "r9", "r10")
        a.sub_borrow("r8", "r10", "r15", "r9", "r15")
        for k in range(1, 4):
            emit_store_mem_const(a, M_B + k, "r8", "r14")
    a.movi("r1", 1)
    a.br_if("r1", "next_tok")

    # --- Case 1: TOK_A_POS (b^{3q + r} a = b^r a b^{2q}, r in {0, 1, 2}) ---
    a.label("do_a_pos")
    # Assert exponent limbs e0..e3 are all zero for a^{+1}
    a.movi("r8", 0)
    for k in range(4):
        a.movi("r3", k + 1)
        a.add_carry("r5", "r7", "r4", "r3", "r15")
        a.load_in("r9", "r5")
        a.bit_or("r8", "r8", "r9")
    a.br_if("r8", "reject")

    # Step 1a: sign_b = cur_b[3] >> 63; U = abs(cur_b) in M_TA
    emit_load_mem_const(a, "r1", M_B + 3, "r14")
    a.movi("r2", 63)
    a.shr("r1", "r1", "r2")
    emit_store_mem_const(a, M_SIGN, "r1", "r14")
    a.br_if("r1", "apos_neg_in")
    _emit_copy_i256(a, M_TA, M_B)
    a.movi("r1", 1)
    a.br_if("r1", "apos_div3")
    a.label("apos_neg_in")
    _emit_neg_i256_checked(a, M_TA, M_B, "reject")

    # Step 1b: Exact unsigned 256-bit division of M_TA by 3 -> quotient in M_TB, remainder in r8
    a.label("apos_div3")
    a.movi("r8", 0)  # rem_in = 0
    a.mov64("r9", _DIV3_MAGIC, "r10")
    a.mov64("r11", _DIV3_C5, "r10")
    for k in range(3, -1, -1):
        emit_load_mem_const(a, "r1", M_TA + k, "r14")  # limb x
        a.mul_wide("r2", "r3", "r1", "r9")             # hi in r3
        a.movi("r4", 1)
        a.shr("r3", "r3", "r4")                        # qx = hi >> 1
        # t = 3 * qx -> r5
        a.add_carry("r5", "r6", "r3", "r3", "r15")
        a.add_carry("r5", "r6", "r5", "r3", "r15")
        a.sub_borrow("r5", "r6", "r1", "r5", "r15")    # rx = x - 3*qx in {0,1,2}
        # ql = rem_in * C5 + qx -> r2
        a.mul_wide("r2", "r6", "r8", "r11")
        a.add_carry("r2", "r6", "r2", "r3", "r15")
        # rsum = rem_in + rx in {0..4}; if rsum >= 3 then ql += 1, rem = rsum - 3
        a.add_carry("r7", "r6", "r8", "r5", "r15")     # rsum
        a.movi("r4", 2)
        a.lt("r6", "r4", "r7")                         # ge3 = (2 < rsum) ? 1 : 0
        a.add_carry("r2", "r10", "r2", "r6", "r15")    # ql += ge3
        a.movi("r4", 3)
        a.sub_borrow("r10", "r12", "r7", "r4", "r15")  # rsum - 3
        a.cmov("r8", "r6", "r10", "r7")                # rem_out
        emit_store_mem_const(a, M_TB + k, "r2", "r14")

    # Step 1c: Adjust quotient M_TB and remainder r8 for negative cur_b
    emit_load_mem_const(a, "r1", M_SIGN, "r14")
    a.br_if("r1", "apos_fix_neg")
    emit_store_mem_const(a, M_REM, "r8", "r14")
    a.movi("r1", 1)
    a.br_if("r1", "apos_have_qr")

    a.label("apos_fix_neg")
    a.eq("r2", "r8", "r15")
    a.br_if("r2", "apos_neg_exact")
    # rem > 0: Q = -(Q_u + 1), rem = 3 - rem
    a.movi("r3", 3)
    a.sub_borrow("r8", "r4", "r3", "r8", "r15")
    emit_store_mem_const(a, M_REM, "r8", "r14")
    a.movi("r3", 1)
    emit_store_mem_const(a, M_TC, "r3", "r14")
    for k in range(1, 4):
        emit_store_mem_const(a, M_TC + k, "r15", "r14")
    _emit_add_i256_checked(a, M_TB, M_TB, M_TC, "reject")
    _emit_neg_i256_checked(a, M_TB, M_TB, "reject")
    a.movi("r1", 1)
    a.br_if("r1", "apos_have_qr")

    a.label("apos_neg_exact")
    emit_store_mem_const(a, M_REM, "r15", "r14")
    _emit_neg_i256_checked(a, M_TB, M_TB, "reject")

    # Step 1d: M_TC = 2 * Q (checked!), then pinch or push
    a.label("apos_have_qr")
    _emit_add_i256_checked(a, M_TC, M_TB, M_TB, "reject")  # 2 * q in M_TC

    emit_load_mem_const(a, "r1", M_REM, "r14")  # r in {0, 1, 2}
    a.br_if("r1", "apos_push")                  # r != 0 => no pinch
    emit_load_mem_const(a, "r2", M_SP, "r14")
    a.eq("r3", "r2", "r15")
    a.br_if("r3", "apos_push")                  # empty stack => no pinch
    # Check top of stack: eps == 2 (a^{-1})?
    a.movi("r3", 1)
    a.sub_borrow("r4", "r5", "r2", "r3", "r15")  # sp - 1
    a.shl("r5", "r4", "r3")                      # 2 * (sp - 1)
    a.movi("r6", M_STACK)
    a.add_carry("r5", "r7", "r5", "r6", "r15")   # &stack[sp-1].eps
    a.load_mem("r6", "r5")
    a.movi("r7", 2)
    a.eq("r6", "r6", "r7")
    a.movi("r7", 1)
    a.bit_xor("r6", "r6", "r7")
    a.br_if("r6", "apos_push")

    # PINCH! Pop stack[sp-1], cur_b = prev_r + 2*q
    emit_store_mem_const(a, M_SP, "r4", "r14")
    a.add_carry("r5", "r7", "r5", "r3", "r15")   # &stack[sp-1].rem
    a.load_mem("r6", "r5")                       # prev_r in {0, 1, 2}
    emit_store_mem_const(a, M_TA, "r6", "r14")
    for k in range(1, 4):
        emit_store_mem_const(a, M_TA + k, "r15", "r14")
    _emit_add_i256_checked(a, M_B, M_TA, M_TC, "reject")
    a.movi("r1", 1)
    a.br_if("r1", "next_tok")

    a.label("apos_push")
    emit_load_mem_const(a, "r2", M_SP, "r14")
    a.movi("r3", 1)
    a.shl("r4", "r2", "r3")
    a.movi("r5", M_STACK)
    a.add_carry("r4", "r6", "r4", "r5", "r15")
    a.store_mem("r4", "r3")                      # eps = 1 (a^{+1})
    a.add_carry("r4", "r6", "r4", "r3", "r15")
    emit_load_mem_const(a, "r7", M_REM, "r14")
    a.store_mem("r4", "r7")                      # rem = r
    a.add_carry("r2", "r6", "r2", "r3", "r15")
    emit_store_mem_const(a, M_SP, "r2", "r14")
    _emit_copy_i256(a, M_B, M_TC)
    a.movi("r1", 1)
    a.br_if("r1", "next_tok")

    # --- Case 2: TOK_A_NEG (b^{2q + r} a^{-1} = b^r a^{-1} b^{3q}, r in {0, 1}) ---
    a.label("do_a_neg")
    a.movi("r8", 0)
    for k in range(4):
        a.movi("r3", k + 1)
        a.add_carry("r5", "r7", "r4", "r3", "r15")
        a.load_in("r9", "r5")
        a.bit_or("r8", "r8", "r9")
    a.br_if("r8", "reject")

    # Exact signed floor divmod by 2: r = b0 & 1, q = cur_b >> 1 (arithmetic)
    emit_load_mem_const(a, "r1", M_B, "r14")
    emit_load_mem_const(a, "r2", M_B + 1, "r14")
    emit_load_mem_const(a, "r3", M_B + 2, "r14")
    emit_load_mem_const(a, "r4", M_B + 3, "r14")
    a.movi("r5", 1)
    a.bit_and("r6", "r1", "r5")
    emit_store_mem_const(a, M_REM, "r6", "r14")
    a.movi("r7", 63)
    # q0 = (b0 >> 1) | (b1 << 63)
    a.shr("r8", "r1", "r5")
    a.shl("r9", "r2", "r7")
    a.bit_or("r8", "r8", "r9")
    emit_store_mem_const(a, M_TB, "r8", "r14")
    # q1 = (b1 >> 1) | (b2 << 63)
    a.shr("r8", "r2", "r5")
    a.shl("r9", "r3", "r7")
    a.bit_or("r8", "r8", "r9")
    emit_store_mem_const(a, M_TB + 1, "r8", "r14")
    # q2 = (b2 >> 1) | (b3 << 63)
    a.shr("r8", "r3", "r5")
    a.shl("r9", "r4", "r7")
    a.bit_or("r8", "r8", "r9")
    emit_store_mem_const(a, M_TB + 2, "r8", "r14")
    # q3 = (b3 >> 1) | (b3 & (1 << 63))
    a.shr("r8", "r4", "r5")
    a.shl("r9", "r5", "r7")
    a.bit_and("r9", "r4", "r9")
    a.bit_or("r8", "r8", "r9")
    emit_store_mem_const(a, M_TB + 3, "r8", "r14")

    # M_TC = 3 * q = (q + q) + q (overflow-checked!)
    _emit_add_i256_checked(a, M_TA, M_TB, M_TB, "reject")
    _emit_add_i256_checked(a, M_TC, M_TA, M_TB, "reject")

    emit_load_mem_const(a, "r1", M_REM, "r14")
    a.br_if("r1", "aneg_push")
    emit_load_mem_const(a, "r2", M_SP, "r14")
    a.eq("r3", "r2", "r15")
    a.br_if("r3", "aneg_push")
    # Check top of stack: eps == 1 (a^{+1})?
    a.movi("r3", 1)
    a.sub_borrow("r4", "r5", "r2", "r3", "r15")
    a.shl("r5", "r4", "r3")
    a.movi("r6", M_STACK)
    a.add_carry("r5", "r7", "r5", "r6", "r15")
    a.load_mem("r6", "r5")
    a.eq("r6", "r6", "r3")
    a.bit_xor("r6", "r6", "r3")
    a.br_if("r6", "aneg_push")

    # PINCH! Pop stack[sp-1], cur_b = prev_r + 3*q
    emit_store_mem_const(a, M_SP, "r4", "r14")
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r6", "r5")
    emit_store_mem_const(a, M_TA, "r6", "r14")
    for k in range(1, 4):
        emit_store_mem_const(a, M_TA + k, "r15", "r14")
    _emit_add_i256_checked(a, M_B, M_TA, M_TC, "reject")
    a.movi("r1", 1)
    a.br_if("r1", "next_tok")

    a.label("aneg_push")
    emit_load_mem_const(a, "r2", M_SP, "r14")
    a.movi("r3", 1)
    a.shl("r4", "r2", "r3")
    a.movi("r5", M_STACK)
    a.add_carry("r4", "r6", "r4", "r5", "r15")
    a.movi("r7", 2)
    a.store_mem("r4", "r7")                      # eps = 2 (a^{-1})
    a.add_carry("r4", "r6", "r4", "r3", "r15")
    emit_load_mem_const(a, "r7", M_REM, "r14")
    a.store_mem("r4", "r7")
    a.add_carry("r2", "r6", "r2", "r3", "r15")
    emit_store_mem_const(a, M_SP, "r2", "r14")
    _emit_copy_i256(a, M_B, M_TC)

    a.label("next_tok")
    if truncate_i64_mutant:
        emit_load_mem_const(a, "r9", M_B, "r14")
        a.movi("r10", 63)
        a.shr("r9", "r9", "r10")
        a.sub_borrow("r8", "r10", "r15", "r9", "r15")
        for k in range(1, 4):
            emit_store_mem_const(a, M_B + k, "r8", "r14")
    emit_load_mem_const(a, "r1", M_IDX, "r14")
    a.movi("r2", 1)
    a.add_carry("r1", "r3", "r1", "r2", "r15")
    emit_store_mem_const(a, M_IDX, "r1", "r14")
    a.br_if("r2", "tok_loop")

    # Finish: is_trivial = (sp == 0) && ((b0 | b1 | b2 | b3) == 0)
    a.label("finish")
    emit_load_mem_const(a, "r1", M_SP, "r14")
    for k in range(4):
        emit_load_mem_const(a, "r2", M_B + k, "r14")
        a.bit_or("r1", "r1", "r2")
    a.eq("r2", "r1", "r15")  # 1 iff trivial
    emit_load_mem_const(a, "r3", M_CLAIM, "r14")
    a.eq("r0", "r2", "r3")
    a.halt()

    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def build_bs23_ring2_slabs(out_dir: Path) -> Dict[str, Any]:
    """Build Ring-2 opposite-CCX `.slab` slabs for `BS(2, 3)` across `k in {1, 2, 10, 40, 64, 106}`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    prog = assemble_bs23_checker(truncate_i64_mutant=False)
    ks = (1, 2, 10, 40, 64, 106)
    slabs: List[Dict[str, Any]] = []
    python_cases: List[Dict[str, Any]] = []

    for k in ks:
        w_id = make_pinch_identity_word(k)
        w_conj = make_pinch_conjugate_word(k)
        w_stuck = make_stuck_last_pinch_word(k)
        w_off1 = make_off_by_one_word(k)

        nf_id = bs23_reduce(w_id)
        nf_conj = bs23_reduce(w_conj)
        nf_stuck = bs23_reduce(w_stuck)
        nf_off1 = bs23_reduce(w_off1)

        assert nf_id.is_trivial
        assert (not nf_conj.is_trivial) and nf_conj.stack == () and nf_conj.tail_b == ipow_int(3, k)
        assert (not nf_stuck.is_trivial) and len(nf_stuck.stack) == 2
        assert (not nf_off1.is_trivial) and len(nf_off1.stack) == 2 * k

        # Verify ALL 4 words against the exact 256-bit SilVM-0 checker too!
        for toks, triv in ((w_id, True), (w_conj, False), (w_stuck, False), (w_off1, False)):
            st, _ = S.silvm_exec(prog, encode_bs23_slice(toks, claimed_is_trivial=triv), S.make_initial_state(mem_words=(0,) * BS23_MEM_WORDS), 200_000)
            assert st.status == S.STATUS_HALT_OK and st.regs[0] == 1

        python_cases.append(
            {
                "k": k,
                "two_pow_k_bits": (1 << k).bit_length(),
                "three_pow_k_bits": ipow_int(3, k).bit_length(),
                "identity_trivial": True,
                "conjugate_tail_b_matches_3powk": True,
                "stuck_last_pinch_stack_len": len(nf_stuck.stack),
                "off_by_one_stack_len": len(nf_off1.stack),
            }
        )

    # Ring-2 opposite-CCX slabs for k=10, k=64, k=106 (positive identity, positive non-triviality, anti-vacuity!)
    for k_slab in (10, 64, 106):
        slabs.append(
            build_and_verify_silvm_slab(
                out_dir.joinpath(f"pos_bs23_pinch_id_k{k_slab}.slab"),
                prog,
                encode_bs23_slice(make_pinch_identity_word(k_slab), claimed_is_trivial=True),
                BS23_MEM_WORDS,
                200_000,
                expect_accept=True,
                thm_name=f"pos_bs23_pinch_id_k{k_slab}",
            )
        )
        slabs.append(
            build_and_verify_silvm_slab(
                out_dir.joinpath(f"pos_bs23_nontriv_k{k_slab}.slab"),
                prog,
                encode_bs23_slice(make_pinch_conjugate_word(k_slab), claimed_is_trivial=False),
                BS23_MEM_WORDS,
                200_000,
                expect_accept=True,
                thm_name=f"pos_bs23_nontriv_k{k_slab}",
            )
        )

    # Gate-1 Anti-Vacuity: `Spec_BS23(a^{106} b^{2^{106}} a^{-106} = 1) -> Empty`!
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("anti_vac_bs23_k106_false_triv.slab"),
            prog,
            encode_bs23_slice(make_pinch_conjugate_word(106), claimed_is_trivial=True),
            BS23_MEM_WORDS,
            200_000,
            expect_accept=False,
            thm_name="anti_vac_bs23_k106_false_triv",
        )
    )

    return {
        "ks_verified": list(ks),
        "python_cases": python_cases,
        "slabs": slabs,
    }


if __name__ == "__main__":
    t0 = time.perf_counter_ns()
    with tempfile.TemporaryDirectory(prefix="bs23_self_") as td:
        res = build_bs23_ring2_slabs(Path(td))
    ms = (time.perf_counter_ns() - t0) // 1_000_000
    print(f"[bs23_britton] PASS: ks={res['ks_verified']}, slabs={len(res['slabs'])}, ms={ms}")
