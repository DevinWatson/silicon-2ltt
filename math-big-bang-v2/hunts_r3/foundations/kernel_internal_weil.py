r"""100% Self-Contained Kernel-Internal `DBall<4>` Explicit-Formula Weil Positivity (`N = 16, 32`, `T = 2`).

Clean-sheet Round-3 Track 1 Foundational Upgrade (closing Classical Mathematician Critique #3).
Builds a single self-contained Module-A `SilVM-0` program that computes the entire explicit-formula
Weil Toeplitz matrix `W_N` (`N in {16, 32}`, half-support `[-2, 2]`, autocorrelation support `[-4, 4]`)
**FROM SCRATCH INSIDE `SilVM-0`** using outward-rounded frozen 6-word `DBall<4>` arithmetic:
  - Input `WORD_SLICE_LIT` contains ONLY 20 pure integers:
    `[MAGIC_WEIL_R3, N, T_aut=4, 16, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]`
    — ZERO `flint.arb`, ZERO floating-point values, ZERO precomputed `ln(p)`, `pi`, `gamma`, or Bernoulli tables!
  - Inside ONE `SilVM-0` execution:
    1. Validates the prime list `[2..53]` via trial division AND certifies `ln(55) > 4` in `DBall<4>`.
    2. Computes `ln(p)` for all 16 primes `p <= e^4` via outward-rounded `DBall<4>` `atanh` Taylor series
       with certified geometric remainder ball bound (`mem[256..351]`).
    3. Computes `pi` via Machin's formula (`16*atan(1/5) - 4*atan(1/239)`), `gamma` via self-computed
       Cauchy Bernoulli power-series inversion (`b_0..b_22`) + Euler-Maclaurin at `M = 128`, `c_arch`,
       and `I_0 = int_0^D 2*v*e^{-v/2}/(1-e^{-2v}) dv` via self-computed 43-term Cauchy power series
       (`mem[352..375]`).
    4. Evaluates the prime-power Dirac/hat sum `p_sum[0..N-1]` (using kernel-internal `isqrt` and
       strictly separated `DBall<4>` interval tests, trapping fail-closed on any boundary straddle),
       the archimedean integral `arch[0..N-1]` (via geometric exponential series + rigorous tail ball),
       and the pole term `pole[0..N-1]`, assembling the certified `DBall<4>` Toeplitz row `w[0..N-1]`
       (`mem[384..575]`).
    5. Runs exact outward-rounded `DBall<4>` dense `LDLT` factorization on `W_N` (`mem[576..767]` stores
       every certified `DBall<4>` pivot `D[0..N-1]`), certifying `lower(D[j]) > 0` and `trap == 0`
       for ALL `j = 0..N-1` (returning `r0 = 1, status = 1`)!

Strictly ZERO floats (`verify_v3` Tier-1 clean).
Scope Disclaimer (`AGENTS.md`):
  Finite-width Weil positivity (`W_16 > 0`, `W_32 > 0`) says NOTHING about Riemann zeta zeros.
  NO route to proving or disproving the Riemann Hypothesis is claimed and none is known.
"""

from __future__ import annotations

import ctypes
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.dball import dball_core as DC  # noqa: E402
from hunts_r3.foundations import siv3_pp  # noqa: E402

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
SIV3_PP_BIN: Path = Path(r"E:\math-big-bang-v2\hunts_r3\bin\siv3_pp.exe")
OUT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\foundations")

MAGIC_WEIL_R3: int = 0x5745494C52333031  # "WEILR301"
PRIMES_LE_E4: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)

# Fixed DBall<4> exponent parameters (matches `units/dball/dball_core.py` frozen 6-word layout)
MASK30: int = (1 << 30) - 1
SIGN30: int = 1 << 29
E_MAX: int = 1 << 28
E_BIAS: int = 1 << 29  # biased u30: eb = (e_r + 2^29) = raw30 ^ 2^29
EM_FIXED: int = -192
EM_RAW30: int = EM_FIXED & MASK30  # 0x3FFFFF40
EB_M192: int = E_BIAS + EM_FIXED   # 0x1FFFFF40
LOG2_L4_SHIFTED: int = 2 << 62
W0_BASE_TEMPLATE: int = EM_RAW30 | LOG2_L4_SHIFTED

# Fixed deterministic SilVM-0 memory map (8512 words total, 68 KiB)
MEM_SP: int = 0
MEM_STACK_BASE: int = 1     # 1..63 (62 call frames)
# Scalar globals (64..127)
G_N: int = 64
G_MSER: int = 65
G_LOOP_I: int = 66
G_LOOP_J: int = 67
G_LOOP_K: int = 68
G_LOOP_N: int = 69
G_PRIME_IDX: int = 70
G_CUR_P: int = 71
G_CUR_PM: int = 72
G_CUR_M: int = 73
G_FACT: int = 74
# Strictly disjoint per-tier subroutine saved globals (ZERO call-stack aliasing!)
G_L0_0: int = 75
G_L0_1: int = 76
G_L0_2: int = 77
G_L0_3: int = 78
G_L0_4: int = 79
G_L1_0: int = 80
G_L1_1: int = 81
G_L1_2: int = 82
G_SUB_A: int = 83
G_SUB_B: int = 84
G_SUB_DST: int = 85
G_SUB_FLG: int = 86
G_SUB_R0: int = 87
G_SUB_R1: int = 88
G_SUB_R2: int = 89
G_SUB_R3: int = 90
G_SUB_R4: int = 91
G_SUB_R5: int = 92
G_SUB_R6: int = 93
G_SUB_R7: int = 94
G_SUB_R8: int = 95
G_SUB_R9: int = 96
G_SUB_R10: int = 97
G_SUB_R11: int = 98
G_SUB_R12: int = 99
G_SUB_R13: int = 100
G_DIV_Q0: int = 101
G_DIV_Q1: int = 102
G_DIV_Q2: int = 103
G_DIV_Q3: int = 104
G_DIV_REM0: int = 105
G_DIV_REM1: int = 106
G_DIV_REM2: int = 107
G_DIV_REM3: int = 108
G_DIV_REM4: int = 109
G_DIV_BLO0: int = 110
G_DIV_BLO1: int = 111
G_DIV_BLO2: int = 112
G_DIV_BLO3: int = 113
G_DIV_B0: int = 114
G_DIV_B1: int = 115
G_DIV_B2: int = 116
G_DIV_B3: int = 117
G_DIV_A0: int = 118
G_DIV_A1: int = 119
G_DIV_A2: int = 120
G_DIV_A3: int = 121
G_DIV_SIGN: int = 122
G_DIV_RMA: int = 123
G_DIV_EBA: int = 124
G_DIV_RMB: int = 125
G_DIV_EBB: int = 126
G_L1_3: int = 127
G_L1_4: int = 128
G_L1_5: int = 129
G_L2_0: int = 130
G_L2_1: int = 131
G_L2_2: int = 132
G_L2_3: int = 133
G_L3_0: int = 134
G_L3_1: int = 135
G_L3_2: int = 136
G_L3_3: int = 137
G_MAIN_0: int = 138
G_MAIN_1: int = 139
G_MAIN_2: int = 140
G_MAIN_3: int = 141
G_MAIN_4: int = 142
G_MAIN_5: int = 143
G_MAIN_6: int = 144

# Subroutine temporary DBall<4> slots (6 words each: 160..255 -> 16 slots, right before OUT_LN_BASE=256)
T_S0: int = 160
T_S1: int = 166
T_S2: int = 172
T_S3: int = 178
T_S4: int = 184
T_S5: int = 190
T_S6: int = 196
T_S7: int = 202
T_S8: int = 208
T_S9: int = 214
T_S10: int = 220
T_S11: int = 226
T_S12: int = 232
T_S13: int = 238
T_S14: int = 244
T_S15: int = 250

# Deterministic Oracle-Auditable Output Tables (Frozen 6-word DBall<4> entries)
OUT_LN_BASE: int = 256      # 16 * 6 = 96 words  (256..351): ln(p_0)..ln(p_15)
OUT_CONST_BASE: int = 352   # 4 * 6 = 24 words   (352..375): [pi, gamma, c_arch, I0]
OUT_W_BASE: int = 384       # 32 * 6 = 192 words (384..575): w[0..N-1]
OUT_D_BASE: int = 576       # 32 * 6 = 192 words (576..767): LDLT D[0..N-1]

# Working DBall<4> Arrays
ARCH_BASE: int = 768        # 32 * 6 = 192 words (768..959)
PSUM_BASE: int = 960        # 32 * 6 = 192 words (960..1151)

# Named DBall<4> variables (1152..1295 -> 24 slots)
B_LN2: int = 1152
B_PI: int = 352             # alias directly into OUT_CONST_BASE[0]
B_GAMMA: int = 358          # alias directly into OUT_CONST_BASE[1]
B_C_ARCH: int = 364         # alias directly into OUT_CONST_BASE[2]
B_I0: int = 370             # alias directly into OUT_CONST_BASE[3]
B_D: int = 1158
B_D2: int = 1164
B_COSH_D2_M1: int = 1170
B_W0: int = 1176
B_R1: int = 1182
B_ED: int = 1188
B_PK: int = 1194
B_SQ_A2: int = 1200
B_ONE: int = 1206
B_ZERO: int = 1212
B_TWO: int = 1218
B_FOUR: int = 1224
B_W_TMP0: int = 1230
B_W_TMP1: int = 1236
B_W_TMP2: int = 1242
B_W_TMP3: int = 1248
B_W_TMP4: int = 1254
B_W_TMP5: int = 1260
B_W_TMP6: int = 1266
B_W_TMP7: int = 1272

# Power-series coefficient arrays (1300..2295)
INV_FACT_BASE: int = 1300   # 24 * 6 = 144 words (1300..1443)
BM_BASE: int = 1444         # 23 * 6 = 138 words (1444..1581)
GC_BASE: int = 1582         # 44 * 6 = 264 words (1582..1845)
EC_BASE: int = 1846         # 44 * 6 = 264 words (1846..2109)
F0C_BASE: int = 2110        # 43 * 6 = 258 words (2110..2367)

# LDLT L matrix (32 * 32 * 6 = 6144 words: 2368..8511)
L_MAT_BASE: int = 2368
MEM_WORDS: int = 8512


class SubVM:
    """Structured call/return macro assembler on top of `SilVMAssembler` (ZERO floats)."""

    def __init__(self) -> None:
        self.a = S.SilVMAssembler()
        self._ret_labels: List[str] = []
        self._lbl_ctr = 0

    def fresh(self, prefix: str = "L") -> str:
        self._lbl_ctr += 1
        return f"{prefix}_{self._lbl_ctr}"

    def label(self, name: str) -> None:
        self.a.label(name)

    def jmp(self, target: str) -> None:
        self.a.movi("r15", 1)
        self.a.br_if("r15", target)

    def br_z(self, reg: str, target: str, scratch: str = "r15") -> None:
        self.a.movi(scratch, 0)
        self.a.eq(scratch, reg, scratch)
        self.a.br_if(scratch, target)

    def br_nz(self, reg: str, target: str) -> None:
        self.a.br_if(reg, target)

    def br_eq(self, ra: str, rb: str, target: str, scratch: str = "r15") -> None:
        self.a.eq(scratch, ra, rb)
        self.a.br_if(scratch, target)

    def br_ne(self, ra: str, rb: str, target: str, scratch: str = "r15") -> None:
        self.a.eq(scratch, ra, rb)
        self.a.xor_imm(scratch, scratch, 1) if False else None
        # Pure SilVM-0: xor with 1 via cmov or eq 0
        self.a.movi("r14", 0)
        self.a.eq(scratch, scratch, "r14")
        self.a.br_if(scratch, target)

    def br_lt(self, ra: str, rb: str, target: str, scratch: str = "r15") -> None:
        self.a.lt(scratch, ra, rb)
        self.a.br_if(scratch, target)

    def br_ge(self, ra: str, rb: str, target: str, scratch: str = "r15") -> None:
        self.a.lt(scratch, ra, rb)
        self.a.movi("r14", 0)
        self.a.eq(scratch, scratch, "r14")
        self.a.br_if(scratch, target)

    def mov(self, dst: str, src: str) -> None:
        self.a.bit_or(dst, src, src)

    def load_g(self, dst: str, addr: int, tmp: str = "r15") -> None:
        self.a.movi(tmp, addr)
        self.a.load_mem(dst, tmp)

    def store_g(self, addr: int, src: str, tmp: str = "r15") -> None:
        self.a.movi(tmp, addr)
        self.a.store_mem(tmp, src)

    def add_u64(self, dst: str, ra: str, rb: str, carry_out: str = "r15") -> None:
        self.a.movi(carry_out, 0)
        self.a.add_carry(dst, carry_out, ra, rb, carry_out)

    def sub_u64(self, dst: str, ra: str, rb: str, borrow_out: str = "r15") -> None:
        self.a.movi(borrow_out, 0)
        self.a.sub_borrow(dst, borrow_out, ra, rb, borrow_out)

    def addi(self, dst: str, ra: str, imm: int, tmp: str = "r14", cout: str = "r15") -> None:
        self.a.movi(tmp, imm)
        self.a.movi(cout, 0)
        self.a.add_carry(dst, cout, ra, tmp, cout)

    def subi(self, dst: str, ra: str, imm: int, tmp: str = "r14", bout: str = "r15") -> None:
        self.a.movi(tmp, imm)
        self.a.movi(bout, 0)
        self.a.sub_borrow(dst, bout, ra, tmp, bout)

    def emit_call(self, fn_label: str) -> None:
        """Call subroutine (invariant: `r13 == 0` always; preserves `r0..r12`, clobbers `r14, r15`)."""
        cid = len(self._ret_labels) + 1
        rlbl = f"__ret_{cid}"
        self._ret_labels.append(rlbl)
        self.a.movi("r15", MEM_SP)
        self.a.load_mem("r14", "r15")                 # r14 = sp
        self.a.movi("r15", cid)
        self.a.store_mem("r14", "r15")                # mem[sp] = cid
        self.a.movi("r15", 1)
        self.a.add_carry("r14", "r15", "r14", "r15", "r13")  # r14 = sp + 1 (r13 == 0!)
        self.a.movi("r15", MEM_SP)
        self.a.store_mem("r15", "r14")                # mem[MEM_SP] = sp + 1
        self.a.movi("r15", 1)
        self.a.br_if("r15", fn_label)
        self.a.label(rlbl)

    def emit_ret(self) -> None:
        self.a.movi("r15", 1)
        self.a.br_if("r15", "__ret_dispatch")

    def emit_return_dispatcher(self) -> None:
        """Emit O(log C) binary-search return dispatcher (preserves `r0..r12`, `r13 == 0`)."""
        self.a.label("__ret_dispatch")
        self.a.movi("r15", MEM_SP)
        self.a.load_mem("r14", "r15")                 # r14 = sp
        self.a.movi("r15", 1)
        self.a.sub_borrow("r14", "r15", "r14", "r15", "r13")  # r14 = sp - 1
        self.a.movi("r15", MEM_SP)
        self.a.store_mem("r15", "r14")
        self.a.load_mem("r14", "r14")                 # r14 = cid (1..C)

        def _emit_tree(lo: int, hi: int) -> None:
            if lo == hi:
                self.a.movi("r15", 1)
                self.a.br_if("r15", self._ret_labels[lo - 1])
                return
            mid = (lo + hi) >> 1
            right_lbl = self.fresh("__ret_ge")
            self.a.movi("r15", mid + 1)
            self.a.lt("r15", "r14", "r15")            # r15 = (cid <= mid)
            self.a.eq("r15", "r15", "r13")            # r15 = (cid > mid)
            self.a.br_if("r15", right_lbl)
            _emit_tree(lo, mid)
            self.a.label(right_lbl)
            _emit_tree(mid + 1, hi)

        if self._ret_labels:
            _emit_tree(1, len(self._ret_labels))
        self.a.label("__trap")
        self.a.movi("r0", 0)
        self.a.halt()


def _emit_dball_subroutines(vm: SubVM) -> None:
    """Emit all 11 pure-integer outward-rounded `DBall<4>` subroutines (`r13 == 0` invariant)."""
    a = vm.a

    # -----------------------------------------------------------------------
    # 1. `fn_rad_norm_u128`: (r1=lo, r2=hi, r3=eb) -> (r1=rm, r2=eb); traps on OOB
    #    Outward-rounds exact 128-bit `(hi*2^64 + lo) * 2^(eb - E_BIAS)` into `(rm:u64, eb)`.
    # -----------------------------------------------------------------------
    vm.label("fn_rad_norm_u128")
    lbl_rn_hi_nz = vm.fresh("rn_hinz")
    lbl_rn_chk = vm.fresh("rn_chk")
    a.br_if("r2", lbl_rn_hi_nz)
    # hi == 0: if lo == 0 -> eb = EB_M192
    lbl_rn_lo_nz = vm.fresh("rn_lonz")
    a.br_if("r1", lbl_rn_lo_nz)
    a.movi("r2", EB_M192)
    vm.emit_ret()
    vm.label(lbl_rn_lo_nz)
    vm.mov("r2", "r3")
    vm.jmp(lbl_rn_chk)

    vm.label(lbl_rn_hi_nz)
    # sh = 64 - clz(hi) in [1..64]
    a.clz64("r4", "r2")                 # r4 = clz(hi) in [0..63]
    a.movi("r5", 64)
    a.sub_borrow("r5", "r15", "r5", "r4", "r13")  # r5 = sh in [1..64]
    # q = (hi << (64 - sh)) | (lo >> sh)  (when sh == 64: q = hi, sticky = (lo != 0))
    lbl_rn_sh64 = vm.fresh("rn_sh64")
    a.movi("r6", 64)
    a.eq("r15", "r5", "r6")
    a.br_if("r15", lbl_rn_sh64)
    # 1 <= sh <= 63: r4 = 64 - sh in [1..63]
    a.shl("r6", "r2", "r4")             # hi << (64 - sh)
    a.shr("r7", "r1", "r5")             # lo >> sh
    a.bit_or("r6", "r6", "r7")             # r6 = q
    a.shl("r7", "r1", "r4")             # dropped bits of lo! nonzero iff sticky
    a.eq("r8", "r7", "r13")             # r8 = (sticky == 0)
    a.movi("r9", 1)
    a.cmov("r8", "r8", "r13", "r9")     # r8 = 1 if sticky else 0
    a.add_carry("r6", "r7", "r6", "r8", "r13")  # r6 = q + sticky, r7 = carry
    a.add_carry("r2", "r15", "r3", "r5", "r13") # r2 = eb + sh
    # If carry out of 64-bit q -> q = 1<<63, eb += 1
    lbl_rn_noc = vm.fresh("rn_noc")
    a.eq("r15", "r7", "r13")
    a.br_if("r15", lbl_rn_noc)
    a.movi("r6", 1)
    a.movi("r8", 63)
    a.shl("r6", "r6", "r8")
    a.movi("r8", 1)
    a.add_carry("r2", "r15", "r2", "r8", "r13")
    vm.label(lbl_rn_noc)
    vm.mov("r1", "r6")
    vm.jmp(lbl_rn_chk)

    vm.label(lbl_rn_sh64)
    # sh == 64: q = hi + (lo != 0), eb = r3 + 64
    a.eq("r8", "r1", "r13")
    a.movi("r9", 1)
    a.cmov("r8", "r8", "r13", "r9")     # r8 = (lo != 0)
    a.add_carry("r6", "r7", "r2", "r8", "r13")
    a.movi("r8", 64)
    a.add_carry("r2", "r15", "r3", "r8", "r13")
    lbl_rn_noc2 = vm.fresh("rn_noc2")
    a.eq("r15", "r7", "r13")
    a.br_if("r15", lbl_rn_noc2)
    a.movi("r6", 1)
    a.movi("r8", 63)
    a.shl("r6", "r6", "r8")
    a.movi("r8", 1)
    a.add_carry("r2", "r15", "r2", "r8", "r13")
    vm.label(lbl_rn_noc2)
    vm.mov("r1", "r6")

    vm.label(lbl_rn_chk)
    # Check E_BIAS - E_MAX <= eb <= E_BIAS + E_MAX
    a.movi("r4", E_BIAS - E_MAX)
    a.lt("r15", "r2", "r4")
    a.br_if("r15", "__trap")
    a.movi("r4", E_BIAS + E_MAX + 1)
    a.lt("r15", "r2", "r4")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", "__trap")
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 2. `fn_rad_add`: (r1=rm1, r2=eb1, r3=rm2, r4=eb2) -> (r1=rm, r2=eb)
    # -----------------------------------------------------------------------
    vm.label("fn_rad_add")
    lbl_ra_1nz = vm.fresh("ra_1nz")
    a.br_if("r1", lbl_ra_1nz)
    vm.mov("r1", "r3")
    vm.mov("r2", "r4")
    vm.emit_ret()
    vm.label(lbl_ra_1nz)
    lbl_ra_2nz = vm.fresh("ra_2nz")
    a.br_if("r3", lbl_ra_2nz)
    vm.emit_ret()
    vm.label(lbl_ra_2nz)
    # Swap so r2 (eb1) >= r4 (eb2)
    lbl_ra_ord = vm.fresh("ra_ord")
    a.lt("r15", "r2", "r4")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ra_ord)
    vm.mov("r5", "r1")
    vm.mov("r1", "r3")
    vm.mov("r3", "r5")
    vm.mov("r5", "r2")
    vm.mov("r2", "r4")
    vm.mov("r4", "r5")
    vm.label(lbl_ra_ord)
    # d = eb1 - eb2 >= 0
    a.sub_borrow("r5", "r15", "r2", "r4", "r13")
    lbl_ra_bigd = vm.fresh("ra_bigd")
    lbl_ra_d0 = vm.fresh("ra_d0")
    lbl_ra_sum = vm.fresh("ra_sum")
    a.movi("r6", 64)
    a.lt("r15", "r5", "r6")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ra_bigd)
    a.eq("r15", "r5", "r13")
    a.br_if("r15", lbl_ra_d0)
    # 1 <= d <= 63: q = (rm2 >> d) + ((rm2 << (64-d)) != 0)
    a.shr("r6", "r3", "r5")
    a.movi("r7", 64)
    a.sub_borrow("r7", "r15", "r7", "r5", "r13")
    a.shl("r8", "r3", "r7")
    a.eq("r8", "r8", "r13")
    a.movi("r9", 1)
    a.cmov("r8", "r8", "r13", "r9")
    a.add_carry("r3", "r15", "r6", "r8", "r13")  # r3 = q (cannot overflow since d >= 1)
    vm.jmp(lbl_ra_sum)
    vm.label(lbl_ra_bigd)
    a.movi("r3", 1)
    vm.jmp(lbl_ra_sum)
    vm.label(lbl_ra_d0)
    vm.label(lbl_ra_sum)
    # (lo, hi) = rm1 + r3 at eb = r2 -> pass to fn_rad_norm_u128!
    a.add_carry("r1", "r4", "r1", "r3", "r13")   # r1=lo, r4=hi(carry)
    vm.mov("r3", "r2")                           # r3=eb
    vm.mov("r2", "r4")                           # r2=hi
    a.movi("r15", 1)
    a.br_if("r15", "fn_rad_norm_u128")           # tail-call!

    # -----------------------------------------------------------------------
    # 3. `fn_unpack_w0`: (r1=w0) -> (r2=sign, r3=eb_r); traps if trap==1 or e_m != -192
    # -----------------------------------------------------------------------
    vm.label("fn_unpack_w0")
    a.movi("r4", 31)
    a.shr("r5", "r1", "r4")
    a.movi("r6", 1)
    a.bit_and("r5", "r5", "r6")
    a.br_if("r5", "__trap")                      # trap bit == 1 -> FAIL!
    a.movi("r4", 30)
    a.shr("r2", "r1", "r4")
    a.bit_and("r2", "r2", "r6")                     # r2 = sign
    a.movi("r4", 32)
    a.shr("r3", "r1", "r4")
    a.movi("r4", MASK30)
    a.bit_and("r3", "r3", "r4")
    a.movi("r4", SIGN30)
    a.bit_xor("r3", "r3", "r4")                     # r3 = eb_r
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 4. `fn_pack_w0`: (r1=sign, r2=eb_r) -> (r1=w0)
    # -----------------------------------------------------------------------
    vm.label("fn_pack_w0")
    a.movi("r4", SIGN30)
    a.bit_xor("r5", "r2", "r4")
    a.movi("r4", MASK30)
    a.bit_and("r5", "r5", "r4")
    a.movi("r4", 32)
    a.shl("r5", "r5", "r4")                      # raw_er << 32
    a.movi("r4", 30)
    a.shl("r6", "r1", "r4")                      # sign << 30
    a.bit_or("r5", "r5", "r6")
    # W0_BASE_TEMPLATE = EM_RAW30 | (2 << 62): build 64-bit constant cleanly (> 38 bits!)
    a.movi("r6", EM_RAW30)
    a.bit_or("r5", "r5", "r6")
    a.movi("r6", 2)
    a.movi("r4", 62)
    a.shl("r6", "r6", "r4")
    a.bit_or("r1", "r5", "r6")
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 5. `fn_dball_from_i64`: (r0=dst, r1=mag_u64, r2=sign) -> writes exact DBall<4>
    # -----------------------------------------------------------------------
    vm.label("fn_dball_from_i64")
    # If mag == 0 -> sign = 0
    a.eq("r15", "r1", "r13")
    a.cmov("r2", "r15", "r13", "r2")
    vm.store_g(G_L0_0, "r0")
    vm.store_g(G_L0_1, "r1")
    vm.mov("r1", "r2")
    a.movi("r2", EB_M192)
    vm.emit_call("fn_pack_w0")                   # r1 = w0
    vm.load_g("r0", G_L0_0)
    vm.load_g("r2", G_L0_1)                      # r2 = mag_u64 (= m3!)
    a.store_mem("r0", "r1")                      # w0
    a.movi("r3", 1)
    a.add_carry("r0", "r15", "r0", "r3", "r13")
    a.store_mem("r0", "r13")                     # w1 = r_m = 0
    a.add_carry("r0", "r15", "r0", "r3", "r13")
    a.store_mem("r0", "r13")                     # m0 = 0
    a.add_carry("r0", "r15", "r0", "r3", "r13")
    a.store_mem("r0", "r13")                     # m1 = 0
    a.add_carry("r0", "r15", "r0", "r3", "r13")
    a.store_mem("r0", "r13")                     # m2 = 0
    a.add_carry("r0", "r15", "r0", "r3", "r13")
    a.store_mem("r0", "r2")                      # m3 = mag_u64
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 6. `fn_dball_copy`: (r0=dst, r1=src) -> copies 6 words
    # -----------------------------------------------------------------------
    vm.label("fn_dball_copy")
    a.movi("r3", 1)
    for idx in range(6):
        a.load_mem("r2", "r1")
        a.store_mem("r0", "r2")
        if idx < 5:
            a.add_carry("r0", "r15", "r0", "r3", "r13")
            a.add_carry("r1", "r15", "r1", "r3", "r13")
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 7. `fn_dball_add_sub`: (r0=dst, r1=a, r2=b, r3=sub_flag)
    # -----------------------------------------------------------------------
    vm.label("fn_dball_add_sub")
    vm.store_g(G_SUB_DST, "r0")
    vm.store_g(G_SUB_A, "r1")
    vm.store_g(G_SUB_B, "r2")
    vm.store_g(G_SUB_FLG, "r3")
    # Unpack A header & radius
    a.load_mem("r1", "r1")                       # w0_a
    vm.emit_call("fn_unpack_w0")                 # r2=sa, r3=eba
    vm.store_g(G_SUB_R0, "r2")                   # sa
    vm.store_g(G_SUB_R1, "r3")                   # eba
    vm.load_g("r4", G_SUB_A)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    a.load_mem("r6", "r4")                       # rma
    vm.store_g(G_SUB_R2, "r6")
    # Unpack B header & radius
    vm.load_g("r4", G_SUB_B)
    a.load_mem("r1", "r4")                       # w0_b
    vm.emit_call("fn_unpack_w0")                 # r2=sb, r3=ebb
    vm.load_g("r5", G_SUB_FLG)
    a.bit_xor("r2", "r2", "r5")                     # sb ^= sub_flag
    vm.store_g(G_SUB_R3, "r2")                   # sb_eff
    vm.store_g(G_SUB_R4, "r3")                   # ebb
    vm.load_g("r4", G_SUB_B)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    a.load_mem("r6", "r4")                       # rmb
    # Combine radii: fn_rad_add(rma, eba, rmb, ebb)
    vm.load_g("r1", G_SUB_R2)
    vm.load_g("r2", G_SUB_R1)
    vm.mov("r3", "r6")
    vm.load_g("r4", G_SUB_R4)
    vm.emit_call("fn_rad_add")                   # r1=rm_out, r2=eb_out
    vm.store_g(G_SUB_R5, "r1")
    vm.store_g(G_SUB_R6, "r2")
    # Load A[0..3] into r0..r3 and B[0..3] into r4..r7
    vm.load_g("r8", G_SUB_A)
    a.movi("r9", 2)
    a.add_carry("r8", "r15", "r8", "r9", "r13")
    a.movi("r9", 1)
    a.load_mem("r0", "r8")
    a.add_carry("r8", "r15", "r8", "r9", "r13")
    a.load_mem("r1", "r8")
    a.add_carry("r8", "r15", "r8", "r9", "r13")
    a.load_mem("r2", "r8")
    a.add_carry("r8", "r15", "r8", "r9", "r13")
    a.load_mem("r3", "r8")

    vm.load_g("r8", G_SUB_B)
    a.movi("r9", 2)
    a.add_carry("r8", "r15", "r8", "r9", "r13")
    a.movi("r9", 1)
    a.load_mem("r4", "r8")
    a.add_carry("r8", "r15", "r8", "r9", "r13")
    a.load_mem("r5", "r8")
    a.add_carry("r8", "r15", "r8", "r9", "r13")
    a.load_mem("r6", "r8")
    a.add_carry("r8", "r15", "r8", "r9", "r13")
    a.load_mem("r7", "r8")

    # Compare sa vs sb_eff
    vm.load_g("r8", G_SUB_R0)                    # sa
    vm.load_g("r9", G_SUB_R3)                    # sb_eff
    lbl_as_diff = vm.fresh("as_diff")
    lbl_as_store = vm.fresh("as_store")
    a.eq("r15", "r8", "r9")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_as_diff)

    # Same sign: add A + B, trap on carry out!
    a.add_carry("r0", "r10", "r0", "r4", "r13")
    a.add_carry("r1", "r10", "r1", "r5", "r10")
    a.add_carry("r2", "r10", "r2", "r6", "r10")
    a.add_carry("r3", "r10", "r3", "r7", "r10")
    a.br_if("r10", "__trap")                     # 256-bit center overflow!
    # r8 holds result sign
    vm.jmp(lbl_as_store)

    vm.label(lbl_as_diff)
    # Different signs: try A - B into (r10, r11, r12, r14) with borrow in r15
    a.sub_borrow("r10", "r15", "r0", "r4", "r13")
    a.sub_borrow("r11", "r15", "r1", "r5", "r15")
    a.sub_borrow("r12", "r15", "r2", "r6", "r15")
    a.sub_borrow("r14", "r15", "r3", "r7", "r15")
    lbl_as_bgt = vm.fresh("as_bgt")
    a.br_if("r15", lbl_as_bgt)
    # A >= B: result = (r10, r11, r12, r14), sign = r8 (sa)
    vm.mov("r0", "r10")
    vm.mov("r1", "r11")
    vm.mov("r2", "r12")
    vm.mov("r3", "r14")
    vm.jmp(lbl_as_store)

    vm.label(lbl_as_bgt)
    # B > A: result = B - A, sign = r9 (sb_eff)
    a.sub_borrow("r0", "r15", "r4", "r0", "r13")
    a.sub_borrow("r1", "r15", "r5", "r1", "r15")
    a.sub_borrow("r2", "r15", "r6", "r2", "r15")
    a.sub_borrow("r3", "r15", "r7", "r3", "r15")
    vm.mov("r8", "r9")

    vm.label(lbl_as_store)
    # Canonicalize sign = 0 when m == 0
    a.bit_or("r10", "r0", "r1")
    a.bit_or("r10", "r10", "r2")
    a.bit_or("r10", "r10", "r3")
    a.eq("r15", "r10", "r13")
    a.cmov("r8", "r15", "r13", "r8")
    # Save m0..m3 temporarily into G_SUB_R7..R10
    vm.store_g(G_SUB_R7, "r0")
    vm.store_g(G_SUB_R8, "r1")
    vm.store_g(G_SUB_R9, "r2")
    vm.store_g(G_SUB_R10, "r3")
    vm.mov("r1", "r8")
    vm.load_g("r2", G_SUB_R6)                    # eb_out
    vm.emit_call("fn_pack_w0")                   # r1 = w0
    vm.load_g("r0", G_SUB_DST)
    a.store_mem("r0", "r1")
    a.movi("r9", 1)
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    vm.load_g("r2", G_SUB_R5)                    # rm_out
    a.store_mem("r0", "r2")
    for g_reg in (G_SUB_R7, G_SUB_R8, G_SUB_R9, G_SUB_R10):
        a.add_carry("r0", "r15", "r0", "r9", "r13")
        vm.load_g("r2", g_reg)
        a.store_mem("r0", "r2")
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 8. `fn_dball_mul`: (r0=dst, r1=a, r2=b)
    #    Exact 256x256 -> 512 center product >> 192 + tight 64-frac-bit outward radius!
    # -----------------------------------------------------------------------
    vm.label("fn_dball_mul")
    vm.store_g(G_SUB_DST, "r0")
    vm.store_g(G_SUB_A, "r1")
    vm.store_g(G_SUB_B, "r2")
    # Unpack A & B headers/radii
    a.load_mem("r1", "r1")
    vm.emit_call("fn_unpack_w0")                 # r2=sa, r3=eba
    vm.store_g(G_SUB_R0, "r2")
    vm.store_g(G_SUB_R1, "r3")
    vm.load_g("r4", G_SUB_A)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    a.load_mem("r6", "r4")                       # rma
    vm.store_g(G_SUB_R2, "r6")

    vm.load_g("r4", G_SUB_B)
    a.load_mem("r1", "r4")
    vm.emit_call("fn_unpack_w0")                 # r2=sb, r3=ebb
    vm.load_g("r5", G_SUB_R0)
    a.bit_xor("r5", "r5", "r2")                     # sign_out = sa ^ sb
    vm.store_g(G_SUB_R0, "r5")
    vm.store_g(G_SUB_R3, "r3")                   # ebb
    vm.load_g("r4", G_SUB_B)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    a.load_mem("r6", "r4")                       # rmb
    vm.store_g(G_SUB_R4, "r6")

    # Zero 8-word product accumulator P[0..7] at G_DIV_Q0..G_DIV_REM3 (8 consecutive slots: 101..108)
    P_BASE = G_DIV_Q0
    for idx in range(8):
        vm.store_g(P_BASE + idx, "r13")

    # Load A[0..3] into G_DIV_A0..A3 and B[0..3] into G_DIV_B0..B3
    vm.load_g("r4", G_SUB_A)
    a.movi("r5", 2)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    a.movi("r5", 1)
    for idx in range(4):
        a.load_mem("r6", "r4")
        vm.store_g(G_DIV_A0 + idx, "r6")
        if idx < 3:
            a.add_carry("r4", "r15", "r4", "r5", "r13")

    vm.load_g("r4", G_SUB_B)
    a.movi("r5", 2)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    a.movi("r5", 1)
    for idx in range(4):
        a.load_mem("r6", "r4")
        vm.store_g(G_DIV_B0 + idx, "r6")
        if idx < 3:
            a.add_carry("r4", "r15", "r4", "r5", "r13")

    # Unrolled 4x4 schoolbook multiply into P[0..7] (ZERO loop overhead!)
    for i in range(4):
        vm.load_g("r0", G_DIV_A0 + i)
        for j in range(4):
            vm.load_g("r1", G_DIV_B0 + j)
            a.mul_wide("r2", "r3", "r0", "r1")   # r2=lo, r3=hi
            k = i + j
            vm.load_g("r4", P_BASE + k)
            a.add_carry("r4", "r5", "r4", "r2", "r13")
            vm.store_g(P_BASE + k, "r4")
            vm.load_g("r4", P_BASE + k + 1)
            a.add_carry("r4", "r5", "r4", "r3", "r5")
            vm.store_g(P_BASE + k + 1, "r4")
            # Propagate carry r5 up to P[7]
            for cidx in range(k + 2, 8):
                vm.load_g("r4", P_BASE + cidx)
                a.add_carry("r4", "r5", "r4", "r13", "r5")
                vm.store_g(P_BASE + cidx, "r4")

    # Check P[7] == 0 (else 256-bit center overflow!)
    vm.load_g("r4", P_BASE + 7)
    a.br_if("r4", "__trap")

    # trunc = (P[0] | P[1] | P[2]) != 0
    vm.load_g("r4", P_BASE + 0)
    vm.load_g("r5", P_BASE + 1)
    vm.load_g("r6", P_BASE + 2)
    a.bit_or("r4", "r4", "r5")
    a.bit_or("r4", "r4", "r6")
    a.eq("r4", "r4", "r13")
    a.movi("r5", 1)
    a.cmov("r4", "r4", "r13", "r5")              # r4 = trunc (0 or 1)
    vm.store_g(G_SUB_R11, "r4")

    # Outward radius terms:
    # Term 1: (a_top128 + 1) * rmb * 2^(ebb - 64) where a_top128 = a3*2^64 + a2
    # Wait: (a3*2^64 + a2 + 1) * rmb = a3*rmb*2^64 + a2*rmb + rmb -> in units of 2^ebb:
    #   = (a3*rmb) + ((a2*rmb + rmb) >> 64) + sticky!
    # Even tighter & exact: compute exact 192-bit (a3*2^64 + a2 + 1)*rmb at (ebb - 64):
    #   lo64 = lo(a2*rmb) + rmb (carry c1)
    #   mid64 = hi(a2*rmb) + lo(a3*rmb) + c1 (carry c2)
    #   hi64 = hi(a3*rmb) + c2
    #   Then if hi64 != 0: rad_norm_u128(mid64 + (lo64!=0), hi64, ebb) (with carry into hi64)
    #   Else: rad_norm_u128(lo64, mid64, ebb - 64)!
    def _emit_scale_rad(a2_addr: int, a3_addr: int, rm_addr: int, eb_addr: int, out_rm: int, out_eb: int) -> None:
        lbl_zero = vm.fresh("sr_z")
        lbl_done = vm.fresh("sr_d")
        vm.load_g("r0", rm_addr)
        a.eq("r15", "r0", "r13")
        a.br_if("r15", lbl_zero)
        vm.load_g("r1", a2_addr)
        vm.load_g("r2", a3_addr)
        a.mul_wide("r3", "r4", "r1", "r0")       # a2*rm = (r3, r4)
        a.add_carry("r3", "r5", "r3", "r0", "r13")  # lo64 = r3 + rm, carry r5
        a.mul_wide("r6", "r7", "r2", "r0")       # a3*rm = (r6, r7)
        a.add_carry("r4", "r8", "r4", "r6", "r5")   # mid64 = r4 + r6 + c1, carry r8
        a.add_carry("r7", "r9", "r7", "r13", "r8")  # hi64 = r7 + c2 (r9=0 since a3<2^64)
        vm.load_g("r10", eb_addr)
        lbl_hi_nz = vm.fresh("sr_hinz")
        a.br_if("r7", lbl_hi_nz)
        # hi64 == 0: pass (lo64=r3, mid64=r4, eb-64) to fn_rad_norm_u128
        vm.mov("r1", "r3")
        vm.mov("r2", "r4")
        a.movi("r11", 64)
        a.sub_borrow("r3", "r15", "r10", "r11", "r13")
        vm.emit_call("fn_rad_norm_u128")
        vm.store_g(out_rm, "r1")
        vm.store_g(out_eb, "r2")
        vm.jmp(lbl_done)
        vm.label(lbl_hi_nz)
        # hi64 != 0: fold sticky=(lo64 != 0) into (mid64, hi64) at eb=r10
        a.eq("r11", "r3", "r13")
        a.movi("r12", 1)
        a.cmov("r11", "r11", "r13", "r12")
        a.add_carry("r1", "r12", "r4", "r11", "r13")
        a.add_carry("r2", "r15", "r7", "r13", "r12")
        a.br_if("r15", "__trap")
        vm.mov("r3", "r10")
        vm.emit_call("fn_rad_norm_u128")
        vm.store_g(out_rm, "r1")
        vm.store_g(out_eb, "r2")
        vm.jmp(lbl_done)
        vm.label(lbl_zero)
        vm.store_g(out_rm, "r13")
        a.movi("r1", EB_M192)
        vm.store_g(out_eb, "r1")
        vm.label(lbl_done)

    _emit_scale_rad(G_DIV_A2, G_DIV_A3, G_SUB_R4, G_SUB_R3, G_SUB_R5, G_SUB_R6)  # Term 1 -> (R5, R6)
    _emit_scale_rad(G_DIV_B2, G_DIV_B3, G_SUB_R2, G_SUB_R1, G_SUB_R7, G_SUB_R8)  # Term 2 -> (R7, R8)
    # Term 1 + Term 2 -> (R5, R6)
    vm.load_g("r1", G_SUB_R5)
    vm.load_g("r2", G_SUB_R6)
    vm.load_g("r3", G_SUB_R7)
    vm.load_g("r4", G_SUB_R8)
    vm.emit_call("fn_rad_add")
    vm.store_g(G_SUB_R5, "r1")
    vm.store_g(G_SUB_R6, "r2")

    # Term 3: (rma * rmb) at (eba + ebb - E_BIAS)
    vm.load_g("r0", G_SUB_R2)
    vm.load_g("r1", G_SUB_R4)
    a.mul_wide("r2", "r3", "r0", "r1")           # (lo, hi)
    lbl_m_t3_z = vm.fresh("mt3_z")
    a.bit_or("r4", "r2", "r3")
    a.eq("r15", "r4", "r13")
    a.br_if("r15", lbl_m_t3_z)
    vm.load_g("r4", G_SUB_R1)                    # eba
    vm.load_g("r5", G_SUB_R3)                    # ebb
    a.add_carry("r4", "r15", "r4", "r5", "r13")  # eba + ebb
    a.movi("r5", E_BIAS)
    # If eba + ebb < E_BIAS - E_MAX -> underflow clamp to (1, E_BIAS - E_MAX)
    lbl_m_t3_norm = vm.fresh("mt3_n")
    lbl_m_t3_add = vm.fresh("mt3_add")
    a.sub_borrow("r6", "r7", "r4", "r5", "r13")  # r6 = eba + ebb - E_BIAS (borrow r7 if < 0)
    a.br_if("r7", "__trap")
    # Clamp tiny exponent below E_BIAS - E_MAX cleanly to (1, EB_M192) if < E_BIAS - E_MAX
    a.movi("r8", E_BIAS - E_MAX)
    a.lt("r15", "r6", "r8")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_m_t3_norm)
    a.movi("r1", 1)
    a.movi("r2", EB_M192)
    vm.jmp(lbl_m_t3_add)
    vm.label(lbl_m_t3_norm)
    vm.mov("r1", "r2")
    vm.mov("r2", "r3")
    vm.mov("r3", "r6")
    vm.emit_call("fn_rad_norm_u128")
    vm.label(lbl_m_t3_add)
    vm.mov("r3", "r1")
    vm.mov("r4", "r2")
    vm.load_g("r1", G_SUB_R5)
    vm.load_g("r2", G_SUB_R6)
    vm.emit_call("fn_rad_add")
    vm.store_g(G_SUB_R5, "r1")
    vm.store_g(G_SUB_R6, "r2")
    vm.label(lbl_m_t3_z)

    # Term 4: if trunc != 0 -> add (1, EB_M192)
    lbl_m_notr = vm.fresh("m_notr")
    vm.load_g("r4", G_SUB_R11)
    a.eq("r15", "r4", "r13")
    a.br_if("r15", lbl_m_notr)
    vm.load_g("r1", G_SUB_R5)
    vm.load_g("r2", G_SUB_R6)
    a.movi("r3", 1)
    a.movi("r4", EB_M192)
    vm.emit_call("fn_rad_add")
    vm.store_g(G_SUB_R5, "r1")
    vm.store_g(G_SUB_R6, "r2")
    vm.label(lbl_m_notr)

    # Result center is P[3..6]; canonicalize sign if all zero
    vm.load_g("r4", P_BASE + 3)
    vm.load_g("r5", P_BASE + 4)
    vm.load_g("r6", P_BASE + 5)
    vm.load_g("r7", P_BASE + 6)
    a.bit_or("r8", "r4", "r5")
    a.bit_or("r8", "r8", "r6")
    a.bit_or("r8", "r8", "r7")
    vm.load_g("r1", G_SUB_R0)
    a.eq("r15", "r8", "r13")
    a.cmov("r1", "r15", "r13", "r1")
    vm.load_g("r2", G_SUB_R6)
    vm.emit_call("fn_pack_w0")                   # r1 = w0
    vm.load_g("r0", G_SUB_DST)
    a.store_mem("r0", "r1")
    a.movi("r9", 1)
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    vm.load_g("r2", G_SUB_R5)
    a.store_mem("r0", "r2")
    for idx in range(3, 7):
        a.add_carry("r0", "r15", "r0", "r9", "r13")
        vm.load_g("r2", P_BASE + idx)
        a.store_mem("r0", "r2")
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 9. `fn_div128_u64`: (r1=hi, r2=lo, r3=d) -> (r1=q_hi, r2=q_lo, r3=rem)
    #    Exact 128-bit / 64-bit restoring binary division (128 iters, ~15 insns/iter)
    # -----------------------------------------------------------------------
    vm.label("fn_div128_u64")
    a.eq("r15", "r3", "r13")
    a.br_if("r15", "__trap")
    a.movi("r4", 0)                              # rem = 0
    a.movi("r5", 0)                              # q_hi = 0
    a.movi("r6", 0)                              # q_lo = 0
    a.movi("r7", 128)                            # iter = 128
    a.movi("r8", 63)
    a.movi("r9", 1)
    lbl_d128_lp = vm.fresh("d128_lp")
    lbl_d128_nosub = vm.fresh("d128_nosub")
    vm.label(lbl_d128_lp)
    # Top bit of (r1, r2) -> r10; shift (r1, r2) left by 1
    a.shr("r10", "r1", "r8")                     # top bit of hi
    a.shl("r1", "r1", "r9")
    a.shr("r11", "r2", "r8")
    a.bit_or("r1", "r1", "r11")
    a.shl("r2", "r2", "r9")
    # Shift rem left by 1 with carry_out r12, OR in r10
    a.shr("r12", "r4", "r8")                     # rem overflow bit!
    a.shl("r4", "r4", "r9")
    a.bit_or("r4", "r4", "r10")
    # Shift (q_hi, q_lo) left by 1
    a.shl("r5", "r5", "r9")
    a.shr("r11", "r6", "r8")
    a.bit_or("r5", "r5", "r11")
    a.shl("r6", "r6", "r9")
    # If r12 != 0 OR rem >= d: rem -= d, q_lo |= 1
    a.lt("r11", "r4", "r3")                      # r11 = (rem < d)
    a.cmov("r11", "r12", "r13", "r11")           # if r12!=0 -> not less (r11=0)
    a.br_if("r11", lbl_d128_nosub)
    a.sub_borrow("r4", "r15", "r4", "r3", "r13")
    a.bit_or("r6", "r6", "r9")
    vm.label(lbl_d128_nosub)
    a.sub_borrow("r7", "r15", "r7", "r9", "r13")
    a.br_if("r7", lbl_d128_lp)
    vm.mov("r1", "r5")
    vm.mov("r2", "r6")
    vm.mov("r3", "r4")
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 10. `fn_dball_div_u64`: (r0=dst, r1=a, r2=d_u64)
    # -----------------------------------------------------------------------
    vm.label("fn_dball_div_u64")
    a.eq("r15", "r2", "r13")
    a.br_if("r15", "__trap")
    vm.store_g(G_SUB_DST, "r0")
    vm.store_g(G_SUB_A, "r1")
    vm.store_g(G_SUB_FLG, "r2")                  # d_u64
    # Unpack header & radius
    a.load_mem("r1", "r1")
    vm.emit_call("fn_unpack_w0")                 # r2=sa, r3=eba
    vm.store_g(G_SUB_R0, "r2")
    vm.store_g(G_SUB_R1, "r3")
    vm.load_g("r4", G_SUB_A)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    a.load_mem("r6", "r4")                       # rma
    vm.store_g(G_SUB_R2, "r6")
    # Load A[0..3] into G_DIV_A0..A3
    for idx in range(4):
        a.add_carry("r4", "r15", "r4", "r5", "r13")
        a.load_mem("r6", "r4")
        vm.store_g(G_DIV_A0 + idx, "r6")

    # Divide 256-bit A[3..0] by d using TWO calls to fn_div128_u64!
    # (1) (A3, A2) / d -> (Q3, Q2, rem_hi)
    vm.load_g("r1", G_DIV_A3)
    vm.load_g("r2", G_DIV_A2)
    vm.load_g("r3", G_SUB_FLG)
    vm.emit_call("fn_div128_u64")
    vm.store_g(G_DIV_Q3, "r1")
    vm.store_g(G_DIV_Q2, "r2")
    # (2) (rem_hi, A1) / d -> (_, Q1, rem_mid)
    vm.mov("r1", "r3")
    vm.load_g("r2", G_DIV_A1)
    vm.load_g("r3", G_SUB_FLG)
    vm.emit_call("fn_div128_u64")
    vm.store_g(G_DIV_Q1, "r2")
    # (3) (rem_mid, A0) / d -> (_, Q0, rem_final)
    vm.mov("r1", "r3")
    vm.load_g("r2", G_DIV_A0)
    vm.load_g("r3", G_SUB_FLG)
    vm.emit_call("fn_div128_u64")
    vm.store_g(G_DIV_Q0, "r2")
    vm.store_g(G_SUB_R11, "r3")                  # rem_final != 0 iff truncated

    # Radius: ceil((rma << 64) / d) * 2^(eba - 64) + (trunc ? 2^-192 : 0)
    vm.load_g("r1", G_SUB_R2)
    lbl_du_rz = vm.fresh("du_rz")
    lbl_du_rd = vm.fresh("du_rd")
    a.eq("r15", "r1", "r13")
    a.br_if("r15", lbl_du_rz)
    a.movi("r2", 0)
    vm.load_g("r3", G_SUB_FLG)
    vm.emit_call("fn_div128_u64")                # (r1=qh, r2=ql, r3=rem)
    # Add 1 if rem != 0
    a.eq("r4", "r3", "r13")
    a.movi("r5", 1)
    a.cmov("r4", "r4", "r13", "r5")
    a.add_carry("r2", "r6", "r2", "r4", "r13")
    a.add_carry("r1", "r15", "r1", "r13", "r6")
    # Normalize (lo=r2, hi=r1, eb=eba-64)
    vm.mov("r4", "r1")
    vm.mov("r1", "r2")
    vm.mov("r2", "r4")
    vm.load_g("r3", G_SUB_R1)
    a.movi("r5", 64)
    a.sub_borrow("r3", "r15", "r3", "r5", "r13")
    vm.emit_call("fn_rad_norm_u128")
    vm.store_g(G_SUB_R5, "r1")
    vm.store_g(G_SUB_R6, "r2")
    vm.jmp(lbl_du_rd)
    vm.label(lbl_du_rz)
    vm.store_g(G_SUB_R5, "r13")
    a.movi("r1", EB_M192)
    vm.store_g(G_SUB_R6, "r1")
    vm.label(lbl_du_rd)

    # Add truncation error (1, EB_M192) if rem_final != 0
    lbl_du_notr = vm.fresh("du_notr")
    vm.load_g("r4", G_SUB_R11)
    a.eq("r15", "r4", "r13")
    a.br_if("r15", lbl_du_notr)
    vm.load_g("r1", G_SUB_R5)
    vm.load_g("r2", G_SUB_R6)
    a.movi("r3", 1)
    a.movi("r4", EB_M192)
    vm.emit_call("fn_rad_add")
    vm.store_g(G_SUB_R5, "r1")
    vm.store_g(G_SUB_R6, "r2")
    vm.label(lbl_du_notr)

    # Store result
    vm.load_g("r4", G_DIV_Q0)
    vm.load_g("r5", G_DIV_Q1)
    vm.load_g("r6", G_DIV_Q2)
    vm.load_g("r7", G_DIV_Q3)
    a.bit_or("r8", "r4", "r5")
    a.bit_or("r8", "r8", "r6")
    a.bit_or("r8", "r8", "r7")
    vm.load_g("r1", G_SUB_R0)
    a.eq("r15", "r8", "r13")
    a.cmov("r1", "r15", "r13", "r1")
    vm.load_g("r2", G_SUB_R6)
    vm.emit_call("fn_pack_w0")
    vm.load_g("r0", G_SUB_DST)
    a.store_mem("r0", "r1")
    a.movi("r9", 1)
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    vm.load_g("r2", G_SUB_R5)
    a.store_mem("r0", "r2")
    for gq in (G_DIV_Q0, G_DIV_Q1, G_DIV_Q2, G_DIV_Q3):
        a.add_carry("r0", "r15", "r0", "r9", "r13")
        vm.load_g("r2", gq)
        a.store_mem("r0", "r2")
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 11. `fn_rad_to_q192`: (r1=rm, r2=eb) -> 256-bit ceiling in (r4, r5, r6, r7); traps if >= 2^256
    # -----------------------------------------------------------------------
    vm.label("fn_rad_to_q192")
    a.movi("r4", 0)
    a.movi("r5", 0)
    a.movi("r6", 0)
    a.movi("r7", 0)
    lbl_rq_nz = vm.fresh("rq_nz")
    a.br_if("r1", lbl_rq_nz)
    vm.emit_ret()
    vm.label(lbl_rq_nz)
    # sh = eb - EB_M192 (signed!). Compare eb vs EB_M192
    a.movi("r8", EB_M192)
    lbl_rq_neg = vm.fresh("rq_neg")
    a.lt("r15", "r2", "r8")
    a.br_if("r15", lbl_rq_neg)
    # sh >= 0: shift rm left by sh into 256 bits (r4..r7); trap if sh > 192 and overflows 256 bits
    a.sub_borrow("r3", "r15", "r2", "r8", "r13")  # r3 = sh >= 0
    a.movi("r9", 256)
    a.lt("r15", "r3", "r9")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", "__trap")
    # Put r1 in limb (sh // 64) shifted by (sh % 64), carry into next limb!
    a.movi("r9", 63)
    a.bit_and("r10", "r3", "r9")                    # bit_sh = sh & 63
    a.movi("r9", 6)
    a.shr("r11", "r3", "r9")                     # word_sh = sh >> 6 in {0,1,2,3}
    a.shl("r8", "r1", "r10")                     # lo_part
    # hi_part = (bit_sh == 0) ? 0 : (rm >> (64 - bit_sh))
    a.movi("r9", 64)
    a.sub_borrow("r9", "r15", "r9", "r10", "r13")
    a.shr("r12", "r1", "r9")
    a.eq("r15", "r10", "r13")
    a.cmov("r12", "r15", "r13", "r12")
    # Place (r8, r12) at word_sh:
    lbl_rq_w1 = vm.fresh("rq_w1")
    lbl_rq_w2 = vm.fresh("rq_w2")
    lbl_rq_w3 = vm.fresh("rq_w3")
    a.br_if("r11", lbl_rq_w1)
    vm.mov("r4", "r8")
    vm.mov("r5", "r12")
    vm.emit_ret()
    vm.label(lbl_rq_w1)
    a.movi("r9", 1)
    a.eq("r15", "r11", "r9")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_rq_w2)
    vm.mov("r5", "r8")
    vm.mov("r6", "r12")
    vm.emit_ret()
    vm.label(lbl_rq_w2)
    a.movi("r9", 2)
    a.eq("r15", "r11", "r9")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_rq_w3)
    vm.mov("r6", "r8")
    vm.mov("r7", "r12")
    vm.emit_ret()
    vm.label(lbl_rq_w3)
    a.br_if("r12", "__trap")                     # overflow past 256 bits!
    vm.mov("r7", "r8")
    vm.emit_ret()

    vm.label(lbl_rq_neg)
    # d = EB_M192 - eb > 0
    a.sub_borrow("r3", "r15", "r8", "r2", "r13")
    lbl_rq_tiny = vm.fresh("rq_tiny")
    a.movi("r9", 64)
    a.lt("r15", "r3", "r9")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_rq_tiny)
    a.shr("r4", "r1", "r3")
    a.movi("r9", 64)
    a.sub_borrow("r9", "r15", "r9", "r3", "r13")
    a.shl("r10", "r1", "r9")
    a.eq("r10", "r10", "r13")
    a.movi("r11", 1)
    a.cmov("r10", "r10", "r13", "r11")
    a.add_carry("r4", "r5", "r4", "r10", "r13")
    vm.emit_ret()
    vm.label(lbl_rq_tiny)
    a.movi("r4", 1)
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 12. `fn_dball_div`: (r0=dst, r1=a, r2=b)
    #     Checks b_lo = m_b - rad_q192(b) > 0, exact 448/256 long division + rigorous outward radius!
    # -----------------------------------------------------------------------
    vm.label("fn_dball_div")
    vm.store_g(G_SUB_DST, "r0")
    vm.store_g(G_SUB_A, "r1")
    vm.store_g(G_SUB_B, "r2")
    # Unpack A & B headers/radii/mantissas
    a.load_mem("r1", "r1")
    vm.emit_call("fn_unpack_w0")
    vm.store_g(G_DIV_SIGN, "r2")
    vm.store_g(G_DIV_EBA, "r3")
    vm.load_g("r4", G_SUB_A)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    a.load_mem("r6", "r4")
    vm.store_g(G_DIV_RMA, "r6")
    for idx in range(4):
        a.add_carry("r4", "r15", "r4", "r5", "r13")
        a.load_mem("r6", "r4")
        vm.store_g(G_DIV_A0 + idx, "r6")

    vm.load_g("r4", G_SUB_B)
    a.load_mem("r1", "r4")
    vm.emit_call("fn_unpack_w0")
    vm.load_g("r5", G_DIV_SIGN)
    a.bit_xor("r5", "r5", "r2")
    vm.store_g(G_DIV_SIGN, "r5")
    vm.store_g(G_DIV_EBB, "r3")
    vm.load_g("r4", G_SUB_B)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    a.load_mem("r6", "r4")
    vm.store_g(G_DIV_RMB, "r6")
    for idx in range(4):
        a.add_carry("r4", "r15", "r4", "r5", "r13")
        a.load_mem("r6", "r4")
        vm.store_g(G_DIV_B0 + idx, "r6")

    # Compute b_lo = m_B - rad_q192(rmb, ebb); trap if borrow or b_lo == 0!
    vm.load_g("r1", G_DIV_RMB)
    vm.load_g("r2", G_DIV_EBB)
    vm.emit_call("fn_rad_to_q192")               # (r4, r5, r6, r7)
    vm.load_g("r0", G_DIV_B0)
    vm.load_g("r1", G_DIV_B1)
    vm.load_g("r2", G_DIV_B2)
    vm.load_g("r3", G_DIV_B3)
    a.sub_borrow("r0", "r15", "r0", "r4", "r13")
    a.sub_borrow("r1", "r15", "r1", "r5", "r15")
    a.sub_borrow("r2", "r15", "r2", "r6", "r15")
    a.sub_borrow("r3", "r15", "r3", "r7", "r15")
    a.br_if("r15", "__trap")                     # 0 in B!
    a.bit_or("r8", "r0", "r1")
    a.bit_or("r8", "r8", "r2")
    a.bit_or("r8", "r8", "r3")
    a.eq("r15", "r8", "r13")
    a.br_if("r15", "__trap")                     # b_lo == 0!
    vm.store_g(G_DIV_BLO0, "r0")
    vm.store_g(G_DIV_BLO1, "r1")
    vm.store_g(G_DIV_BLO2, "r2")
    vm.store_g(G_DIV_BLO3, "r3")

    # 448-bit (m_A << 192) / 256-bit m_B -> 256-bit Q[0..3]
    # Use r0..r4 = rem[0..4] (320 bits!), r5..r8 = Q[0..3] (256 bits!)
    # Store loop bit counter in G_L1_0 (447 down to 0)
    a.movi("r0", 0)
    a.movi("r1", 0)
    a.movi("r2", 0)
    a.movi("r3", 0)
    a.movi("r4", 0)
    a.movi("r5", 0)
    a.movi("r6", 0)
    a.movi("r7", 0)
    a.movi("r8", 0)
    a.movi("r9", 448)
    vm.store_g(G_L1_0, "r9")

    lbl_div_lp = vm.fresh("div_lp")
    lbl_div_bit0 = vm.fresh("div_b0")
    lbl_div_haveb = vm.fresh("div_hb")
    lbl_div_nosub = vm.fresh("div_ns")
    vm.label(lbl_div_lp)
    # bit = G_L1_0 - 1 (447 down to 0)
    vm.load_g("r9", G_L1_0)
    a.movi("r10", 1)
    a.sub_borrow("r9", "r15", "r9", "r10", "r13")
    vm.store_g(G_L1_0, "r9")
    # Fetch bit `r9` of (A << 192): if r9 >= 192, take bit (r9 - 192) of A[0..3], else 0
    a.movi("r11", 192)
    a.lt("r15", "r9", "r11")
    a.br_if("r15", lbl_div_bit0)
    a.sub_borrow("r11", "r15", "r9", "r11", "r13")  # idx = r9 - 192 in [0..255]
    a.movi("r12", 6)
    a.shr("r14", "r11", "r12")                   # limb = idx >> 6 in {0..3}
    a.movi("r12", G_DIV_A0)
    a.add_carry("r14", "r15", "r14", "r12", "r13")
    a.load_mem("r14", "r14")                     # A[limb]
    a.movi("r12", 63)
    a.bit_and("r11", "r11", "r12")                  # bit_in_limb
    a.shr("r14", "r14", "r11")
    a.bit_and("r14", "r14", "r10")                  # incoming bit in r14
    vm.jmp(lbl_div_haveb)
    vm.label(lbl_div_bit0)
    a.movi("r14", 0)
    vm.label(lbl_div_haveb)

    # Shift rem[0..4] (r0..r4) left by 1 and OR in r14
    a.movi("r11", 63)
    a.shl("r4", "r4", "r10")
    a.shr("r12", "r3", "r11")
    a.bit_or("r4", "r4", "r12")
    a.shl("r3", "r3", "r10")
    a.shr("r12", "r2", "r11")
    a.bit_or("r3", "r3", "r12")
    a.shl("r2", "r2", "r10")
    a.shr("r12", "r1", "r11")
    a.bit_or("r2", "r2", "r12")
    a.shl("r1", "r1", "r10")
    a.shr("r12", "r0", "r11")
    a.bit_or("r1", "r1", "r12")
    a.shl("r0", "r0", "r10")
    a.bit_or("r0", "r0", "r14")

    # Shift Q[0..3] (r5..r8) left by 1 (only matters for r9 < 256, harmless before since top bits must be 0!)
    a.shl("r8", "r8", "r10")
    a.shr("r12", "r7", "r11")
    a.bit_or("r8", "r8", "r12")
    a.shl("r7", "r7", "r10")
    a.shr("r12", "r6", "r11")
    a.bit_or("r7", "r7", "r12")
    a.shl("r6", "r6", "r10")
    a.shr("r12", "r5", "r11")
    a.bit_or("r6", "r6", "r12")
    a.shl("r5", "r5", "r10")

    # Trial subtract: rem - B (5 limbs, B[4] = 0), keeping borrow strictly in r11 (store_g uses r15!)
    vm.load_g("r12", G_DIV_B0)
    a.sub_borrow("r14", "r11", "r0", "r12", "r13")
    vm.store_g(G_L1_1, "r14")
    vm.load_g("r12", G_DIV_B1)
    a.sub_borrow("r14", "r11", "r1", "r12", "r11")
    vm.store_g(G_L1_2, "r14")
    vm.load_g("r12", G_DIV_B2)
    a.sub_borrow("r14", "r11", "r2", "r12", "r11")
    vm.store_g(G_L1_3, "r14")
    vm.load_g("r12", G_DIV_B3)
    a.sub_borrow("r14", "r11", "r3", "r12", "r11")
    vm.store_g(G_L1_4, "r14")
    a.sub_borrow("r14", "r11", "r4", "r13", "r11")
    a.br_if("r11", lbl_div_nosub)                # rem < B -> keep rem!
    # rem >= B: if bit >= 256 -> quotient overflow -> TRAP!
    a.movi("r12", 256)
    a.lt("r15", "r9", "r12")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", "__trap")
    vm.load_g("r0", G_L1_1)
    vm.load_g("r1", G_L1_2)
    vm.load_g("r2", G_L1_3)
    vm.load_g("r3", G_L1_4)
    vm.mov("r4", "r14")
    a.bit_or("r5", "r5", "r10")
    vm.label(lbl_div_nosub)
    a.br_if("r9", lbl_div_lp)

    # Save Q[0..3]
    vm.store_g(G_DIV_Q0, "r5")
    vm.store_g(G_DIV_Q1, "r6")
    vm.store_g(G_DIV_Q2, "r7")
    vm.store_g(G_DIV_Q3, "r8")

    # Outward radius: num_r = r_a + (q_top128 + 1) * r_b * 2^-64
    _emit_scale_rad(G_DIV_Q2, G_DIV_Q3, G_DIV_RMB, G_DIV_EBB, G_SUB_R7, G_SUB_R8)
    vm.load_g("r1", G_DIV_RMA)
    vm.load_g("r2", G_DIV_EBA)
    vm.load_g("r3", G_SUB_R7)
    vm.load_g("r4", G_SUB_R8)
    vm.emit_call("fn_rad_add")                   # r1=rn, r2=en
    vm.store_g(G_SUB_R5, "r1")
    vm.store_g(G_SUB_R6, "r2")

    # Find top 64-bit FLOOR of 256-bit b_lo: b_lo >= b_lo_64 * 2^sh_b
    # Compute bit_length of b_lo (r0..r3) -> sh_b = max(0, bl_b - 64)
    vm.load_g("r0", G_DIV_BLO0)
    vm.load_g("r1", G_DIV_BLO1)
    vm.load_g("r2", G_DIV_BLO2)
    vm.load_g("r3", G_DIV_BLO3)
    lbl_bl_3 = vm.fresh("bl3")
    lbl_bl_2 = vm.fresh("bl2")
    lbl_bl_1 = vm.fresh("bl1")
    lbl_bl_done = vm.fresh("bld")
    a.br_if("r3", lbl_bl_3)
    a.br_if("r2", lbl_bl_2)
    a.br_if("r1", lbl_bl_1)
    # Only r0 nonzero: b_lo_64 = r0, sh_b = 0
    vm.mov("r4", "r0")
    a.movi("r5", 0)
    vm.jmp(lbl_bl_done)

    def _emit_top64_from_pair(hi_r: str, lo_r: str, base_sh: int) -> None:
        # sh_in = 64 - clz(hi_r) in [1..64], total sh_b = base_sh + sh_in
        # floor((hi*2^64 + lo) >> sh_in) = (hi << (64 - sh_in)) | (lo >> sh_in)  (or hi if sh_in == 64)
        a.clz64("r6", hi_r)                      # 0..63 = 64 - sh_in
        a.movi("r7", 64)
        a.sub_borrow("r8", "r15", "r7", "r6", "r13")  # sh_in in [1..64]
        a.movi("r9", base_sh)
        a.add_carry("r5", "r15", "r9", "r8", "r13")   # r5 = sh_b
        lbl_t64_64 = vm.fresh("t64_64")
        a.eq("r15", "r8", "r7")
        a.br_if("r15", lbl_t64_64)
        a.shl("r4", hi_r, "r6")
        a.shr("r9", lo_r, "r8")
        a.bit_or("r4", "r4", "r9")
        vm.jmp(lbl_bl_done)
        vm.label(lbl_t64_64)
        vm.mov("r4", hi_r)
        vm.jmp(lbl_bl_done)

    vm.label(lbl_bl_3)
    _emit_top64_from_pair("r3", "r2", 128)
    vm.label(lbl_bl_2)
    _emit_top64_from_pair("r2", "r1", 64)
    vm.label(lbl_bl_1)
    _emit_top64_from_pair("r1", "r0", 0)
    vm.label(lbl_bl_done)
    # r4 = b_lo_64 >= 1, r5 = sh_b
    vm.store_g(G_L1_0, "r5")
    vm.load_g("r1", G_SUB_R5)                    # rn
    lbl_div_rnz = vm.fresh("div_rnz")
    lbl_div_rd = vm.fresh("div_rd")
    a.br_if("r1", lbl_div_rnz)
    a.movi("r1", 1)
    a.movi("r2", EB_M192)
    vm.jmp(lbl_div_rd)
    vm.label(lbl_div_rnz)
    a.movi("r2", 0)
    vm.mov("r3", "r4")                           # b_lo_64
    vm.emit_call("fn_div128_u64")                # (r1=qh, r2=ql, r3=rem)
    a.eq("r4", "r3", "r13")
    a.movi("r5", 1)
    a.cmov("r4", "r4", "r13", "r5")
    a.add_carry("r2", "r6", "r2", "r4", "r13")
    a.add_carry("r1", "r15", "r1", "r13", "r6")
    vm.mov("r4", "r1")
    vm.mov("r1", "r2")
    vm.mov("r2", "r4")
    # new_eb = en + 192 - sh_b - 64 = en + 128 - sh_b
    vm.load_g("r3", G_SUB_R6)
    a.movi("r5", 128)
    a.add_carry("r3", "r15", "r3", "r5", "r13")
    vm.load_g("r5", G_L1_0)
    a.sub_borrow("r3", "r15", "r3", "r5", "r13")
    vm.emit_call("fn_rad_norm_u128")
    # Add +1 * 2^-192 for center truncation
    a.movi("r3", 1)
    a.movi("r4", EB_M192)
    vm.emit_call("fn_rad_add")
    vm.label(lbl_div_rd)
    vm.store_g(G_SUB_R5, "r1")
    vm.store_g(G_SUB_R6, "r2")

    # Pack & store Q[0..3]
    vm.load_g("r4", G_DIV_Q0)
    vm.load_g("r5", G_DIV_Q1)
    vm.load_g("r6", G_DIV_Q2)
    vm.load_g("r7", G_DIV_Q3)
    a.bit_or("r8", "r4", "r5")
    a.bit_or("r8", "r8", "r6")
    a.bit_or("r8", "r8", "r7")
    vm.load_g("r1", G_DIV_SIGN)
    a.eq("r15", "r8", "r13")
    a.cmov("r1", "r15", "r13", "r1")
    vm.load_g("r2", G_SUB_R6)
    vm.emit_call("fn_pack_w0")
    vm.load_g("r0", G_SUB_DST)
    a.store_mem("r0", "r1")
    a.movi("r9", 1)
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    vm.load_g("r2", G_SUB_R5)
    a.store_mem("r0", "r2")
    for gq in (G_DIV_Q0, G_DIV_Q1, G_DIV_Q2, G_DIV_Q3):
        a.add_carry("r0", "r15", "r0", "r9", "r13")
        vm.load_g("r2", gq)
        a.store_mem("r0", "r2")
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 13. `fn_dball_sqrt_u64`: (r0=dst, r1=n_u64) -> exact isqrt(n << 384) with r_m=1, e_r=-192!
    # -----------------------------------------------------------------------
    vm.label("fn_dball_sqrt_u64")
    vm.store_g(G_SUB_DST, "r0")
    vm.store_g(G_SUB_FLG, "r1")                  # n_u64
    # 224 iterations (top 32 take 2 bits of n_u64 from bit 63..0, next 192 take 00!)
    # rem[0..4] in r0..r4, root[0..3] in r5..r8
    a.movi("r0", 0)
    a.movi("r1", 0)
    a.movi("r2", 0)
    a.movi("r3", 0)
    a.movi("r4", 0)
    a.movi("r5", 0)
    a.movi("r6", 0)
    a.movi("r7", 0)
    a.movi("r8", 0)
    a.movi("r9", 224)
    vm.store_g(G_L1_0, "r9")
    lbl_sq_lp = vm.fresh("sq_lp")
    lbl_sq_z2 = vm.fresh("sq_z2")
    lbl_sq_hb = vm.fresh("sq_hb")
    lbl_sq_nosub = vm.fresh("sq_ns")
    vm.label(lbl_sq_lp)
    vm.load_g("r9", G_L1_0)
    a.movi("r10", 1)
    a.sub_borrow("r9", "r15", "r9", "r10", "r13")  # r9 = 223 down to 0
    vm.store_g(G_L1_0, "r9")
    a.movi("r11", 192)
    a.lt("r15", "r9", "r11")
    a.br_if("r15", lbl_sq_z2)
    # pair_idx = r9 - 192 in [0..31], shift = 2 * pair_idx
    a.sub_borrow("r11", "r15", "r9", "r11", "r13")
    a.shl("r11", "r11", "r10")                   # shift = 2 * pair_idx
    vm.load_g("r14", G_SUB_FLG)
    a.shr("r14", "r14", "r11")
    a.movi("r12", 3)
    a.bit_and("r14", "r14", "r12")                  # 2 incoming bits in r14
    vm.jmp(lbl_sq_hb)
    vm.label(lbl_sq_z2)
    a.movi("r14", 0)
    vm.label(lbl_sq_hb)
    # rem = (rem << 2) | r14
    a.movi("r11", 2)
    a.movi("r12", 62)
    a.shl("r4", "r4", "r11")
    a.shr("r15", "r3", "r12")
    a.bit_or("r4", "r4", "r15")
    a.shl("r3", "r3", "r11")
    a.shr("r15", "r2", "r12")
    a.bit_or("r3", "r3", "r15")
    a.shl("r2", "r2", "r11")
    a.shr("r15", "r1", "r12")
    a.bit_or("r2", "r2", "r15")
    a.shl("r1", "r1", "r11")
    a.shr("r15", "r0", "r12")
    a.bit_or("r1", "r1", "r15")
    a.shl("r0", "r0", "r11")
    a.bit_or("r0", "r0", "r14")
    # cand = (root << 2) | 1 (5 limbs -> G_L1_1..G_L1_5)
    a.shr("r14", "r8", "r12")                    # cand4
    vm.store_g(G_L1_5, "r14")
    a.shl("r14", "r8", "r11")
    a.shr("r15", "r7", "r12")
    a.bit_or("r14", "r14", "r15")
    vm.store_g(G_L1_4, "r14")
    a.shl("r14", "r7", "r11")
    a.shr("r15", "r6", "r12")
    a.bit_or("r14", "r14", "r15")
    vm.store_g(G_L1_3, "r14")
    a.shl("r14", "r6", "r11")
    a.shr("r15", "r5", "r12")
    a.bit_or("r14", "r14", "r15")
    vm.store_g(G_L1_2, "r14")
    a.shl("r14", "r5", "r11")
    a.bit_or("r14", "r14", "r10")                   # | 1
    vm.store_g(G_L1_1, "r14")
    # Shift root left by 1
    a.movi("r12", 63)
    a.shl("r8", "r8", "r10")
    a.shr("r15", "r7", "r12")
    a.bit_or("r8", "r8", "r15")
    a.shl("r7", "r7", "r10")
    a.shr("r15", "r6", "r12")
    a.bit_or("r7", "r7", "r15")
    a.shl("r6", "r6", "r10")
    a.shr("r15", "r5", "r12")
    a.bit_or("r6", "r6", "r15")
    a.shl("r5", "r5", "r10")
    # Trial rem - cand (keeping borrow strictly in r12 since load_g/store_g use r15!)
    vm.load_g("r11", G_L1_1)
    a.sub_borrow("r14", "r12", "r0", "r11", "r13")
    vm.store_g(G_L1_1, "r14")
    vm.load_g("r11", G_L1_2)
    a.sub_borrow("r14", "r12", "r1", "r11", "r12")
    vm.store_g(G_L1_2, "r14")
    vm.load_g("r11", G_L1_3)
    a.sub_borrow("r14", "r12", "r2", "r11", "r12")
    vm.store_g(G_L1_3, "r14")
    vm.load_g("r11", G_L1_4)
    a.sub_borrow("r14", "r12", "r3", "r11", "r12")
    vm.store_g(G_L1_4, "r14")
    vm.load_g("r11", G_L1_5)
    a.sub_borrow("r14", "r12", "r4", "r11", "r12")
    a.br_if("r12", lbl_sq_nosub)
    vm.load_g("r0", G_L1_1)
    vm.load_g("r1", G_L1_2)
    vm.load_g("r2", G_L1_3)
    vm.load_g("r3", G_L1_4)
    vm.mov("r4", "r14")
    a.bit_or("r5", "r5", "r10")
    vm.label(lbl_sq_nosub)
    a.br_if("r9", lbl_sq_lp)

    # Store DBall<4>(sign=0, rm=1, eb=EB_M192, m=root[0..3])
    vm.store_g(G_DIV_Q0, "r5")
    vm.store_g(G_DIV_Q1, "r6")
    vm.store_g(G_DIV_Q2, "r7")
    vm.store_g(G_DIV_Q3, "r8")
    a.movi("r1", 0)
    a.movi("r2", EB_M192)
    vm.emit_call("fn_pack_w0")
    vm.load_g("r0", G_SUB_DST)
    a.store_mem("r0", "r1")
    a.movi("r9", 1)
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.store_mem("r0", "r9")                      # rm = 1
    for gq in (G_DIV_Q0, G_DIV_Q1, G_DIV_Q2, G_DIV_Q3):
        a.add_carry("r0", "r15", "r0", "r9", "r13")
        vm.load_g("r2", gq)
        a.store_mem("r0", "r2")
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 14. `fn_dball_add_rad`: (r0=ball_addr, r1=add_rm, r2=add_eb) -> adds outward radius in place!
    # -----------------------------------------------------------------------
    vm.label("fn_dball_add_rad")
    vm.store_g(G_L0_0, "r0")
    vm.store_g(G_L0_1, "r1")
    vm.store_g(G_L0_2, "r2")
    a.load_mem("r1", "r0")
    vm.emit_call("fn_unpack_w0")                 # r2=sign, r3=eb_old
    vm.store_g(G_L0_3, "r2")
    vm.load_g("r0", G_L0_0)
    a.movi("r4", 1)
    a.add_carry("r0", "r15", "r0", "r4", "r13")
    a.load_mem("r1", "r0")                       # rm_old
    vm.mov("r2", "r3")                           # eb_old
    vm.load_g("r3", G_L0_1)
    vm.load_g("r4", G_L0_2)
    vm.emit_call("fn_rad_add")                   # r1=rm_new, r2=eb_new
    vm.store_g(G_L0_4, "r1")
    vm.load_g("r1", G_L0_3)                      # sign
    vm.emit_call("fn_pack_w0")                   # r1=w0_new
    vm.load_g("r0", G_L0_0)
    a.store_mem("r0", "r1")
    a.movi("r4", 1)
    a.add_carry("r0", "r15", "r0", "r4", "r13")
    vm.load_g("r2", G_L0_4)
    a.store_mem("r0", "r2")
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 15. `fn_ball_abs_ub`: (r0=ball_addr) -> (r1=rm, r2=eb) outward upper bound on |ball| = |c| + r!
    # -----------------------------------------------------------------------
    vm.label("fn_ball_abs_ub")
    vm.store_g(G_L0_0, "r0")
    a.load_mem("r1", "r0")
    vm.emit_call("fn_unpack_w0")                 # r3 = eb
    vm.store_g(G_L0_1, "r3")
    vm.load_g("r0", G_L0_0)
    a.movi("r9", 1)
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.load_mem("r4", "r0")                       # rm
    vm.store_g(G_L0_2, "r4")
    # Load m0..m3; convert 256-bit m * 2^-192 to outward (rm_c, eb_c)
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.load_mem("r4", "r0")                       # m0
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.load_mem("r5", "r0")                       # m1
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.load_mem("r6", "r0")                       # m2
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.load_mem("r7", "r0")                       # m3
    lbl_ub_hi = vm.fresh("ub_hi")
    lbl_ub_done = vm.fresh("ub_d")
    a.bit_or("r8", "r6", "r7")
    a.br_if("r8", lbl_ub_hi)
    # m2 == m3 == 0: pass (m0, m1, EB_M192) to fn_rad_norm_u128
    vm.mov("r1", "r4")
    vm.mov("r2", "r5")
    a.movi("r3", EB_M192)
    vm.emit_call("fn_rad_norm_u128")
    vm.jmp(lbl_ub_done)
    vm.label(lbl_ub_hi)
    # Fold sticky=(m0|m1 != 0) into (m2, m3) at EB_M192 + 128
    a.bit_or("r8", "r4", "r5")
    a.eq("r8", "r8", "r13")
    a.cmov("r8", "r8", "r13", "r9")
    a.add_carry("r1", "r10", "r6", "r8", "r13")
    a.add_carry("r2", "r15", "r7", "r13", "r10")
    a.br_if("r15", "__trap")
    a.movi("r3", EB_M192 + 128)
    vm.emit_call("fn_rad_norm_u128")
    vm.label(lbl_ub_done)
    # Add ball radius (G_L0_2, G_L0_1)
    vm.load_g("r3", G_L0_2)
    vm.load_g("r4", G_L0_1)
    a.movi("r15", 1)
    a.br_if("r15", "fn_rad_add")                 # tail-call!

    # -----------------------------------------------------------------------
    # 16. `fn_dball_atanh`: (r0=dst, r1=x_addr, r2=terms)  (|x| <= 1/3)
    #     Uses T_S0=x2, T_S1=pwr, T_S2=acc, T_S3=term; saves dst in G_L2_0, terms in G_L2_1
    # -----------------------------------------------------------------------
    vm.label("fn_dball_atanh")
    vm.store_g(G_L2_0, "r0")
    vm.store_g(G_L2_1, "r2")
    vm.store_g(G_L2_2, "r1")
    a.movi("r0", T_S1)
    vm.emit_call("fn_dball_copy")                # T_S1 = x
    a.movi("r0", T_S0)
    a.movi("r1", T_S1)
    a.movi("r2", T_S1)
    vm.emit_call("fn_dball_mul")                 # T_S0 = x^2
    a.movi("r0", T_S2)
    a.movi("r1", 0)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")            # T_S2 = 0
    a.movi("r4", 0)
    vm.store_g(G_L2_3, "r4")                     # k = 0
    lbl_ath_lp = vm.fresh("ath_lp")
    lbl_ath_dn = vm.fresh("ath_dn")
    vm.label(lbl_ath_lp)
    vm.load_g("r4", G_L2_3)
    vm.load_g("r5", G_L2_1)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ath_dn)
    # term = T_S1 / (2*k + 1)
    a.movi("r6", 1)
    a.shl("r7", "r4", "r6")
    a.add_carry("r2", "r15", "r7", "r6", "r13")  # 2k+1
    a.movi("r0", T_S3)
    a.movi("r1", T_S1)
    vm.emit_call("fn_dball_div_u64")
    # acc += term
    a.movi("r0", T_S2)
    a.movi("r1", T_S2)
    a.movi("r2", T_S3)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    # pwr *= x^2
    a.movi("r0", T_S1)
    a.movi("r1", T_S1)
    a.movi("r2", T_S0)
    vm.emit_call("fn_dball_mul")
    vm.load_g("r4", G_L2_3)
    a.movi("r6", 1)
    a.add_carry("r4", "r15", "r4", "r6", "r13")
    vm.store_g(G_L2_3, "r4")
    vm.jmp(lbl_ath_lp)
    vm.label(lbl_ath_dn)
    # Tail bound <= 2 * |T_S1| (since |x| <= 1/3 -> 1/(1-x^2) <= 9/8 < 2)
    a.movi("r0", T_S1)
    vm.emit_call("fn_ball_abs_ub")               # (r1=rm, r2=eb)
    a.movi("r4", 1)
    a.add_carry("r2", "r15", "r2", "r4", "r13")  # * 2
    a.movi("r0", T_S2)
    vm.emit_call("fn_dball_add_rad")
    vm.load_g("r0", G_L2_0)
    a.movi("r1", T_S2)
    a.movi("r15", 1)
    a.br_if("r15", "fn_dball_copy")              # tail-call!

    # -----------------------------------------------------------------------
    # 17. `fn_dball_atan`: (r0=dst, r1=x_addr, r2=terms)  (|x| <= 1/2)
    # -----------------------------------------------------------------------
    vm.label("fn_dball_atan")
    vm.store_g(G_L2_0, "r0")
    vm.store_g(G_L2_1, "r2")
    a.movi("r0", T_S1)
    vm.emit_call("fn_dball_copy")
    a.movi("r0", T_S0)
    a.movi("r1", T_S1)
    a.movi("r2", T_S1)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", T_S2)
    a.movi("r1", 0)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")
    a.movi("r4", 0)
    vm.store_g(G_L2_3, "r4")
    lbl_at_lp = vm.fresh("at_lp")
    lbl_at_dn = vm.fresh("at_dn")
    vm.label(lbl_at_lp)
    vm.load_g("r4", G_L2_3)
    vm.load_g("r5", G_L2_1)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_at_dn)
    a.movi("r6", 1)
    a.shl("r7", "r4", "r6")
    a.add_carry("r2", "r15", "r7", "r6", "r13")
    a.movi("r0", T_S3)
    a.movi("r1", T_S1)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", T_S2)
    a.movi("r1", T_S2)
    a.movi("r2", T_S3)
    vm.load_g("r4", G_L2_3)
    a.movi("r6", 1)
    a.bit_and("r3", "r4", "r6")                     # sub_flag = k & 1
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", T_S1)
    a.movi("r1", T_S1)
    a.movi("r2", T_S0)
    vm.emit_call("fn_dball_mul")
    vm.load_g("r4", G_L2_3)
    a.movi("r6", 1)
    a.add_carry("r4", "r15", "r4", "r6", "r13")
    vm.store_g(G_L2_3, "r4")
    vm.jmp(lbl_at_lp)
    vm.label(lbl_at_dn)
    # Alternating series tail <= |T_S1|
    a.movi("r0", T_S1)
    vm.emit_call("fn_ball_abs_ub")
    a.movi("r0", T_S2)
    vm.emit_call("fn_dball_add_rad")
    vm.load_g("r0", G_L2_0)
    a.movi("r1", T_S2)
    a.movi("r15", 1)
    a.br_if("r15", "fn_dball_copy")

    # -----------------------------------------------------------------------
    # 18. `fn_dball_exp_neg`: (r0=dst, r1=x_addr)  (0 <= x <= 128)
    #     Divides x by 256 (exact div_u64), 36-term alternating Taylor, squares 8 times!
    # -----------------------------------------------------------------------
    vm.label("fn_dball_exp_neg")
    vm.store_g(G_L2_0, "r0")
    a.movi("r0", T_S0)
    a.movi("r2", 256)
    vm.emit_call("fn_dball_div_u64")             # T_S0 = y = x / 256
    a.movi("r0", T_S1)
    a.movi("r1", 1)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")            # T_S1 = term = 1
    a.movi("r0", T_S2)
    a.movi("r1", T_S1)
    vm.emit_call("fn_dball_copy")                # T_S2 = acc = 1
    a.movi("r4", 1)
    vm.store_g(G_L2_3, "r4")                     # j = 1..35
    lbl_ex_lp = vm.fresh("ex_lp")
    lbl_ex_dn = vm.fresh("ex_dn")
    vm.label(lbl_ex_lp)
    vm.load_g("r4", G_L2_3)
    a.movi("r5", 36)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ex_dn)
    a.movi("r0", T_S1)
    a.movi("r1", T_S1)
    a.movi("r2", T_S0)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", T_S1)
    a.movi("r1", T_S1)
    vm.load_g("r2", G_L2_3)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", T_S2)
    a.movi("r1", T_S2)
    a.movi("r2", T_S1)
    vm.load_g("r4", G_L2_3)
    a.movi("r6", 1)
    a.bit_and("r3", "r4", "r6")                     # sub if j odd!
    vm.emit_call("fn_dball_add_sub")
    vm.load_g("r4", G_L2_3)
    a.movi("r6", 1)
    a.add_carry("r4", "r15", "r4", "r6", "r13")
    vm.store_g(G_L2_3, "r4")
    vm.jmp(lbl_ex_lp)
    vm.label(lbl_ex_dn)
    # Tail <= |T_S1| (since next term = T_S1 * y / 36 < T_S1)
    a.movi("r0", T_S1)
    vm.emit_call("fn_ball_abs_ub")
    a.movi("r0", T_S2)
    vm.emit_call("fn_dball_add_rad")
    # Square 8 times
    a.movi("r4", 8)
    vm.store_g(G_L2_3, "r4")
    lbl_ex_sq = vm.fresh("ex_sq")
    vm.label(lbl_ex_sq)
    a.movi("r0", T_S2)
    a.movi("r1", T_S2)
    a.movi("r2", T_S2)
    vm.emit_call("fn_dball_mul")
    vm.load_g("r4", G_L2_3)
    a.movi("r6", 1)
    a.sub_borrow("r4", "r15", "r4", "r6", "r13")
    vm.store_g(G_L2_3, "r4")
    a.br_if("r4", lbl_ex_sq)
    vm.load_g("r0", G_L2_0)
    a.movi("r1", T_S2)
    a.movi("r15", 1)
    a.br_if("r15", "fn_dball_copy")

    # -----------------------------------------------------------------------
    # 19. `fn_dball_cosh`: (r0=dst, r1=x_addr)  (|x| <= 2)
    # -----------------------------------------------------------------------
    vm.label("fn_dball_cosh")
    vm.store_g(G_L2_0, "r0")
    a.movi("r0", T_S0)
    vm.mov("r2", "r1")
    vm.emit_call("fn_dball_mul")                 # T_S0 = x^2
    a.movi("r0", T_S1)
    a.movi("r1", 1)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")            # T_S1 = term = 1
    a.movi("r0", T_S2)
    a.movi("r1", T_S1)
    vm.emit_call("fn_dball_copy")                # T_S2 = acc = 1
    a.movi("r4", 1)
    vm.store_g(G_L2_3, "r4")                     # j = 1..29
    lbl_ch_lp = vm.fresh("ch_lp")
    lbl_ch_dn = vm.fresh("ch_dn")
    vm.label(lbl_ch_lp)
    vm.load_g("r4", G_L2_3)
    a.movi("r5", 30)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ch_dn)
    a.movi("r0", T_S1)
    a.movi("r1", T_S1)
    a.movi("r2", T_S0)
    vm.emit_call("fn_dball_mul")
    vm.load_g("r4", G_L2_3)
    a.movi("r6", 1)
    a.shl("r7", "r4", "r6")                      # 2j
    a.sub_borrow("r8", "r15", "r7", "r6", "r13") # 2j-1
    a.mul_wide("r2", "r15", "r7", "r8")          # (2j-1)*(2j)
    a.movi("r0", T_S1)
    a.movi("r1", T_S1)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", T_S2)
    a.movi("r1", T_S2)
    a.movi("r2", T_S1)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    vm.load_g("r4", G_L2_3)
    a.movi("r6", 1)
    a.add_carry("r4", "r15", "r4", "r6", "r13")
    vm.store_g(G_L2_3, "r4")
    vm.jmp(lbl_ch_lp)
    vm.label(lbl_ch_dn)
    a.movi("r0", T_S1)
    vm.emit_call("fn_ball_abs_ub")
    a.movi("r4", 1)
    a.add_carry("r2", "r15", "r2", "r4", "r13")
    a.movi("r0", T_S2)
    vm.emit_call("fn_dball_add_rad")
    vm.load_g("r0", G_L2_0)
    a.movi("r1", T_S2)
    a.movi("r15", 1)
    a.br_if("r15", "fn_dball_copy")

    # -----------------------------------------------------------------------
    # 20. `fn_dball_strict_pos`: (r0=ball_addr) -> r1=1 if strictly > 0, r1=0 if strictly < 0, TRAPS if 0 in ball!
    # -----------------------------------------------------------------------
    vm.label("fn_dball_strict_pos")
    vm.store_g(G_L0_0, "r0")
    a.load_mem("r1", "r0")
    vm.emit_call("fn_unpack_w0")                 # r2=sign, r3=eb
    vm.store_g(G_L0_1, "r2")
    vm.load_g("r0", G_L0_0)
    a.movi("r9", 1)
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.load_mem("r1", "r0")                       # rm
    vm.mov("r2", "r3")                           # eb
    vm.emit_call("fn_rad_to_q192")               # (r4..r7) = rad_q192_ceil
    # Compare m[0..3] > rad_q192_ceil[0..3] (strictly >: m - rad > 0 with no borrow!)
    vm.load_g("r0", G_L0_0)
    a.movi("r9", 2)
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.movi("r9", 1)
    a.load_mem("r8", "r0")
    a.sub_borrow("r8", "r15", "r8", "r4", "r13")
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.load_mem("r10", "r0")
    # Save borrow cleanly in r12!
    vm.load_g("r0", G_L0_0)
    a.movi("r9", 2)
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.movi("r9", 1)
    a.load_mem("r8", "r0")
    a.sub_borrow("r8", "r12", "r8", "r4", "r13")
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.load_mem("r10", "r0")
    a.sub_borrow("r10", "r12", "r10", "r5", "r12")
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.load_mem("r11", "r0")
    a.sub_borrow("r11", "r12", "r11", "r6", "r12")
    a.add_carry("r0", "r15", "r0", "r9", "r13")
    a.load_mem("r14", "r0")
    a.sub_borrow("r14", "r12", "r14", "r7", "r12")
    a.br_if("r12", "__trap")                     # m < rad -> 0 inside ball!
    a.bit_or("r8", "r8", "r10")
    a.bit_or("r8", "r8", "r11")
    a.bit_or("r8", "r8", "r14")
    a.eq("r15", "r8", "r13")
    a.br_if("r15", "__trap")                     # m == rad -> 0 on boundary!
    # Return (sign == 0)
    vm.load_g("r2", G_L0_1)
    a.eq("r1", "r2", "r13")
    vm.emit_ret()

    # -----------------------------------------------------------------------
    # 21. `fn_dball_ln_u64`: (r0=dst, r1=p_u64) -> computes ln(p) from scratch via atanh!
    #     Requires B_LN2 already computed when p != 2; for p == 2 computes 2*atanh(1/3).
    # -----------------------------------------------------------------------
    vm.label("fn_dball_ln_u64")
    vm.store_g(G_L3_0, "r0")
    vm.store_g(G_L3_1, "r1")
    a.movi("r4", 2)
    lbl_ln_ge3 = vm.fresh("ln_ge3")
    a.eq("r15", "r1", "r4")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ln_ge3)
    # p == 2: 2 * atanh(1/3)
    a.movi("r0", T_S4)
    a.movi("r1", 1)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")
    a.movi("r0", T_S4)
    a.movi("r1", T_S4)
    a.movi("r2", 3)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", T_S5)
    a.movi("r1", T_S4)
    a.movi("r2", 62)
    vm.emit_call("fn_dball_atanh")
    vm.load_g("r0", G_L3_0)
    a.movi("r1", T_S5)
    a.movi("r2", T_S5)
    a.movi("r3", 0)
    a.movi("r15", 1)
    a.br_if("r15", "fn_dball_add_sub")           # tail-call!

    vm.label(lbl_ln_ge3)
    # k = 63 - clz(p); s = k if 2*p < 3*(1<<k) else k+1
    a.clz64("r4", "r1")
    a.movi("r5", 63)
    a.sub_borrow("r5", "r15", "r5", "r4", "r13") # k
    a.movi("r6", 1)
    a.shl("r7", "r6", "r5")                      # 1 << k
    a.movi("r8", 3)
    a.mul_wide("r8", "r15", "r8", "r7")          # 3 * (1 << k)
    a.shl("r9", "r1", "r6")                      # 2 * p
    a.lt("r10", "r9", "r8")                      # 2p < 3*2^k
    a.add_carry("r11", "r15", "r5", "r6", "r13") # k + 1
    a.cmov("r5", "r10", "r5", "r11")             # s
    vm.store_g(G_L3_2, "r5")                     # save s
    a.shl("r7", "r6", "r5")                      # p2 = 1 << s
    # x = (p - p2) / (p + p2)
    a.add_carry("r8", "r15", "r1", "r7", "r13")  # den = p + p2
    vm.store_g(G_L3_3, "r8")
    lbl_ln_neg = vm.fresh("ln_neg")
    lbl_ln_diff = vm.fresh("ln_diff")
    a.lt("r15", "r1", "r7")
    a.br_if("r15", lbl_ln_neg)
    a.sub_borrow("r1", "r15", "r1", "r7", "r13")
    a.movi("r2", 0)
    vm.jmp(lbl_ln_diff)
    vm.label(lbl_ln_neg)
    a.sub_borrow("r1", "r15", "r7", "r1", "r13")
    a.movi("r2", 1)
    vm.label(lbl_ln_diff)
    a.movi("r0", T_S4)
    vm.emit_call("fn_dball_from_i64")
    a.movi("r0", T_S4)
    a.movi("r1", T_S4)
    vm.load_g("r2", G_L3_3)
    vm.emit_call("fn_dball_div_u64")             # T_S4 = (p - p2) / (p + p2)
    a.movi("r0", T_S5)
    a.movi("r1", T_S4)
    a.movi("r2", 62)
    vm.emit_call("fn_dball_atanh")               # T_S5 = atanh(x)
    a.movi("r0", T_S5)
    a.movi("r1", T_S5)
    a.movi("r2", T_S5)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")             # T_S5 = 2*atanh(x)
    a.movi("r0", T_S4)
    vm.load_g("r1", G_L3_2)                      # s
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")
    a.movi("r0", T_S4)
    a.movi("r1", T_S4)
    a.movi("r2", B_LN2)
    vm.emit_call("fn_dball_mul")                 # T_S4 = s * ln(2)
    vm.load_g("r0", G_L3_0)
    a.movi("r1", T_S4)
    a.movi("r2", T_S5)
    a.movi("r3", 0)
    a.movi("r15", 1)
    a.br_if("r15", "fn_dball_add_sub")


def build_kernel_internal_weil_asm() -> S.SilVMAssembler:
    """Assemble the 100% self-contained `SilVM-0` `DBall<4>` Weil matrix + LDLT verifier program."""
    vm = SubVM()
    a = vm.a

    # -----------------------------------------------------------------------
    # ENTRY: Initialize invariant `r13 = 0` and call-stack pointer `mem[0] = 1`
    # -----------------------------------------------------------------------
    a.movi("r13", 0)
    a.movi("r0", MEM_SP)
    a.movi("r1", MEM_STACK_BASE)
    a.store_mem("r0", "r1")

    # 1. Validate input header: [MAGIC_WEIL_R3, N in {16, 32}, T_aut = 4, num_primes = 16, primes...]
    a.len_in("r0")
    a.movi("r1", 20)
    a.eq("r15", "r0", "r1")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", "__trap")

    # Check in[0] == MAGIC_WEIL_R3 (build 64-bit magic cleanly using shift + or since > 38 bits)
    a.movi("r0", 0)
    a.load_in("r1", "r0")
    a.movi("r2", MAGIC_WEIL_R3 >> 32)
    a.movi("r3", 32)
    a.shl("r2", "r2", "r3")
    a.movi("r3", MAGIC_WEIL_R3 & 0xFFFFFFFF)
    a.bit_or("r2", "r2", "r3")
    a.eq("r15", "r1", "r2")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", "__trap")

    # Read N = in[1], require N == 16 or N == 32; set M_ser = 210 (N=16) or 420 (N=32)
    a.movi("r0", 1)
    a.load_in("r1", "r0")
    vm.store_g(G_N, "r1")
    a.movi("r2", 16)
    a.movi("r3", 32)
    a.eq("r4", "r1", "r2")
    a.eq("r5", "r1", "r3")
    a.bit_or("r6", "r4", "r5")
    a.eq("r15", "r6", "r13")
    a.br_if("r15", "__trap")
    a.movi("r6", 210)
    a.movi("r7", 420)
    a.cmov("r6", "r4", "r6", "r7")
    vm.store_g(G_MSER, "r6")

    # Check T_aut = in[2] == 4 and num_primes = in[3] == 16
    a.movi("r0", 2)
    a.load_in("r1", "r0")
    a.movi("r2", 4)
    a.eq("r15", "r1", "r2")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", "__trap")
    a.movi("r0", 3)
    a.load_in("r1", "r0")
    a.movi("r2", 16)
    a.eq("r15", "r1", "r2")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", "__trap")

    # 2. Verify inside SilVM-0 that in[4..19] is the EXACT list of ALL primes in [2..55] by trial division!
    a.movi("r0", 2)                              # cand = 2
    a.movi("r1", 0)                              # matched_idx = 0
    lbl_pv_lp = vm.fresh("pv_lp")
    lbl_pv_dn = vm.fresh("pv_dn")
    lbl_pv_div = vm.fresh("pv_div")
    lbl_pv_comp = vm.fresh("pv_comp")
    lbl_pv_prime = vm.fresh("pv_prime")
    vm.label(lbl_pv_lp)
    a.movi("r2", 56)
    a.lt("r15", "r0", "r2")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_pv_dn)
    # Trial-divide cand (r0) by d = 2..cand-1 (tiny: cand <= 55!)
    a.movi("r3", 2)
    vm.label(lbl_pv_div)
    a.mul_wide("r4", "r15", "r3", "r3")          # d * d
    a.lt("r15", "r0", "r4")                      # cand < d*d -> PRIME!
    a.br_if("r15", lbl_pv_prime)
    # Check cand % d == 0 via repeated subtraction (cand <= 55 -> <= 27 steps!)
    vm.mov("r5", "r0")
    lbl_pv_mod = vm.fresh("pv_mod")
    vm.label(lbl_pv_mod)
    lbl_pv_mchk = vm.fresh("pv_mchk")
    a.lt("r15", "r5", "r3")
    a.br_if("r15", lbl_pv_mchk)
    a.sub_borrow("r5", "r15", "r5", "r3", "r13")
    vm.jmp(lbl_pv_mod)
    vm.label(lbl_pv_mchk)
    a.eq("r15", "r5", "r13")
    a.br_if("r15", lbl_pv_comp)                  # divisible -> composite!
    a.movi("r6", 1)
    a.add_carry("r3", "r15", "r3", "r6", "r13")
    vm.jmp(lbl_pv_div)

    vm.label(lbl_pv_prime)
    # Must match in[4 + matched_idx] (and matched_idx < 16)!
    a.movi("r6", 16)
    a.lt("r15", "r1", "r6")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", "__trap")
    a.movi("r6", 4)
    a.add_carry("r6", "r15", "r1", "r6", "r13")
    a.load_in("r7", "r6")
    a.eq("r15", "r0", "r7")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", "__trap")
    a.movi("r6", 1)
    a.add_carry("r1", "r15", "r1", "r6", "r13")

    vm.label(lbl_pv_comp)
    a.movi("r6", 1)
    a.add_carry("r0", "r15", "r0", "r6", "r13")
    vm.jmp(lbl_pv_lp)
    vm.label(lbl_pv_dn)
    a.movi("r6", 16)
    a.eq("r15", "r1", "r6")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", "__trap")

    # Initialize basic DBall<4> integer constants: 0, 1, 2, 4
    for addr, val in ((B_ZERO, 0), (B_ONE, 1), (B_TWO, 2), (B_FOUR, 4)):
        a.movi("r0", addr)
        a.movi("r1", val)
        a.movi("r2", 0)
        vm.emit_call("fn_dball_from_i64")

    # 3. Compute ln(2) and ln(p_i) for ALL 16 primes into OUT_LN_BASE[0..15]!
    a.movi("r0", B_LN2)
    a.movi("r1", 2)
    vm.emit_call("fn_dball_ln_u64")

    # Certify ln(55) > 4 (so NO prime > 53 has ln(p) < 4!)
    a.movi("r0", B_W_TMP0)
    a.movi("r1", 55)
    vm.emit_call("fn_dball_ln_u64")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_FOUR)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")             # ln(55) - 4
    a.movi("r0", B_W_TMP0)
    vm.emit_call("fn_dball_strict_pos")
    a.eq("r15", "r1", "r13")
    a.br_if("r15", "__trap")                     # MUST be strictly > 0!

    # Compute & store ln(p_0)..ln(p_15) into OUT_LN_BASE
    vm.store_g(G_PRIME_IDX, "r13")
    lbl_lnp_lp = vm.fresh("lnp_lp")
    lbl_lnp_dn = vm.fresh("lnp_dn")
    vm.label(lbl_lnp_lp)
    vm.load_g("r4", G_PRIME_IDX)
    a.movi("r5", 16)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_lnp_dn)
    a.movi("r5", 4)
    a.add_carry("r5", "r15", "r4", "r5", "r13")
    a.load_in("r1", "r5")                        # p_i
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r6", OUT_LN_BASE)
    a.add_carry("r0", "r15", "r0", "r6", "r13")
    vm.emit_call("fn_dball_ln_u64")
    vm.load_g("r4", G_PRIME_IDX)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_PRIME_IDX, "r4")
    vm.jmp(lbl_lnp_lp)
    vm.label(lbl_lnp_dn)

    # 4. Compute pi via Machin: pi = 16*atan(1/5) - 4*atan(1/239) -> B_PI (OUT_CONST_BASE[0])
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_ONE)
    a.movi("r2", 5)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", B_W_TMP1)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", 44)
    vm.emit_call("fn_dball_atan")
    a.movi("r0", B_W_TMP2)
    a.movi("r1", 16)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")
    a.movi("r0", B_W_TMP1)
    a.movi("r1", B_W_TMP1)
    a.movi("r2", B_W_TMP2)
    vm.emit_call("fn_dball_mul")                 # 16*atan(1/5)

    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_ONE)
    a.movi("r2", 239)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", B_W_TMP3)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", 18)
    vm.emit_call("fn_dball_atan")
    a.movi("r0", B_W_TMP3)
    a.movi("r1", B_W_TMP3)
    a.movi("r2", B_FOUR)
    vm.emit_call("fn_dball_mul")                 # 4*atan(1/239)

    a.movi("r0", B_PI)
    a.movi("r1", B_W_TMP1)
    a.movi("r2", B_W_TMP3)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")             # B_PI = 16*atan(1/5) - 4*atan(1/239)

    # 5. Compute gamma via self-computed Cauchy Bernoulli b_0..b_22 + Euler-Maclaurin at M=128, R=10 -> B_GAMMA
    # inv_fact[0] = 1, inv_fact[m] = inv_fact[m-1] / m (m = 1..23)
    a.movi("r0", INV_FACT_BASE)
    a.movi("r1", B_ONE)
    vm.emit_call("fn_dball_copy")
    a.movi("r4", 1)
    vm.store_g(G_LOOP_I, "r4")
    lbl_if_lp = vm.fresh("if_lp")
    lbl_if_dn = vm.fresh("if_dn")
    vm.label(lbl_if_lp)
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 24)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_if_dn)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r7", INV_FACT_BASE)
    a.add_carry("r0", "r15", "r0", "r7", "r13")  # dst = INV_FACT[m]
    a.sub_borrow("r1", "r15", "r0", "r6", "r13") # src = INV_FACT[m-1]
    vm.mov("r2", "r4")                           # d = m
    vm.emit_call("fn_dball_div_u64")
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_I, "r4")
    vm.jmp(lbl_if_lp)
    vm.label(lbl_if_dn)

    # bm[0] = 1, bm[m] = -sum_{j=1}^m inv_fact[j+1] * bm[m-j] (m = 1..22)
    a.movi("r0", BM_BASE)
    a.movi("r1", B_ONE)
    vm.emit_call("fn_dball_copy")
    a.movi("r4", 1)
    vm.store_g(G_LOOP_I, "r4")
    lbl_bm_o = vm.fresh("bm_o")
    lbl_bm_od = vm.fresh("bm_od")
    lbl_bm_i = vm.fresh("bm_i")
    lbl_bm_id = vm.fresh("bm_id")
    vm.label(lbl_bm_o)
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 23)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_bm_od)
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_ZERO)
    vm.emit_call("fn_dball_copy")                # s = 0
    a.movi("r5", 1)
    vm.store_g(G_LOOP_J, "r5")
    vm.label(lbl_bm_i)
    vm.load_g("r4", G_LOOP_I)
    vm.load_g("r5", G_LOOP_J)
    a.lt("r15", "r4", "r5")                      # m < j -> break
    a.br_if("r15", lbl_bm_id)
    # inv_fact[j+1] * bm[m-j]
    a.movi("r6", 1)
    a.add_carry("r7", "r15", "r5", "r6", "r13")  # j+1
    a.movi("r6", 6)
    a.mul_wide("r1", "r15", "r7", "r6")
    a.movi("r8", INV_FACT_BASE)
    a.add_carry("r1", "r15", "r1", "r8", "r13")
    a.sub_borrow("r7", "r15", "r4", "r5", "r13") # m-j
    a.mul_wide("r2", "r15", "r7", "r6")
    a.movi("r8", BM_BASE)
    a.add_carry("r2", "r15", "r2", "r8", "r13")
    a.movi("r0", B_W_TMP1)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP1)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    vm.load_g("r5", G_LOOP_J)
    a.movi("r6", 1)
    a.add_carry("r5", "r15", "r5", "r6", "r13")
    vm.store_g(G_LOOP_J, "r5")
    vm.jmp(lbl_bm_i)
    vm.label(lbl_bm_id)
    # bm[m] = 0 - s
    vm.load_g("r4", G_LOOP_I)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r8", BM_BASE)
    a.add_carry("r0", "r15", "r0", "r8", "r13")
    a.movi("r1", B_ZERO)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_I, "r4")
    vm.jmp(lbl_bm_o)
    vm.label(lbl_bm_od)

    # H_128 = sum_{n=1}^{128} 1/n -> B_GAMMA
    a.movi("r0", B_GAMMA)
    a.movi("r1", B_ZERO)
    vm.emit_call("fn_dball_copy")
    a.movi("r4", 1)
    vm.store_g(G_LOOP_I, "r4")
    lbl_h_lp = vm.fresh("h_lp")
    lbl_h_dn = vm.fresh("h_dn")
    vm.label(lbl_h_lp)
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 129)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_h_dn)
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_ONE)
    vm.mov("r2", "r4")
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", B_GAMMA)
    a.movi("r1", B_GAMMA)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_I, "r4")
    vm.jmp(lbl_h_lp)
    vm.label(lbl_h_dn)

    # B_GAMMA -= 7*ln(2) + 1/256
    a.movi("r0", B_W_TMP0)
    a.movi("r1", 7)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_LN2)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_GAMMA)
    a.movi("r1", B_GAMMA)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_ONE)
    a.movi("r2", 256)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", B_GAMMA)
    a.movi("r1", B_GAMMA)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")

    # Add sum_{r=1}^{10} (2r-1)! * bm[2r] / 128^{2r}
    a.movi("r4", 1)
    vm.store_g(G_FACT, "r4")                     # fact = 1
    vm.store_g(G_LOOP_I, "r4")                   # r = 1..10
    lbl_em_lp = vm.fresh("em_lp")
    lbl_em_dn = vm.fresh("em_dn")
    vm.label(lbl_em_lp)
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 11)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_em_dn)
    # If r > 1: fact *= (2r-2)*(2r-1)
    lbl_em_r1 = vm.fresh("em_r1")
    a.movi("r5", 1)
    a.eq("r15", "r4", "r5")
    a.br_if("r15", lbl_em_r1)
    a.shl("r6", "r4", "r5")                      # 2r
    a.sub_borrow("r7", "r15", "r6", "r5", "r13") # 2r-1
    a.sub_borrow("r8", "r15", "r7", "r5", "r13") # 2r-2
    a.mul_wide("r6", "r15", "r7", "r8")
    vm.load_g("r7", G_FACT)
    a.mul_wide("r7", "r15", "r7", "r6")
    vm.store_g(G_FACT, "r7")
    vm.label(lbl_em_r1)
    a.movi("r0", B_W_TMP0)
    vm.load_g("r1", G_FACT)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")
    # Load bm[2r]
    vm.load_g("r4", G_LOOP_I)
    a.movi("r6", 12)                             # 2 * 6
    a.mul_wide("r2", "r15", "r4", "r6")
    a.movi("r7", BM_BASE)
    a.add_carry("r2", "r15", "r2", "r7", "r13")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    vm.emit_call("fn_dball_mul")
    # Divide by 128^2 = 16384, r times
    vm.load_g("r4", G_LOOP_I)
    vm.store_g(G_LOOP_J, "r4")
    lbl_em_div = vm.fresh("em_div")
    vm.label(lbl_em_div)
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", 16384)
    vm.emit_call("fn_dball_div_u64")
    vm.load_g("r4", G_LOOP_J)
    a.movi("r5", 1)
    a.sub_borrow("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_J, "r4")
    a.br_if("r4", lbl_em_div)
    a.movi("r0", B_GAMMA)
    a.movi("r1", B_GAMMA)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_I, "r4")
    vm.jmp(lbl_em_lp)
    vm.label(lbl_em_dn)
    # Add Euler-Maclaurin remainder ball: |B_22|/(22*128^22) < 2^-140
    a.movi("r0", B_GAMMA)
    a.movi("r1", 1)
    a.movi("r2", E_BIAS - 140)
    vm.emit_call("fn_dball_add_rad")

    # 6. Compute c_arch = -(3*ln(2) + ln(pi) + pi/2 + gamma) -> B_C_ARCH (OUT_CONST_BASE[2])
    # ln(pi) = ln(2) + 2*atanh((pi - 2)/(pi + 2))
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_PI)
    a.movi("r2", B_TWO)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")             # pi - 2
    a.movi("r0", B_W_TMP1)
    a.movi("r1", B_PI)
    a.movi("r2", B_TWO)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")             # pi + 2
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP1)
    vm.emit_call("fn_dball_div")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", 62)
    vm.emit_call("fn_dball_atanh")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")             # 2*atanh(...)
    # + 4*ln(2) (= 3*ln(2) + ln(2))
    a.movi("r0", B_W_TMP1)
    a.movi("r1", B_FOUR)
    a.movi("r2", B_LN2)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP1)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")             # ln(8*pi)
    a.movi("r0", B_W_TMP1)
    a.movi("r1", B_PI)
    a.movi("r2", 2)
    vm.emit_call("fn_dball_div_u64")             # pi/2
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP1)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_GAMMA)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", B_C_ARCH)
    a.movi("r1", B_ZERO)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")

    # 7. Compute D = 4 / N, D2 = D / 2, cosh_d2_m1 = cosh(D2) - 1, I0 = int_0^D f0(v) dv -> B_I0
    a.movi("r0", B_D)
    a.movi("r1", B_FOUR)
    vm.load_g("r2", G_N)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", B_D2)
    a.movi("r1", B_D)
    a.movi("r2", 2)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", B_COSH_D2_M1)
    a.movi("r1", B_D2)
    vm.emit_call("fn_dball_cosh")
    a.movi("r0", B_COSH_D2_M1)
    a.movi("r1", B_COSH_D2_M1)
    a.movi("r2", B_ONE)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")

    # Self-computed Cauchy power series for f0(v) = 2*v*e^{-v/2}/(1 - e^{-2v}): g_c[0..43], e_c[0..43], f0_c[0..42]
    a.movi("r0", GC_BASE)
    a.movi("r1", B_ONE)
    vm.emit_call("fn_dball_copy")
    a.movi("r0", EC_BASE)
    a.movi("r1", B_ONE)
    vm.emit_call("fn_dball_copy")
    a.movi("r0", F0C_BASE)
    a.movi("r1", B_ONE)
    vm.emit_call("fn_dball_copy")
    a.movi("r0", B_W_TMP6)
    a.movi("r1", 2)
    a.movi("r2", 1)                              # -2
    vm.emit_call("fn_dball_from_i64")

    a.movi("r4", 1)
    vm.store_g(G_LOOP_I, "r4")
    lbl_ge_lp = vm.fresh("ge_lp")
    lbl_ge_dn = vm.fresh("ge_dn")
    vm.label(lbl_ge_lp)
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 44)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ge_dn)
    # g_c[j] = g_c[j-1] * (-2) / (j+1)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r7", GC_BASE)
    a.add_carry("r0", "r15", "r0", "r7", "r13")
    a.sub_borrow("r1", "r15", "r0", "r6", "r13")
    a.movi("r2", B_W_TMP6)
    vm.emit_call("fn_dball_mul")
    vm.load_g("r4", G_LOOP_I)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r7", GC_BASE)
    a.add_carry("r0", "r15", "r0", "r7", "r13")
    vm.mov("r1", "r0")
    a.movi("r5", 1)
    a.add_carry("r2", "r15", "r4", "r5", "r13")  # j+1
    vm.emit_call("fn_dball_div_u64")
    # e_c[j] = -(e_c[j-1] / 2) / j
    vm.load_g("r4", G_LOOP_I)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r7", EC_BASE)
    a.add_carry("r0", "r15", "r0", "r7", "r13")
    a.sub_borrow("r1", "r15", "r0", "r6", "r13")
    a.movi("r2", 2)
    vm.emit_call("fn_dball_div_u64")
    vm.load_g("r4", G_LOOP_I)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r7", EC_BASE)
    a.add_carry("r0", "r15", "r0", "r7", "r13")
    vm.mov("r1", "r0")
    vm.mov("r2", "r4")
    vm.emit_call("fn_dball_div_u64")
    vm.load_g("r4", G_LOOP_I)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r7", EC_BASE)
    a.add_carry("r0", "r15", "r0", "r7", "r13")
    a.movi("r1", B_ZERO)
    vm.mov("r2", "r0")
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_I, "r4")
    vm.jmp(lbl_ge_lp)
    vm.label(lbl_ge_dn)

    # f0_c[m] = e_c[m] - sum_{j=1}^m g_c[j] * f0_c[m-j] (m = 1..42)
    a.movi("r4", 1)
    vm.store_g(G_LOOP_I, "r4")
    lbl_f0_o = vm.fresh("f0_o")
    lbl_f0_od = vm.fresh("f0_od")
    lbl_f0_i = vm.fresh("f0_i")
    lbl_f0_id = vm.fresh("f0_id")
    vm.label(lbl_f0_o)
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 43)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_f0_od)
    a.movi("r6", 6)
    a.mul_wide("r1", "r15", "r4", "r6")
    a.movi("r7", EC_BASE)
    a.add_carry("r1", "r15", "r1", "r7", "r13")
    a.movi("r0", B_W_TMP0)
    vm.emit_call("fn_dball_copy")                # s = e_c[m]
    a.movi("r5", 1)
    vm.store_g(G_LOOP_J, "r5")
    vm.label(lbl_f0_i)
    vm.load_g("r4", G_LOOP_I)
    vm.load_g("r5", G_LOOP_J)
    a.lt("r15", "r4", "r5")
    a.br_if("r15", lbl_f0_id)
    a.movi("r6", 6)
    a.mul_wide("r1", "r15", "r5", "r6")
    a.movi("r7", GC_BASE)
    a.add_carry("r1", "r15", "r1", "r7", "r13")
    a.sub_borrow("r8", "r15", "r4", "r5", "r13")
    a.mul_wide("r2", "r15", "r8", "r6")
    a.movi("r7", F0C_BASE)
    a.add_carry("r2", "r15", "r2", "r7", "r13")
    a.movi("r0", B_W_TMP1)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP1)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")
    vm.load_g("r5", G_LOOP_J)
    a.movi("r6", 1)
    a.add_carry("r5", "r15", "r5", "r6", "r13")
    vm.store_g(G_LOOP_J, "r5")
    vm.jmp(lbl_f0_i)
    vm.label(lbl_f0_id)
    vm.load_g("r4", G_LOOP_I)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r7", F0C_BASE)
    a.add_carry("r0", "r15", "r0", "r7", "r13")
    a.movi("r1", B_W_TMP0)
    vm.emit_call("fn_dball_copy")
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_I, "r4")
    vm.jmp(lbl_f0_o)
    vm.label(lbl_f0_od)

    # I0 = sum_{m=0}^{42} f0_c[m] * D^{m+1} / (m+1) +/- 2^-150
    a.movi("r0", B_I0)
    a.movi("r1", B_ZERO)
    vm.emit_call("fn_dball_copy")
    a.movi("r0", B_W_TMP2)
    a.movi("r1", B_D)
    vm.emit_call("fn_dball_copy")                # dpow = D
    vm.store_g(G_LOOP_I, "r13")
    lbl_i0_lp = vm.fresh("i0_lp")
    lbl_i0_dn = vm.fresh("i0_dn")
    vm.label(lbl_i0_lp)
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 43)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_i0_dn)
    a.movi("r6", 6)
    a.mul_wide("r1", "r15", "r4", "r6")
    a.movi("r7", F0C_BASE)
    a.add_carry("r1", "r15", "r1", "r7", "r13")
    a.movi("r0", B_W_TMP0)
    a.movi("r2", B_W_TMP2)
    vm.emit_call("fn_dball_mul")
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 1)
    a.add_carry("r2", "r15", "r4", "r5", "r13")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", B_I0)
    a.movi("r1", B_I0)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", B_W_TMP2)
    a.movi("r1", B_W_TMP2)
    a.movi("r2", B_D)
    vm.emit_call("fn_dball_mul")
    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_I, "r4")
    vm.jmp(lbl_i0_lp)
    vm.label(lbl_i0_dn)
    # Tail bound < (4/43) * (1/12)^43 * (12/11) < 2^-150
    a.movi("r0", B_I0)
    a.movi("r1", 1)
    a.movi("r2", E_BIAS - 150)
    vm.emit_call("fn_dball_add_rad")

    # 8. Zero ARCH[0..N-1] and PSUM[0..N-1], then compute ARCH[0..N-1]
    vm.store_g(G_LOOP_K, "r13")
    lbl_z_lp = vm.fresh("z_lp")
    lbl_z_dn = vm.fresh("z_dn")
    vm.label(lbl_z_lp)
    vm.load_g("r4", G_LOOP_K)
    vm.load_g("r5", G_N)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_z_dn)
    a.movi("r6", 6)
    a.mul_wide("r7", "r15", "r4", "r6")
    a.movi("r8", ARCH_BASE)
    a.add_carry("r0", "r15", "r7", "r8", "r13")
    a.movi("r1", B_ZERO)
    vm.emit_call("fn_dball_copy")
    vm.load_g("r4", G_LOOP_K)
    a.movi("r6", 6)
    a.mul_wide("r7", "r15", "r4", "r6")
    a.movi("r8", PSUM_BASE)
    a.add_carry("r0", "r15", "r7", "r8", "r13")
    a.movi("r1", B_ZERO)
    vm.emit_call("fn_dball_copy")
    vm.load_g("r4", G_LOOP_K)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_K, "r4")
    vm.jmp(lbl_z_lp)
    vm.label(lbl_z_dn)

    # w0 = exp(-D/2), q_w0 = (1+w0)/(1-w0) -> ln(q_w0) via nearest 2^s + 2*atanh
    a.movi("r0", B_W0)
    a.movi("r1", B_D2)
    vm.emit_call("fn_dball_exp_neg")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_ONE)
    a.movi("r2", B_W0)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")             # 1 + w0
    a.movi("r0", B_W_TMP1)
    a.movi("r1", B_ONE)
    a.movi("r2", B_W0)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")             # 1 - w0
    a.movi("r0", B_W_TMP2)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP1)
    vm.emit_call("fn_dball_div")                 # q_w0
    # s_q from int part m3 of q_w0 (at B_W_TMP2 + 5)
    a.movi("r0", B_W_TMP2 + 5)
    a.load_mem("r1", "r0")
    a.clz64("r4", "r1")
    a.movi("r5", 63)
    a.sub_borrow("r5", "r15", "r5", "r4", "r13") # k_q
    a.movi("r6", 1)
    a.shl("r7", "r6", "r5")
    a.movi("r8", 3)
    a.mul_wide("r8", "r15", "r8", "r7")
    a.shl("r9", "r1", "r6")
    a.lt("r10", "r9", "r8")
    a.add_carry("r11", "r15", "r5", "r6", "r13")
    a.cmov("r5", "r10", "r5", "r11")             # s_q
    vm.store_g(G_MAIN_0, "r5")
    a.shl("r1", "r6", "r5")                      # 1 << s_q
    a.movi("r0", B_W_TMP3)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")            # p2_q
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_W_TMP2)
    a.movi("r2", B_W_TMP3)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")             # q_w0 - p2_q
    a.movi("r0", B_W_TMP5)
    a.movi("r1", B_W_TMP2)
    a.movi("r2", B_W_TMP3)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")             # q_w0 + p2_q
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_W_TMP4)
    a.movi("r2", B_W_TMP5)
    vm.emit_call("fn_dball_div")
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_W_TMP4)
    a.movi("r2", 62)
    vm.emit_call("fn_dball_atanh")
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_W_TMP4)
    a.movi("r2", B_W_TMP4)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")             # 2*atanh(...)
    a.movi("r0", B_W_TMP3)
    vm.load_g("r1", G_MAIN_0)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")
    a.movi("r0", B_W_TMP3)
    a.movi("r1", B_W_TMP3)
    a.movi("r2", B_LN2)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_W_TMP4)                       # B_W_TMP4 = ln(q_w0)
    a.movi("r1", B_W_TMP3)
    a.movi("r2", B_W_TMP4)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")

    # atan(w0) = pi/4 - atan((1-w0)/(1+w0)) -> B_W_TMP5
    a.movi("r0", B_W_TMP5)
    a.movi("r1", B_W_TMP1)                       # 1 - w0
    a.movi("r2", B_W_TMP0)                       # 1 + w0
    vm.emit_call("fn_dball_div")
    a.movi("r0", B_W_TMP5)
    a.movi("r1", B_W_TMP5)
    a.movi("r2", 32)
    vm.emit_call("fn_dball_atan")
    a.movi("r0", B_W_TMP3)
    a.movi("r1", B_PI)
    a.movi("r2", 4)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", B_W_TMP5)
    a.movi("r1", B_W_TMP3)
    a.movi("r2", B_W_TMP5)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")             # atan(w0)
    a.movi("r0", B_W_TMP5)
    a.movi("r1", B_W_TMP5)
    a.movi("r2", B_W_TMP5)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")             # 2*atan(w0)

    # ARCH[0] = c_arch * D + D * (ln_q + 2*atan(w0)) + I0
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_W_TMP4)
    a.movi("r2", B_W_TMP5)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_D)
    a.movi("r2", B_W_TMP4)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_W_TMP3)
    a.movi("r1", B_C_ARCH)
    a.movi("r2", B_D)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", ARCH_BASE)
    a.movi("r1", B_W_TMP3)
    a.movi("r2", B_W_TMP4)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", ARCH_BASE)
    a.movi("r1", ARCH_BASE)
    a.movi("r2", B_I0)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")

    # ARCH[1] = -I0 / 2
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_I0)
    a.movi("r2", 2)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", ARCH_BASE + 6)
    a.movi("r1", B_ZERO)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")

    # Geometric series for ARCH[1..N-1]: R1 = exp(-2*D), ed = w0 = exp(-D/2)
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_TWO)
    a.movi("r2", B_D)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_R1)
    a.movi("r1", B_W_TMP0)
    vm.emit_call("fn_dball_exp_neg")
    a.movi("r0", B_ED)
    a.movi("r1", B_W0)
    vm.emit_call("fn_dball_copy")

    vm.store_g(G_LOOP_N, "r13")                  # n = 0 .. M_ser-1
    lbl_as_o = vm.fresh("arch_o")
    lbl_as_od = vm.fresh("arch_od")
    lbl_as_k = vm.fresh("arch_k")
    lbl_as_kd = vm.fresh("arch_kd")
    vm.label(lbl_as_o)
    vm.load_g("r4", G_LOOP_N)
    vm.load_g("r5", G_MSER)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_as_od)
    # a_num = 4*n + 1, a2_num = a_num^2
    a.movi("r6", 2)
    a.shl("r7", "r4", "r6")
    a.movi("r6", 1)
    a.add_carry("r7", "r15", "r7", "r6", "r13")  # a_num
    vm.store_g(G_MAIN_0, "r7")
    a.mul_wide("r8", "r15", "r7", "r7")          # a2_num
    vm.store_g(G_MAIN_1, "r8")

    # k = 1 right term: 4 * ((a_num * D * ed)/2 - ed + ed^2) / a2_num
    a.movi("r0", B_W_TMP0)
    vm.load_g("r1", G_MAIN_0)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_D2)                           # a_num * (D/2) = alpha_n * D
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_ED)
    vm.emit_call("fn_dball_mul")                 # alpha_n * D * ed
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_ED)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")             # - ed
    a.movi("r0", B_W_TMP1)
    a.movi("r1", B_ED)
    a.movi("r2", B_ED)
    vm.emit_call("fn_dball_mul")                 # ed^2
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP1)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_FOUR)
    a.movi("r2", B_W_TMP0)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    vm.load_g("r2", G_MAIN_1)
    vm.emit_call("fn_dball_div_u64")
    a.movi("r0", ARCH_BASE + 6)
    a.movi("r1", ARCH_BASE + 6)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")

    # sq_over_a2 = 4 * (1 - ed)^2 / a2_num -> B_SQ_A2
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_ONE)
    a.movi("r2", B_ED)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP0)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_FOUR)
    a.movi("r2", B_W_TMP0)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_SQ_A2)
    a.movi("r1", B_W_TMP0)
    vm.load_g("r2", G_MAIN_1)
    vm.emit_call("fn_dball_div_u64")

    # pk = ed; for k = 2..N-1: arch[k] -= pk * sq_over_a2; pk *= ed
    a.movi("r0", B_PK)
    a.movi("r1", B_ED)
    vm.emit_call("fn_dball_copy")
    a.movi("r4", 2)
    vm.store_g(G_LOOP_K, "r4")
    vm.label(lbl_as_k)
    vm.load_g("r4", G_LOOP_K)
    vm.load_g("r5", G_N)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_as_kd)
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_PK)
    a.movi("r2", B_SQ_A2)
    vm.emit_call("fn_dball_mul")
    vm.load_g("r4", G_LOOP_K)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r7", ARCH_BASE)
    a.add_carry("r0", "r15", "r0", "r7", "r13")
    vm.mov("r1", "r0")
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", B_PK)
    a.movi("r1", B_PK)
    a.movi("r2", B_ED)
    vm.emit_call("fn_dball_mul")
    vm.load_g("r4", G_LOOP_K)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_K, "r4")
    vm.jmp(lbl_as_k)
    vm.label(lbl_as_kd)

    # ed *= R1
    a.movi("r0", B_ED)
    a.movi("r1", B_ED)
    a.movi("r2", B_R1)
    vm.emit_call("fn_dball_mul")
    vm.load_g("r4", G_LOOP_N)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_N, "r4")
    vm.jmp(lbl_as_o)
    vm.label(lbl_as_od)

    # Add rigorous tail bound 8 * |ed| to ARCH[1..N-1]
    a.movi("r0", B_ED)
    vm.emit_call("fn_ball_abs_ub")               # (r1=rm, r2=eb)
    a.movi("r4", 3)
    a.add_carry("r2", "r15", "r2", "r4", "r13")  # * 8
    vm.store_g(G_MAIN_5, "r1")
    vm.store_g(G_MAIN_6, "r2")
    a.movi("r4", 1)
    vm.store_g(G_LOOP_K, "r4")
    lbl_at_lp = vm.fresh("at_t_lp")
    lbl_at_dn = vm.fresh("at_t_dn")
    vm.label(lbl_at_lp)
    vm.load_g("r4", G_LOOP_K)
    vm.load_g("r5", G_N)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_at_dn)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r7", ARCH_BASE)
    a.add_carry("r0", "r15", "r0", "r7", "r13")
    vm.load_g("r1", G_MAIN_5)
    vm.load_g("r2", G_MAIN_6)
    vm.emit_call("fn_dball_add_rad")
    vm.load_g("r4", G_LOOP_K)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_K, "r4")
    vm.jmp(lbl_at_lp)
    vm.label(lbl_at_dn)

    # 9. Prime-power sum `PSUM[0..N-1]` using certified strict DBall<4> interval tests!
    vm.store_g(G_PRIME_IDX, "r13")
    lbl_ps_p = vm.fresh("ps_p")
    lbl_ps_pd = vm.fresh("ps_pd")
    lbl_ps_m = vm.fresh("ps_m")
    lbl_ps_md = vm.fresh("ps_md")
    vm.label(lbl_ps_p)
    vm.load_g("r4", G_PRIME_IDX)
    a.movi("r5", 16)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ps_pd)
    a.movi("r5", 4)
    a.add_carry("r5", "r15", "r4", "r5", "r13")
    a.load_in("r6", "r5")                        # p
    vm.store_g(G_CUR_P, "r6")
    vm.store_g(G_CUR_PM, "r6")                   # pm = p
    a.movi("r7", 1)
    vm.store_g(G_CUR_M, "r7")                    # m = 1

    vm.label(lbl_ps_m)
    # Compute u = m * ln(p) -> B_W_TMP0; check u vs 4 strictly!
    a.movi("r0", B_W_TMP1)
    vm.load_g("r1", G_CUR_M)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")
    vm.load_g("r4", G_PRIME_IDX)
    a.movi("r6", 6)
    a.mul_wide("r2", "r15", "r4", "r6")
    a.movi("r7", OUT_LN_BASE)
    a.add_carry("r2", "r15", "r2", "r7", "r13")  # &ln(p)
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP1)
    vm.emit_call("fn_dball_mul")                 # B_W_TMP0 = u = m * ln(p)
    # Test 4 - u: strictly > 0 => in range, strictly < 0 => break, straddle => TRAP!
    a.movi("r0", B_W_TMP2)
    a.movi("r1", B_FOUR)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", B_W_TMP2)
    vm.emit_call("fn_dball_strict_pos")          # r1 = 1 iff u < 4 strictly
    a.eq("r15", "r1", "r13")
    a.br_if("r15", lbl_ps_md)

    # wt = ln(p) / sqrt(pm) -> B_W_TMP3
    a.movi("r0", B_W_TMP2)
    vm.load_g("r1", G_CUR_PM)
    vm.emit_call("fn_dball_sqrt_u64")
    vm.load_g("r4", G_PRIME_IDX)
    a.movi("r6", 6)
    a.mul_wide("r1", "r15", "r4", "r6")
    a.movi("r7", OUT_LN_BASE)
    a.add_carry("r1", "r15", "r1", "r7", "r13")
    a.movi("r0", B_W_TMP3)
    a.movi("r2", B_W_TMP2)
    vm.emit_call("fn_dball_div")                 # B_W_TMP3 = wt

    # k = 0: test D - u strictly!
    a.movi("r0", B_W_TMP2)
    a.movi("r1", B_D)
    a.movi("r2", B_W_TMP0)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")             # D - u
    a.movi("r0", B_W_TMP2)
    vm.emit_call("fn_dball_strict_pos")
    lbl_ps_k0_skip = vm.fresh("ps_k0s")
    a.eq("r15", "r1", "r13")
    a.br_if("r15", lbl_ps_k0_skip)
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_W_TMP3)
    a.movi("r2", B_W_TMP2)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_W_TMP4)
    a.movi("r2", B_W_TMP4)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")             # 2 * wt * (D - u)
    a.movi("r0", PSUM_BASE)
    a.movi("r1", PSUM_BASE)
    a.movi("r2", B_W_TMP4)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    vm.label(lbl_ps_k0_skip)

    # k = 1..N-1: diff = u - k*D, dist = |diff| (strict sign!), if D - dist > 0: psum[k] += wt * (D - dist)
    a.movi("r4", 1)
    vm.store_g(G_LOOP_K, "r4")
    lbl_ps_k = vm.fresh("ps_k")
    lbl_ps_kd = vm.fresh("ps_kd")
    lbl_ps_knext = vm.fresh("ps_kn")
    vm.label(lbl_ps_k)
    vm.load_g("r4", G_LOOP_K)
    vm.load_g("r5", G_N)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ps_kd)
    a.movi("r0", B_W_TMP2)
    vm.mov("r1", "r4")
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")
    a.movi("r0", B_W_TMP2)
    a.movi("r1", B_W_TMP2)
    a.movi("r2", B_D)
    vm.emit_call("fn_dball_mul")                 # k * D
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP2)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")             # diff = u - k*D
    a.movi("r0", B_W_TMP4)
    vm.emit_call("fn_dball_strict_pos")          # r1 = 1 if diff > 0 else 0 (diff < 0); traps if 0 in diff!
    lbl_ps_dpos = vm.fresh("ps_dp")
    a.br_if("r1", lbl_ps_dpos)
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_ZERO)
    a.movi("r2", B_W_TMP4)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")             # dist = -diff
    vm.label(lbl_ps_dpos)
    # D - dist
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_D)
    a.movi("r2", B_W_TMP4)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")
    a.movi("r0", B_W_TMP4)
    vm.emit_call("fn_dball_strict_pos")
    a.eq("r15", "r1", "r13")
    a.br_if("r15", lbl_ps_knext)
    # 2 * wt * ((D - dist) / 2) = wt * (D - dist)!
    a.movi("r0", B_W_TMP4)
    a.movi("r1", B_W_TMP3)
    a.movi("r2", B_W_TMP4)
    vm.emit_call("fn_dball_mul")
    vm.load_g("r4", G_LOOP_K)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r7", PSUM_BASE)
    a.add_carry("r0", "r15", "r0", "r7", "r13")
    vm.mov("r1", "r0")
    a.movi("r2", B_W_TMP4)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")
    vm.label(lbl_ps_knext)
    vm.load_g("r4", G_LOOP_K)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_K, "r4")
    vm.jmp(lbl_ps_k)
    vm.label(lbl_ps_kd)

    # pm *= p, m += 1
    vm.load_g("r4", G_CUR_PM)
    vm.load_g("r5", G_CUR_P)
    a.mul_wide("r4", "r15", "r4", "r5")
    vm.store_g(G_CUR_PM, "r4")
    vm.load_g("r6", G_CUR_M)
    a.movi("r7", 1)
    a.add_carry("r6", "r15", "r6", "r7", "r13")
    vm.store_g(G_CUR_M, "r6")
    vm.jmp(lbl_ps_m)
    vm.label(lbl_ps_md)

    vm.load_g("r4", G_PRIME_IDX)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_PRIME_IDX, "r4")
    vm.jmp(lbl_ps_p)
    vm.label(lbl_ps_pd)

    # 10. Assemble Weil Toeplitz first row `OUT_W_BASE[0..N-1]` = pole[k] - p_sum[k] + arch[k]
    a.movi("r0", B_W_TMP7)
    a.movi("r1", 16)
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")            # 16
    vm.store_g(G_LOOP_K, "r13")
    lbl_w_lp = vm.fresh("w_lp")
    lbl_w_dn = vm.fresh("w_dn")
    vm.label(lbl_w_lp)
    vm.load_g("r4", G_LOOP_K)
    vm.load_g("r5", G_N)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_w_dn)
    a.movi("r0", B_W_TMP0)
    vm.mov("r1", "r4")
    a.movi("r2", 0)
    vm.emit_call("fn_dball_from_i64")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_D2)
    vm.emit_call("fn_dball_mul")                 # k * D/2
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    vm.emit_call("fn_dball_cosh")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_COSH_D2_M1)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP7)
    a.movi("r2", B_W_TMP0)
    vm.emit_call("fn_dball_mul")                 # pole[k]
    vm.load_g("r4", G_LOOP_K)
    a.movi("r6", 6)
    a.mul_wide("r7", "r15", "r4", "r6")
    a.movi("r8", PSUM_BASE)
    a.add_carry("r2", "r15", "r7", "r8", "r13")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")             # pole[k] - p_sum[k]
    vm.load_g("r4", G_LOOP_K)
    a.movi("r6", 6)
    a.mul_wide("r7", "r15", "r4", "r6")
    a.movi("r8", ARCH_BASE)
    a.add_carry("r2", "r15", "r7", "r8", "r13")
    a.movi("r8", OUT_W_BASE)
    a.add_carry("r0", "r15", "r7", "r8", "r13")
    a.movi("r1", B_W_TMP0)
    a.movi("r3", 0)
    vm.emit_call("fn_dball_add_sub")             # OUT_W_BASE[k] = pole - p_sum + arch
    vm.load_g("r4", G_LOOP_K)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_K, "r4")
    vm.jmp(lbl_w_lp)
    vm.label(lbl_w_dn)

    # 11. Exact Outward-Rounded `DBall<4>` Dense LDLT Positivity Verifier!
    #     For j = 0..N-1:
    #       D[j] = w[0] - sum_{k=0}^{j-1} L[j,k]^2 * D[k]
    #       REQUIRE strict_pos(D[j]) == 1 (else TRAP -> r0 = 0!)
    #       For i = j+1..N-1:
    #         S = w[i-j] - sum_{k=0}^{j-1} L[i,k] * L[j,k] * D[k]
    #         L[i,j] = S / D[j]
    #     L[i,k] address = L_MAT_BASE + ((i << 5) + k) * 6
    vm.store_g(G_LOOP_J, "r13")
    lbl_ld_j = vm.fresh("ld_j")
    lbl_ld_jd = vm.fresh("ld_jd")
    lbl_ld_dk = vm.fresh("ld_dk")
    lbl_ld_dkd = vm.fresh("ld_dkd")
    lbl_ld_i = vm.fresh("ld_i")
    lbl_ld_id = vm.fresh("ld_id")
    lbl_ld_ik = vm.fresh("ld_ik")
    lbl_ld_ikd = vm.fresh("ld_ikd")

    vm.label(lbl_ld_j)
    vm.load_g("r4", G_LOOP_J)
    vm.load_g("r5", G_N)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ld_jd)
    # s = w[0] -> B_W_TMP0
    a.movi("r0", B_W_TMP0)
    a.movi("r1", OUT_W_BASE)
    vm.emit_call("fn_dball_copy")
    vm.store_g(G_LOOP_K, "r13")
    vm.label(lbl_ld_dk)
    vm.load_g("r4", G_LOOP_K)
    vm.load_g("r5", G_LOOP_J)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ld_dkd)
    # &L[j, k] = L_MAT_BASE + ((j << 5) + k) * 6
    a.movi("r6", 5)
    a.shl("r7", "r5", "r6")
    a.add_carry("r7", "r15", "r7", "r4", "r13")
    a.movi("r6", 6)
    a.mul_wide("r1", "r15", "r7", "r6")
    a.movi("r8", L_MAT_BASE)
    a.add_carry("r1", "r15", "r1", "r8", "r13")
    vm.mov("r2", "r1")
    a.movi("r0", B_W_TMP1)
    vm.emit_call("fn_dball_mul")                 # L[j,k]^2
    vm.load_g("r4", G_LOOP_K)
    a.movi("r6", 6)
    a.mul_wide("r2", "r15", "r4", "r6")
    a.movi("r8", OUT_D_BASE)
    a.add_carry("r2", "r15", "r2", "r8", "r13")  # &D[k]
    a.movi("r0", B_W_TMP1)
    a.movi("r1", B_W_TMP1)
    vm.emit_call("fn_dball_mul")                 # L[j,k]^2 * D[k]
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP1)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")
    vm.load_g("r4", G_LOOP_K)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_K, "r4")
    vm.jmp(lbl_ld_dk)
    vm.label(lbl_ld_dkd)

    # Store D[j] -> OUT_D_BASE[j] AND certify strict_pos(D[j]) == 1!
    vm.load_g("r4", G_LOOP_J)
    a.movi("r6", 6)
    a.mul_wide("r0", "r15", "r4", "r6")
    a.movi("r8", OUT_D_BASE)
    a.add_carry("r0", "r15", "r0", "r8", "r13")
    vm.store_g(G_MAIN_2, "r0")                     # save &D[j]
    a.movi("r1", B_W_TMP0)
    vm.emit_call("fn_dball_copy")
    vm.load_g("r0", G_MAIN_2)
    vm.emit_call("fn_dball_strict_pos")
    a.eq("r15", "r1", "r13")
    a.br_if("r15", "__trap")                     # MUST BE STRICTLY > 0!

    # For i = j+1 .. N-1:
    vm.load_g("r4", G_LOOP_J)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_I, "r4")
    vm.label(lbl_ld_i)
    vm.load_g("r4", G_LOOP_I)
    vm.load_g("r5", G_N)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ld_id)
    # s2 = w[i - j] -> B_W_TMP0
    vm.load_g("r6", G_LOOP_J)
    a.sub_borrow("r7", "r15", "r4", "r6", "r13")
    a.movi("r8", 6)
    a.mul_wide("r1", "r15", "r7", "r8")
    a.movi("r8", OUT_W_BASE)
    a.add_carry("r1", "r15", "r1", "r8", "r13")
    a.movi("r0", B_W_TMP0)
    vm.emit_call("fn_dball_copy")
    vm.store_g(G_LOOP_K, "r13")
    vm.label(lbl_ld_ik)
    vm.load_g("r4", G_LOOP_K)
    vm.load_g("r5", G_LOOP_J)
    a.lt("r15", "r4", "r5")
    a.eq("r15", "r15", "r13")
    a.br_if("r15", lbl_ld_ikd)
    # &L[i, k] in r1, &L[j, k] in r2
    vm.load_g("r9", G_LOOP_I)
    a.movi("r6", 5)
    a.shl("r7", "r9", "r6")
    a.add_carry("r7", "r15", "r7", "r4", "r13")
    a.movi("r8", 6)
    a.mul_wide("r1", "r15", "r7", "r8")
    a.movi("r10", L_MAT_BASE)
    a.add_carry("r1", "r15", "r1", "r10", "r13")
    a.shl("r7", "r5", "r6")
    a.add_carry("r7", "r15", "r7", "r4", "r13")
    a.mul_wide("r2", "r15", "r7", "r8")
    a.add_carry("r2", "r15", "r2", "r10", "r13")
    a.movi("r0", B_W_TMP1)
    vm.emit_call("fn_dball_mul")                 # L[i,k] * L[j,k]
    vm.load_g("r4", G_LOOP_K)
    a.movi("r8", 6)
    a.mul_wide("r2", "r15", "r4", "r8")
    a.movi("r10", OUT_D_BASE)
    a.add_carry("r2", "r15", "r2", "r10", "r13")
    a.movi("r0", B_W_TMP1)
    a.movi("r1", B_W_TMP1)
    vm.emit_call("fn_dball_mul")
    a.movi("r0", B_W_TMP0)
    a.movi("r1", B_W_TMP0)
    a.movi("r2", B_W_TMP1)
    a.movi("r3", 1)
    vm.emit_call("fn_dball_add_sub")
    vm.load_g("r4", G_LOOP_K)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_K, "r4")
    vm.jmp(lbl_ld_ik)
    vm.label(lbl_ld_ikd)

    # L[i, j] = B_W_TMP0 / D[j]
    vm.load_g("r4", G_LOOP_I)
    vm.load_g("r5", G_LOOP_J)
    a.movi("r6", 5)
    a.shl("r7", "r4", "r6")
    a.add_carry("r7", "r15", "r7", "r5", "r13")
    a.movi("r8", 6)
    a.mul_wide("r0", "r15", "r7", "r8")
    a.movi("r10", L_MAT_BASE)
    a.add_carry("r0", "r15", "r0", "r10", "r13")
    a.movi("r1", B_W_TMP0)
    vm.load_g("r2", G_MAIN_2)                      # &D[j]
    vm.emit_call("fn_dball_div")

    vm.load_g("r4", G_LOOP_I)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_I, "r4")
    vm.jmp(lbl_ld_i)
    vm.label(lbl_ld_id)

    vm.load_g("r4", G_LOOP_J)
    a.movi("r5", 1)
    a.add_carry("r4", "r15", "r4", "r5", "r13")
    vm.store_g(G_LOOP_J, "r4")
    vm.jmp(lbl_ld_j)
    vm.label(lbl_ld_jd)

    # ALL N pivots certified strictly positive (`trap == 0`, `lower(D[j]) > 0`)!
    a.movi("r0", 1)
    a.halt()

    # Emit all DBall<4> subroutines + binary-search return dispatcher
    _emit_dball_subroutines(vm)
    vm.emit_return_dispatcher()
    return a


def make_pure_integer_input(n_dim: int) -> Tuple[int, ...]:
    """Return the ONLY input words passed to `SilVM-0` (20 pure small integers, ZERO precomputed floats/constants!)."""
    assert n_dim in (16, 32)
    return (MAGIC_WEIL_R3, n_dim, 4, len(PRIMES_LE_E4)) + PRIMES_LE_E4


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


def verify_opposite_ccx(slab_path: Path, timeout_s: int = 360) -> Dict[str, Any]:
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
    out_a, err_a = pa.communicate(timeout=timeout_s)
    out_b, err_b = pb.communicate(timeout=timeout_s)
    wall_ns = time.perf_counter_ns() - t0
    sa = out_a.strip()
    sb = out_b.strip()
    assert pa.returncode == 0 and pb.returncode == 0 and sa == sb and sa.startswith("OK "), (
        f"Dual-CCX verification failed for {slab_path}: "
        f"C99=({pa.returncode}, {sa!r}, {err_a!r}) Rust=({pb.returncode}, {sb!r}, {err_b!r})"
    )
    parts = sa.split()
    return {
        "r_n": parts[1],
        "units": int(parts[2]),
        "vm_steps": int(parts[3]),
        "nonce": nonce,
        "ccx_a": hex(ccx0),
        "ccx_b": hex(ccx1),
        "wall_ns": wall_ns,
        "parity_ok": True,
    }


def build_kernel_internal_weil_slab(
    n_dim: int,
    prog_words: Tuple[int, ...],
    gas_budget: int,
    out_path: Path,
) -> Dict[str, Any]:
    """Emit & dual-CCX verify a 100% kernel-internal `W_N > 0` Module-A `.slab`!"""
    in_words = make_pure_integer_input(n_dim)
    sb = B.SlabBuilder()
    prog_e = B.word_slice_lit(prog_words)
    in_e = B.word_slice_lit(in_words)
    st0 = B.mk_vm_state(
        B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(MEM_WORDS))
    )
    # Single closed-VM DAG node (`mfv == 0` -> memoized in BOTH C99 and Rust -> executes ONCE!)
    st_f = B.silvm_exec(prog_e, in_e, st0, B.w64_lit(gas_budget))
    claim_ty = B.prod(
        B.idf(B.w64(), B.vm_status(st_f), B.w64_lit(1)),
        B.idf(B.w64(), B.vm_reg(0, st_f), B.w64_lit(1)),
    )
    claim_pf = B.pair(claim_ty, B.refl_f(B.w64(), B.w64_lit(1)), B.refl_f(B.w64(), B.w64_lit(1)))
    sb.add_thm(claim_ty, claim_pf, name=f"thm_kernel_internal_weil_pos_z{n_dim}")
    built = sb.build()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(built.slab_bytes)

    ccx = verify_opposite_ccx(out_path)
    pp_js = subprocess.run([str(SIV3_PP_BIN), "--json", str(out_path)], capture_output=True, text=True, check=True).stdout
    slab_parsed = siv3_pp.load_slab_bytes(out_path.read_bytes())
    assert siv3_pp.format_json_report(slab_parsed) == pp_js, "siv3_pp parity mismatch on Weil slab!"
    pp_aud = json.loads(pp_js)
    return {
        "n_dim": n_dim,
        "t_aut": 4,
        "slab_path": str(out_path),
        "zone_a_len": built.zone_a_len,
        "prog_insn_count": len(prog_words),
        "input_words": list(in_words),
        "mem_words": MEM_WORDS,
        "gas_budget": gas_budget,
        "content_merkle_root": built.content_merkle_root.hex(),
        "item_cid": built.items[0].cid.hex(),
        "ccx_receipt": ccx,
        "siv3_pp_two_bucket_audit": pp_aud["slab_two_bucket_audit"],
    }


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    asm = build_kernel_internal_weil_asm()
    prog_words = tuple(asm.assemble())
    print(f"Assembled kernel-internal DBall<4> Weil SilVM-0 program: {len(prog_words)} instructions")

    rec16 = build_kernel_internal_weil_slab(
        16, prog_words, 250_000_000, OUT_DIR.joinpath("kernel_internal_weil_z16.slab")
    )
    print(
        f"CCX N=16 PASS: R_N={rec16['ccx_receipt']['r_n'][:16]}... "
        f"vm_steps={rec16['ccx_receipt']['vm_steps']} wall_ms={rec16['ccx_receipt']['wall_ns'] // 1_000_000}"
    )

    rec32 = build_kernel_internal_weil_slab(
        32, prog_words, 400_000_000, OUT_DIR.joinpath("kernel_internal_weil_z32.slab")
    )
    print(
        f"CCX N=32 PASS: R_N={rec32['ccx_receipt']['r_n'][:16]}... "
        f"vm_steps={rec32['ccx_receipt']['vm_steps']} wall_ms={rec32['ccx_receipt']['wall_ns'] // 1_000_000}"
    )

    summary = {
        "schema": "kernel_internal_weil_r3_receipt_v1",
        "scope_disclaimer": (
            "Finite-width Weil positivity (W_16 > 0, W_32 > 0) says NOTHING about Riemann zeta zeros. "
            "NO route to proving or disproving RH is claimed."
        ),
        "prog_insn_count": len(prog_words),
        "z16": rec16,
        "z32": rec32,
    }
    OUT_DIR.joinpath("kernel_internal_weil_receipt.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
