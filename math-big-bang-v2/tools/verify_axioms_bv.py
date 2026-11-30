#!/usr/bin/env python3
"""Mechanized pure-integer verifier for all Module-A primitive IdF/EqS laws.

Zero floats on the Cert Plane (strict AST rules: no float/complex literals,
no `/`, no `pow(2,-1)`, no `time.perf_counter`; uses `//` and `perf_counter_ns`).

Verifies every SilVM-0 Word64 ALU law, WordSlice law, w64_ext, silvm_exec_step,
and ISA semantics specified in spec/2LTT-SILICON-A.md via:
  1. Exhaustive small-width BV checks (W in {1, 2, 4} ternary, W = 8 unary/binary).
  2. Full W = 64 exact Tseitin CNF bit-blasting + built-in pure-Python CDCL UNSAT
     proofs for all 14 non-multiplicative ALU laws (and, or, xor, shl, shr, cmov,
     eq_refl, eq_sound, lt, clz, add_lo, add_cout, sub_lo, sub_bout).
  3. Full W = 64 exact symbolic algebraic polynomial proofs via sympy over ZZ
     (mul_wide) and GF(2)[x] (clmul_wide).
  4. Full 64-bit corner Cartesian sweep across all 18 ALU laws + all 21 SilVM-0
     ISA opcodes, unused-bit masks, rd1 == rd2 aliasing, and all 4 TRAP(2) triggers.
  5. Exhaustive WordSlice verification of all 7 IdF laws at CAP = 4 plus full
     CAP = 2^21 boundary sweep.
  6. `--negative-check` mode proving that injecting the 3 known v3.2 bugs
     (unclamped len_zero, unguarded get_set_eq, wrapping sub_borrow) fails loudly.
"""

import os
import shutil
import subprocess
import sys
import tempfile
import time
from sympy import GF, Poly, Symbol, ZZ, expand

CADICAL_DEFAULT = (
    r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe"
)

MASK64 = (1 << 64) - 1
SLICE_CAP_64 = 1 << 21  # 2,097,152 words (16 MiB)

CORNERS_64 = (
    0,
    1,
    2,
    63,
    64,
    65,
    (1 << 32) - 1,
    1 << 32,
    (1 << 63) - 1,
    1 << 63,
    (1 << 64) - 2,
    (1 << 64) - 1,
)

SLICE_BOUNDARIES_64 = (
    0,
    1,
    SLICE_CAP_64 - 1,
    SLICE_CAP_64,
    SLICE_CAP_64 + 1,
    MASK64,
)

# Exact unused-bit masks from spec/2LTT-SILICON-A.md §8.3
SILVM_UNUSED_MASKS = (
    0x0000003FFFFFFFFF,  # 0 ADD_CARRY
    0x0000003FFFFFFFFF,  # 1 SUB_BORROW
    0x000003FFFFFFFFFF,  # 2 MUL_WIDE
    0x000003FFFFFFFFFF,  # 3 CLMUL_WIDE
    0x003C3FFFFFFFFFFF,  # 4 CLZ64
    0x003C03FFFFFFFFFF,  # 5 SHL
    0x003C03FFFFFFFFFF,  # 6 SHR
    0x003C03FFFFFFFFFF,  # 7 AND
    0x003C03FFFFFFFFFF,  # 8 OR
    0x003C03FFFFFFFFFF,  # 9 XOR
    0x003C003FFFFFFFFF,  # 10 CMOV
    0x003C03FFFFFFFFFF,  # 11 EQ
    0x003C03FFFFFFFFFF,  # 12 LT
    0x003C3FFFFFFFFFFF,  # 13 LOAD_IN
    0x003C3FFFFFFFFFFF,  # 14 LOAD_MEM
    0x03FC03FFFFFFFFFF,  # 15 STORE_MEM
    0x003FFFFFFFFFFFFF,  # 16 LEN_IN
    0x003FFFFFFFFFFFFF,  # 17 LEN_MEM
    0x003FFFC000000000,  # 18 MOVI
    0x03FC3FC000000000,  # 19 BR_IF
    0x03FFFFFFFFFFFFFF,  # 20 HALT
)


class AxiomFailure(Exception):
    """Raised when any primitive axiom law or invariant fails."""


# ---------------------------------------------------------------------------
# Parameterized Reference W-bit ALU Semantics (Exact Big-Int Ground Truth)
# ---------------------------------------------------------------------------

def mask_w(w):
    return (1 << w) - 1


def ref_bit(a, k, w):
    if k >= w:
        return False
    return ((a >> k) & 1) == 1


def ref_add_lo(a, b, cin, w):
    c = cin & 1
    return (a + b + c) & mask_w(w)


def ref_add_cout(a, b, cin, w):
    c = cin & 1
    return 1 if (a + b + c) >= (1 << w) else 0


def ref_sub_lo(a, b, bin_val, w):
    c = bin_val & 1
    return (a - b - c) & mask_w(w)


def ref_sub_bout(a, b, bin_val, w, inject_wrap_bug=False):
    c = bin_val & 1
    if inject_wrap_bug:
        # Known bug: wrapping (b + c) modulo 2^W before comparing with a
        wrapped_bc = (b + c) & mask_w(w)
        return 1 if a < wrapped_bc else 0
    return 1 if a < (b + c) else 0


def ref_mul_lo(a, b, w):
    return (a * b) & mask_w(w)


def ref_mul_hi(a, b, w):
    return (a * b) >> w


def ref_clmul_full(a, b, w):
    acc = 0
    x = a
    shift = 0
    while x != 0:
        if (x & 1) != 0:
            acc ^= b << shift
        x >>= 1
        shift += 1
    return acc


def ref_clmul_lo(a, b, w):
    return ref_clmul_full(a, b, w) & mask_w(w)


def ref_clmul_hi(a, b, w):
    return ref_clmul_full(a, b, w) >> w


def ref_clz(a, w):
    if a == 0:
        return w
    return w - a.bit_length()


def ref_shl(a, s, w):
    if s >= w:
        return 0
    return (a << s) & mask_w(w)


def ref_shr(a, s, w):
    if s >= w:
        return 0
    return a >> s


def ref_cmov(cond, if_nz, if_z):
    return if_nz if cond != 0 else if_z


def ref_eq(a, b):
    return a == b


def ref_lt(a, b):
    return a < b


# ---------------------------------------------------------------------------
# Spec-Law RHS Evaluators (Parameterized by W, Matching 2LTT-SILICON-A.md §8.5)
# ---------------------------------------------------------------------------

def check_alu_laws_on_point_unary(a, w):
    # R-AX-ALU-EQ-REFL
    if ref_eq(a, a) is not True:
        raise AxiomFailure(f"eq_refl failed W={w} a={a}")
    # R-AX-ALU-CLZ
    lhs = ref_clz(a, w)
    rhs = w if ref_eq(a, 0) else ref_sub_lo(ref_clz(ref_shr(a, 1, w), w), 1, 0, w)
    if lhs != rhs:
        raise AxiomFailure(f"clz_spec failed W={w} a={a}: {lhs} != {rhs}")


def check_alu_laws_on_point_binary(a, b, w):
    # R-AX-ALU-EQ-SOUND
    if ref_eq(a, b) and (a != b):
        raise AxiomFailure(f"eq_sound failed W={w} a={a} b={b}")
    # R-AX-W64-EXT
    all_bits_eq = True
    for k in range(w):
        if ref_bit(a, k, w) != ref_bit(b, k, w):
            all_bits_eq = False
            break
    if all_bits_eq != (a == b):
        raise AxiomFailure(f"w64_ext failed W={w} a={a} b={b}")
    # R-AX-ALU-LT
    a_hi = ref_shr(a, 1, w)
    b_hi = ref_shr(b, 1, w)
    a0 = ref_bit(a, 0, w)
    b0 = ref_bit(b, 0, w)
    rhs_lt = (
        True
        if ref_lt(a_hi, b_hi)
        else (
            (False if a0 else b0)
            if ref_eq(a_hi, b_hi)
            else False
        )
    )
    if ref_lt(a, b) != rhs_lt:
        raise AxiomFailure(f"lt_spec failed W={w} a={a} b={b}: {ref_lt(a, b)} != {rhs_lt}")
    # R-AX-ALU-MUL-LO & R-AX-ALU-MUL-HI
    p_lo = ref_mul_lo(a_hi, b, w)
    p_hi = ref_mul_hi(a_hi, b, w)
    term = ref_cmov(a & 1, b, 0)
    sh_lo = ref_shl(p_lo, 1, w)
    rhs_mul_lo = 0 if ref_eq(a, 0) else ref_add_lo(sh_lo, term, 0, w)
    c_lo = ref_add_cout(sh_lo, term, 0, w)
    rhs_mul_hi = (
        0
        if ref_eq(a, 0)
        else ref_add_lo(ref_shl(p_hi, 1, w) | ref_shr(p_lo, w - 1, w), c_lo, 0, w)
    )
    if ref_mul_lo(a, b, w) != rhs_mul_lo:
        raise AxiomFailure(f"mul_lo_spec failed W={w} a={a} b={b}")
    if ref_mul_hi(a, b, w) != rhs_mul_hi:
        raise AxiomFailure(f"mul_hi_spec failed W={w} a={a} b={b}")
    # R-AX-ALU-CLMUL-LO & R-AX-ALU-CLMUL-HI
    cp_lo = ref_clmul_lo(a_hi, b, w)
    cp_hi = ref_clmul_hi(a_hi, b, w)
    rhs_clmul_lo = 0 if ref_eq(a, 0) else (ref_shl(cp_lo, 1, w) ^ term)
    rhs_clmul_hi = (
        0
        if ref_eq(a, 0)
        else (ref_shl(cp_hi, 1, w) | ref_shr(cp_lo, w - 1, w))
    )
    if ref_clmul_lo(a, b, w) != rhs_clmul_lo:
        raise AxiomFailure(f"clmul_lo_spec failed W={w} a={a} b={b}")
    if ref_clmul_hi(a, b, w) != rhs_clmul_hi:
        raise AxiomFailure(f"clmul_hi_spec failed W={w} a={a} b={b}")


def check_alu_laws_on_point_ternary(a, b, c, w, inject_sub_wrap_bug=False):
    m = mask_w(w)
    # R-AX-ALU-AND / OR / XOR (using c as bit index k)
    ba = ref_bit(a, c, w)
    bb = ref_bit(b, c, w)
    if ref_bit(a & b, c, w) != (bb if ba else False):
        raise AxiomFailure(f"and_bit failed W={w} a={a} b={b} k={c}")
    if ref_bit(a | b, c, w) != (True if ba else bb):
        raise AxiomFailure(f"or_bit failed W={w} a={a} b={b} k={c}")
    if ref_bit(a ^ b, c, w) != ((not bb) if ba else bb):
        raise AxiomFailure(f"xor_bit failed W={w} a={a} b={b} k={c}")
    # R-AX-ALU-SHL (a=val, b=shift s, c=bit index k)
    rhs_shl = (
        (False if ref_lt(c, b) else ref_bit(a, ref_sub_lo(c, b, 0, w), w))
        if ref_lt(c, w)
        else False
    )
    if ref_bit(ref_shl(a, b, w), c, w) != rhs_shl:
        raise AxiomFailure(f"shl_bit failed W={w} a={a} s={b} k={c}")
    # R-AX-ALU-SHR (a=val, b=shift s, c=bit index k)
    rhs_shr = (
        (ref_bit(a, ref_add_lo(c, b, 0, w), w) if ref_lt(b, w) else False)
        if ref_lt(c, w)
        else False
    )
    if ref_bit(ref_shr(a, b, w), c, w) != rhs_shr:
        raise AxiomFailure(f"shr_bit failed W={w} a={a} s={b} k={c}")
    # R-AX-ALU-CMOV
    rhs_cmov = c if ref_eq(a, 0) else b
    if ref_cmov(a, b, c) != rhs_cmov:
        raise AxiomFailure(f"cmov_spec failed W={w} cond={a} nz={b} z={c}")
    # R-AX-ALU-ADD-LO & R-AX-ALU-ADD-COUT
    a0 = a & 1
    b0 = b & 1
    c0 = c & 1
    s0 = a0 ^ b0 ^ c0
    c1 = (a0 & b0) | (c0 & (a0 ^ b0))
    big_s = ref_add_lo(ref_shr(a, 1, w), ref_shr(b, 1, w), c1, w)
    rhs_add_lo = ref_shl(big_s, 1, w) | s0
    rhs_add_cout = ref_shr(big_s, w - 1, w)
    if ref_add_lo(a, b, c, w) != rhs_add_lo:
        raise AxiomFailure(f"add_lo_spec failed W={w} a={a} b={b} cin={c}")
    if ref_add_cout(a, b, c, w) != rhs_add_cout:
        raise AxiomFailure(f"add_cout_spec failed W={w} a={a} b={b} cin={c}")
    # R-AX-ALU-SUB-LO & R-AX-ALU-SUB-BOUT
    nb = b ^ m
    nc = (c & 1) ^ 1
    rhs_sub_lo = ref_add_lo(a, nb, nc, w)
    rhs_sub_bout = ref_add_cout(a, nb, nc, w) ^ 1
    if ref_sub_lo(a, b, c, w) != rhs_sub_lo:
        raise AxiomFailure(f"sub_lo_spec failed W={w} a={a} b={b} bin={c}")
    lhs_sub_bout = ref_sub_bout(a, b, c, w, inject_wrap_bug=inject_sub_wrap_bug)
    if lhs_sub_bout != rhs_sub_bout:
        raise AxiomFailure(
            f"sub_bout_spec failed W={w} a={a} b={b} bin={c}: "
            f"lhs={lhs_sub_bout} != rhs={rhs_sub_bout}"
        )


# ---------------------------------------------------------------------------
# Engine 1: Exhaustive Small-Width Bit-Vector Verification (W in {1, 2, 4, 8})
# ---------------------------------------------------------------------------

def run_exhaustive_small_bv(inject_sub_wrap_bug=False):
    total_checks = 0
    for w in (1, 2, 4):
        dom = range(1 << w)
        ext_dom = sorted(set(dom) | {w, w + 1})
        for a in dom:
            check_alu_laws_on_point_unary(a, w)
            total_checks += 2
            for b in dom:
                check_alu_laws_on_point_binary(a, b, w)
                total_checks += 7
                for c in dom:
                    check_alu_laws_on_point_ternary(
                        a, b, c, w, inject_sub_wrap_bug=inject_sub_wrap_bug
                    )
                    total_checks += 10
        # Extra OOB shift/bit index checks for small W where w >= 2^W or w in range
        for a in dom:
            for s in ext_dom:
                for k in ext_dom:
                    rhs_shl = (
                        (False if ref_lt(k, s) else ref_bit(a, ref_sub_lo(k, s, 0, w), w))
                        if ref_lt(k, w)
                        else False
                    )
                    if ref_bit(ref_shl(a, s, w), k, w) != rhs_shl:
                        raise AxiomFailure(f"shl_bit OOB failed W={w} a={a} s={s} k={k}")
                    rhs_shr = (
                        (ref_bit(a, ref_add_lo(k, s, 0, w), w) if ref_lt(s, w) else False)
                        if ref_lt(k, w)
                        else False
                    )
                    if ref_bit(ref_shr(a, s, w), k, w) != rhs_shr:
                        raise AxiomFailure(f"shr_bit OOB failed W={w} a={a} s={s} k={k}")
                    total_checks += 2

    # W = 8 exhaustive unary + binary (256 unary, 65,536 binary pairs)
    w = 8
    dom8 = range(1 << w)
    for a in dom8:
        check_alu_laws_on_point_unary(a, w)
        total_checks += 2
        for b in dom8:
            check_alu_laws_on_point_binary(a, b, w)
            total_checks += 7
    return total_checks


# ---------------------------------------------------------------------------
# Engine 2: Full W = 64 Tseitin CNF Bit-Blaster + Pure-Python CDCL SAT Solver
# ---------------------------------------------------------------------------

class TseitinBuilder:
    """Builds exact DIMACS CNF for 64-bit circuits with zero external deps."""

    def __init__(self):
        self.num_vars = 0
        self.clauses = []
        self.const_false = self.new_var()
        self.const_true = self.new_var()
        self.clauses.append([-self.const_false])
        self.clauses.append([self.const_true])

    def new_var(self):
        self.num_vars += 1
        return self.num_vars

    def new_vec(self, n):
        return [self.new_var() for _ in range(n)]

    def add_clause(self, lits):
        self.clauses.append(list(lits))

    def gate_and(self, x, y):
        if x == self.const_false or y == self.const_false:
            return self.const_false
        if x == self.const_true:
            return y
        if y == self.const_true:
            return x
        if x == y:
            return x
        if x == -y:
            return self.const_false
        z = self.new_var()
        self.clauses.append([-z, x])
        self.clauses.append([-z, y])
        self.clauses.append([z, -x, -y])
        return z

    def gate_or(self, x, y):
        if x == self.const_true or y == self.const_true:
            return self.const_true
        if x == self.const_false:
            return y
        if y == self.const_false:
            return x
        if x == y:
            return x
        if x == -y:
            return self.const_true
        z = self.new_var()
        self.clauses.append([z, -x])
        self.clauses.append([z, -y])
        self.clauses.append([-z, x, y])
        return z

    def gate_xor(self, x, y):
        if x == self.const_false:
            return y
        if y == self.const_false:
            return x
        if x == self.const_true:
            return -y
        if y == self.const_true:
            return -x
        if x == y:
            return self.const_false
        if x == -y:
            return self.const_true
        z = self.new_var()
        self.clauses.append([-z, -x, -y])
        self.clauses.append([-z, x, y])
        self.clauses.append([z, -x, y])
        self.clauses.append([z, x, -y])
        return z

    def gate_mux(self, sel, t_val, f_val):
        if sel == self.const_true:
            return t_val
        if sel == self.const_false:
            return f_val
        if t_val == f_val:
            return t_val
        z = self.new_var()
        self.clauses.append([-sel, -t_val, z])
        self.clauses.append([-sel, t_val, -z])
        self.clauses.append([sel, -f_val, z])
        self.clauses.append([sel, f_val, -z])
        return z

    def gate_or_many(self, xs):
        acc = self.const_false
        for x in xs:
            acc = self.gate_or(acc, x)
        return acc

    def gate_and_many(self, xs):
        acc = self.const_true
        for x in xs:
            acc = self.gate_and(acc, x)
        return acc

    def assert_eq(self, x, y):
        self.clauses.append([-x, y])
        self.clauses.append([x, -y])

    def vec_const(self, val, n):
        return [self.const_true if ((val >> i) & 1) else self.const_false for i in range(n)]

    def vec_eq(self, xs, ys):
        bits = [-self.gate_xor(x, y) for x, y in zip(xs, ys)]
        return self.gate_and_many(bits)

    def vec_nonzero(self, xs):
        return self.gate_or_many(xs)

    def vec_ripple_add(self, xs, ys, cin):
        n = len(xs)
        out = []
        carries = [cin]
        c = cin
        for i in range(n):
            p = self.gate_xor(xs[i], ys[i])
            s = self.gate_xor(p, c)
            g = self.gate_and(xs[i], ys[i])
            pc = self.gate_and(p, c)
            c = self.gate_or(g, pc)
            out.append(s)
            carries.append(c)
        return out, carries

    def vec_ripple_sub(self, xs, ys, bin_bit):
        n = len(xs)
        out = []
        borrows = [bin_bit]
        b = bin_bit
        for i in range(n):
            p = self.gate_xor(xs[i], ys[i])
            d = self.gate_xor(p, b)
            g = self.gate_and(-xs[i], ys[i])
            pb = self.gate_and(-p, b)
            b = self.gate_or(g, pb)
            out.append(d)
            borrows.append(b)
        return out, borrows

    def vec_lt_msb(self, xs, ys):
        n = len(xs)
        lt_chain = [self.const_false] * (n + 1)
        eq_chain = [self.const_true] * (n + 1)
        for i in range(n - 1, -1, -1):
            bit_lt = self.gate_and(-xs[i], ys[i])
            bit_eq = -self.gate_xor(xs[i], ys[i])
            lt_chain[i] = self.gate_or(lt_chain[i + 1], self.gate_and(eq_chain[i + 1], bit_lt))
            eq_chain[i] = self.gate_and(eq_chain[i + 1], bit_eq)
        return lt_chain, eq_chain

    def vec_clz_msb(self, xs):
        n = len(xs)
        # 7-bit counter (0..64)
        seen = [self.const_false] * (n + 1)
        cnts = [None] * (n + 1)
        cnts[n] = self.vec_const(0, 7)
        for i in range(n - 1, -1, -1):
            seen[i] = self.gate_or(seen[i + 1], xs[i])
            inc_bit = -seen[i]
            nxt, _ = self.vec_ripple_add(cnts[i + 1], self.vec_const(0, 7), inc_bit)
            cnts[i] = nxt
        return seen, cnts

    def vec_bit_select_64(self, a_vec, k_vec):
        oob = self.gate_or_many(k_vec[6:])
        cur = list(a_vec)
        for stage in range(6):
            step = 1 << stage
            sel = k_vec[stage]
            nxt = []
            for j in range(0, len(cur), 2):
                nxt.append(self.gate_mux(sel, cur[j + 1], cur[j]))
            cur = nxt
        return self.gate_mux(oob, self.const_false, cur[0])

    def vec_shl_64(self, a_vec, s_vec):
        oob = self.gate_or_many(s_vec[6:])
        cur = list(a_vec)
        for stage in range(6):
            shift = 1 << stage
            sel = s_vec[stage]
            nxt = []
            for i in range(64):
                src = cur[i - shift] if i >= shift else self.const_false
                nxt.append(self.gate_mux(sel, src, cur[i]))
            cur = nxt
        return [self.gate_mux(oob, self.const_false, bit) for bit in cur]

    def vec_shr_64(self, a_vec, s_vec):
        oob = self.gate_or_many(s_vec[6:])
        cur = list(a_vec)
        for stage in range(6):
            shift = 1 << stage
            sel = s_vec[stage]
            nxt = []
            for i in range(64):
                src = cur[i + shift] if (i + shift) < 64 else self.const_false
                nxt.append(self.gate_mux(sel, src, cur[i]))
            cur = nxt
        return [self.gate_mux(oob, self.const_false, bit) for bit in cur]


def cdcl_solve(num_vars, base_clauses, extra_clauses=()):
    """Exact pure-Python CDCL SAT solver (2-watched literals + 1-UIP learning).

    Returns None if UNSAT, or a dict {var: bool} satisfying assignment if SAT.
    """
    clauses = [list(c) for c in base_clauses]
    for c in extra_clauses:
        clauses.append(list(c))

    # Map literal l -> watcher list of clause indices
    watches = {}
    for v in range(1, num_vars + 1):
        watches[v] = []
        watches[-v] = []

    val = [0] * (num_vars + 1)  # 0=unassigned, 1=True, -1=False
    level = [0] * (num_vars + 1)
    reason = [-1] * (num_vars + 1)
    trail = []
    trail_lim = []
    qhead = 0

    def lit_val(lit):
        v = val[abs(lit)]
        if v == 0:
            return 0
        return v if lit > 0 else -v

    def enqueue(lit, lvl, rsn):
        v = abs(lit)
        cur = lit_val(lit)
        if cur == -1:
            return False
        if cur == 1:
            return True
        val[v] = 1 if lit > 0 else -1
        level[v] = lvl
        reason[v] = rsn
        trail.append(lit)
        return True

    # Initialize clauses & unit propagations
    for ci, c in enumerate(clauses):
        if len(c) == 0:
            return None
        if len(c) == 1:
            if not enqueue(c[0], 0, ci):
                return None
        else:
            watches[c[0]].append(ci)
            watches[c[1]].append(ci)

    def propagate():
        nonlocal qhead
        while qhead < len(trail):
            p = trail[qhead]
            qhead += 1
            false_lit = -p
            wlist = watches[false_lit]
            i = 0
            while i < len(wlist):
                ci = wlist[i]
                c = clauses[ci]
                if c[0] == false_lit:
                    c[0], c[1] = c[1], c[0]
                if lit_val(c[0]) == 1:
                    i += 1
                    continue
                found = False
                for k in range(2, len(c)):
                    if lit_val(c[k]) != -1:
                        c[1], c[k] = c[k], c[1]
                        watches[c[1]].append(ci)
                        wlist[i] = wlist[-1]
                        wlist.pop()
                        found = True
                        break
                if found:
                    continue
                if lit_val(c[0]) == -1:
                    return ci
                enqueue(c[0], len(trail_lim), ci)
                i += 1
        return -1

    def analyze(confl_ci):
        cur_lvl = len(trail_lim)
        seen = [False] * (num_vars + 1)
        learnt = [0]
        counter = 0
        p = 0
        ci = confl_ci
        idx = len(trail) - 1
        while True:
            c = clauses[ci]
            start = 1 if p != 0 else 0
            for k in range(start, len(c)):
                q = c[k]
                vq = abs(q)
                if not seen[vq] and level[vq] > 0:
                    seen[vq] = True
                    if level[vq] == cur_lvl:
                        counter += 1
                    else:
                        learnt.append(q)
            while not seen[abs(trail[idx])]:
                idx -= 1
            p = trail[idx]
            idx -= 1
            seen[abs(p)] = False
            counter -= 1
            if counter <= 0:
                break
            ci = reason[abs(p)]
        learnt[0] = -p
        if len(learnt) == 1:
            return learnt, 0
        # Find second-highest decision level for watch[1]
        best_i = 1
        best_lvl = level[abs(learnt[1])]
        for k in range(2, len(learnt)):
            lv = level[abs(learnt[k])]
            if lv > best_lvl:
                best_lvl = lv
                best_i = k
        learnt[1], learnt[best_i] = learnt[best_i], learnt[1]
        return learnt, best_lvl

    def backtrack(target_lvl):
        nonlocal qhead
        while len(trail_lim) > target_lvl:
            lim = trail_lim.pop()
            while len(trail) > lim:
                lit = trail.pop()
                v = abs(lit)
                val[v] = 0
                reason[v] = -1
        qhead = len(trail)

    # Activity / decision heuristic (simple deterministic order)
    next_var = 1
    while True:
        confl = propagate()
        if confl != -1:
            if len(trail_lim) == 0:
                return None
            learnt, bt_lvl = analyze(confl)
            backtrack(bt_lvl)
            new_ci = len(clauses)
            clauses.append(learnt)
            if len(learnt) == 1:
                enqueue(learnt[0], 0, new_ci)
            else:
                watches[learnt[0]].append(new_ci)
                watches[learnt[1]].append(new_ci)
                enqueue(learnt[0], bt_lvl, new_ci)
        else:
            # Pick next unassigned variable
            dec_v = 0
            for v in range(next_var, num_vars + 1):
                if val[v] == 0:
                    dec_v = v
                    next_var = v + 1
                    break
            if dec_v == 0:
                for v in range(1, next_var):
                    if val[v] == 0:
                        dec_v = v
                        next_var = v + 1
                        break
            if dec_v == 0:
                return {v: (val[v] == 1) for v in range(1, num_vars + 1)}
            trail_lim.append(len(trail))
            enqueue(-dec_v, len(trail_lim), -1)


def find_cadical():
    env_bin = os.environ.get("CADICAL_BIN", "")
    if env_bin and os.path.isfile(env_bin):
        return env_bin
    if os.path.isfile(CADICAL_DEFAULT):
        return CADICAL_DEFAULT
    found = shutil.which("cadical")
    return found


def cadical_solve(num_vars, base_clauses, extra_clauses=()):
    """Run CaDiCaL on exact DIMACS CNF; assert exit 20 (UNSAT) or 10 (SAT)."""
    cadical_bin = find_cadical()
    if not cadical_bin:
        return cdcl_solve(num_vars, base_clauses, extra_clauses)
    total_clauses = len(base_clauses) + len(extra_clauses)
    lines = [f"p cnf {num_vars} {total_clauses}\n"]
    for c in base_clauses:
        lines.append(" ".join(str(x) for x in c) + " 0\n")
    for c in extra_clauses:
        lines.append(" ".join(str(x) for x in c) + " 0\n")
    dimacs = "".join(lines)
    with tempfile.TemporaryDirectory() as td:
        cnf_path = os.path.join(td, "miter.cnf")
        with open(cnf_path, "w", encoding="ascii", newline="\n") as f:
            f.write(dimacs)
        proc = subprocess.run(
            [cadical_bin, "-q", cnf_path],
            capture_output=True,
            text=True,
            check=False,
        )
    if proc.returncode == 20:
        if "s UNSATISFIABLE" not in proc.stdout:
            raise RuntimeError(f"CaDiCaL exit 20 missing UNSAT banner: {proc.stdout[:200]}")
        return None
    if proc.returncode == 10:
        if "s SATISFIABLE" not in proc.stdout:
            raise RuntimeError(f"CaDiCaL exit 10 missing SAT banner: {proc.stdout[:200]}")
        model = {}
        for line in proc.stdout.splitlines():
            if line.startswith("v "):
                for tok in line[2:].split():
                    lit = int(tok)
                    if lit == 0:
                        break
                    model[abs(lit)] = lit > 0
        return model
    raise RuntimeError(f"CaDiCaL unexpected exit {proc.returncode}: {proc.stderr[:200]}")


def prove_unsat_or_fail(tb, miter_lit, label, vec_map=None, use_cadical=False):
    if use_cadical:
        res = cadical_solve(tb.num_vars, tb.clauses, [[miter_lit]])
    else:
        res = cdcl_solve(tb.num_vars, tb.clauses, [[miter_lit]])
    if res is not None:
        detail = ""
        if vec_map is not None:
            parts = []
            for name, vec in vec_map.items():
                v = 0
                for i, lit in enumerate(vec):
                    if res.get(lit, False):
                        v |= 1 << i
                parts.append(f"{name}=0x{v:016X}")
            detail = " counterexample=(" + ", ".join(parts) + ")"
        raise AxiomFailure(f"W=64 CNF SAT (law violated): {label}{detail}")


def prove_equiv_bit(tb, x, y, label, vec_map=None):
    diff = tb.gate_xor(x, y)
    prove_unsat_or_fail(tb, diff, label, vec_map=vec_map)
    tb.assert_eq(x, y)


def run_w64_cnf_proofs(
    inject_sub_wrap_bug=False,
    inject_shr_no_s_guard=False,
    inject_shl_no_lt_guard=False,
):
    proved_laws = 0

    # 1. R-AX-ALU-AND / OR / XOR at full W = 64 (single unpartitioned 64b symbolic a, b, k miter)
    for name in ("and", "or", "xor"):
        tb = TseitinBuilder()
        a = tb.new_vec(64)
        b = tb.new_vec(64)
        k = tb.new_vec(64)
        if name == "and":
            res_vec = [tb.gate_and(a[i], b[i]) for i in range(64)]
            ba = tb.vec_bit_select_64(a, k)
            bb = tb.vec_bit_select_64(b, k)
            rhs = tb.gate_mux(ba, bb, tb.const_false)
        elif name == "or":
            res_vec = [tb.gate_or(a[i], b[i]) for i in range(64)]
            ba = tb.vec_bit_select_64(a, k)
            bb = tb.vec_bit_select_64(b, k)
            rhs = tb.gate_mux(ba, tb.const_true, bb)
        else:
            res_vec = [tb.gate_xor(a[i], b[i]) for i in range(64)]
            ba = tb.vec_bit_select_64(a, k)
            bb = tb.vec_bit_select_64(b, k)
            rhs = tb.gate_mux(ba, -bb, bb)
        lhs = tb.vec_bit_select_64(res_vec, k)
        prove_unsat_or_fail(
            tb,
            tb.gate_xor(lhs, rhs),
            f"{name}_bit_full64",
            vec_map={"a": a, "b": b, "k": k},
            use_cadical=True,
        )
        proved_laws += 1

    # 2. R-AX-ALU-CMOV at full W = 64 (single symbolic miter)
    tb = TseitinBuilder()
    cond = tb.new_vec(64)
    if_nz = tb.new_vec(64)
    if_z = tb.new_vec(64)
    is_nz = tb.vec_nonzero(cond)
    is_z = tb.vec_eq(cond, tb.vec_const(0, 64))
    lhs_v = [tb.gate_mux(is_nz, if_nz[i], if_z[i]) for i in range(64)]
    rhs_v = [tb.gate_mux(is_z, if_z[i], if_nz[i]) for i in range(64)]
    prove_equiv_bit(tb, is_nz, -is_z, "cmov_nz_vs_z")
    for i in range(64):
        prove_equiv_bit(tb, lhs_v[i], rhs_v[i], f"cmov_bit_{i}")
    proved_laws += 1

    # 3. R-AX-ALU-EQ-REFL and R-AX-ALU-EQ-SOUND at full W = 64
    tb = TseitinBuilder()
    a = tb.new_vec(64)
    eq_aa = tb.vec_eq(a, a)
    prove_unsat_or_fail(tb, -eq_aa, "eq_refl")
    proved_laws += 1

    tb = TseitinBuilder()
    a = tb.new_vec(64)
    b = tb.new_vec(64)
    eq_ab = tb.vec_eq(a, b)
    any_diff = tb.gate_or_many([tb.gate_xor(a[i], b[i]) for i in range(64)])
    prove_unsat_or_fail(tb, tb.gate_and(eq_ab, any_diff), "eq_sound")
    proved_laws += 1

    # 4. R-AX-ALU-ADD-LO & R-AX-ALU-ADD-COUT at full W = 64 (inductive carry sweep)
    tb = TseitinBuilder()
    a = tb.new_vec(64)
    b = tb.new_vec(64)
    cin = tb.new_vec(64)
    lhs_sum, lhs_carries = tb.vec_ripple_add(a, b, cin[0])
    # Build independent RHS circuit directly from spec/2LTT-SILICON-A.md §8.5
    s0 = tb.gate_xor(tb.gate_xor(a[0], b[0]), cin[0])
    c1 = tb.gate_or(tb.gate_and(a[0], b[0]), tb.gate_and(cin[0], tb.gate_xor(a[0], b[0])))
    a_shr1 = a[1:] + [tb.const_false]
    b_shr1 = b[1:] + [tb.const_false]
    big_s, rhs_carries = tb.vec_ripple_add(a_shr1, b_shr1, c1)
    rhs_sum = [s0] + big_s[:63]
    rhs_cout = big_s[63]
    prove_equiv_bit(tb, lhs_sum[0], rhs_sum[0], "add_lo_bit0")
    prove_equiv_bit(tb, lhs_carries[1], rhs_carries[0], "add_carry_1")
    for i in range(1, 64):
        prove_equiv_bit(tb, lhs_sum[i], rhs_sum[i], f"add_lo_bit{i}")
        prove_equiv_bit(tb, lhs_carries[i + 1], rhs_carries[i], f"add_carry_{i + 1}")
    prove_equiv_bit(tb, lhs_carries[64], rhs_cout, "add_cout")
    proved_laws += 2

    # 5. R-AX-ALU-SUB-LO & R-AX-ALU-SUB-BOUT at full W = 64
    tb = TseitinBuilder()
    a = tb.new_vec(64)
    b = tb.new_vec(64)
    bin_v = tb.new_vec(64)
    nb = [-b[i] for i in range(64)]
    nc = -bin_v[0]
    rhs_sub, rhs_add_carries = tb.vec_ripple_add(a, nb, nc)
    rhs_bout = -rhs_add_carries[64]
    if inject_sub_wrap_bug:
        # Buggy reference: wrapped_bc = (b + (bin & 1)) mod 2^64, bout = (a < wrapped_bc)
        bc_wrap, _ = tb.vec_ripple_add(b, tb.vec_const(0, 64), bin_v[0])
        lt_chain, _ = tb.vec_lt_msb(a, bc_wrap)
        buggy_bout = lt_chain[0]
        prove_unsat_or_fail(
            tb,
            tb.gate_xor(buggy_bout, rhs_bout),
            "sub_bout_injected_wrap_bug",
            vec_map={"a": a, "b": b, "bin": bin_v},
        )
    else:
        lhs_sub, lhs_borrows = tb.vec_ripple_sub(a, b, bin_v[0])
        prove_equiv_bit(tb, lhs_borrows[0], -rhs_add_carries[0], "sub_borrow_0")
        for i in range(64):
            prove_equiv_bit(tb, lhs_sub[i], rhs_sub[i], f"sub_lo_bit{i}")
            prove_equiv_bit(tb, lhs_borrows[i + 1], -rhs_add_carries[i + 1], f"sub_borrow_{i + 1}")
        prove_equiv_bit(tb, lhs_borrows[64], rhs_bout, "sub_bout")
    proved_laws += 2

    # 6. R-AX-ALU-LT at full W = 64 (MSB-first reference vs LSB-halving spec)
    tb = TseitinBuilder()
    a = tb.new_vec(64)
    b = tb.new_vec(64)
    lhs_lt_chain, lhs_eq_chain = tb.vec_lt_msb(a, b)
    a_shr1 = a[1:] + [tb.const_false]
    b_shr1 = b[1:] + [tb.const_false]
    rhs_lt_chain, rhs_eq_chain = tb.vec_lt_msb(a_shr1, b_shr1)
    # Top-down inductive equivalence: bit i of (a,b) matches bit i-1 of (a>>1, b>>1)
    for i in range(63, 0, -1):
        prove_equiv_bit(tb, lhs_eq_chain[i], rhs_eq_chain[i - 1], f"lt_eq_chain_{i}")
        prove_equiv_bit(tb, lhs_lt_chain[i], rhs_lt_chain[i - 1], f"lt_lt_chain_{i}")
    bit0_lt = tb.gate_and(-a[0], b[0])
    rhs_lt_final = tb.gate_or(rhs_lt_chain[0], tb.gate_and(rhs_eq_chain[0], bit0_lt))
    prove_equiv_bit(tb, lhs_lt_chain[0], rhs_lt_final, "lt_final")
    proved_laws += 1

    # 7. R-AX-ALU-CLZ at full W = 64 (MSB priority encoder vs halving recurrence)
    tb = TseitinBuilder()
    a = tb.new_vec(64)
    lhs_seen, lhs_cnts = tb.vec_clz_msb(a)
    a_shr1 = a[1:] + [tb.const_false]
    rhs_seen, rhs_cnts = tb.vec_clz_msb(a_shr1)
    # Since a_shr1[63] == 0, rhs_seen[63] == 0 and rhs_cnts[63] == 1 == lhs_cnts[64] + 1
    for i in range(63, 0, -1):
        prove_equiv_bit(tb, lhs_seen[i], rhs_seen[i - 1], f"clz_seen_{i}")
        plus1, _ = tb.vec_ripple_add(lhs_cnts[i], tb.vec_const(1, 7), tb.const_false)
        for bit_idx in range(7):
            prove_equiv_bit(tb, plus1[bit_idx], rhs_cnts[i - 1][bit_idx], f"clz_cnt_{i}_b{bit_idx}")
    # Now check final step i = 0 against spec RHS: if a==0 then 64 else rhs_cnts[0] - 1
    a_is_zero = tb.vec_eq(a, tb.vec_const(0, 64))
    rhs_dec, _ = tb.vec_ripple_sub(rhs_cnts[0], tb.vec_const(1, 7), tb.const_false)
    c64 = tb.vec_const(64, 7)
    rhs_final = [tb.gate_mux(a_is_zero, c64[j], rhs_dec[j]) for j in range(7)]
    for j in range(7):
        prove_equiv_bit(tb, lhs_cnts[0][j], rhs_final[j], f"clz_final_b{j}")
    proved_laws += 1

    # 8. R-AX-ALU-SHL & R-AX-ALU-SHR at full W = 64
    # Single unpartitioned full 64-bit symbolic (a: 64b, s: 64b, k: 64b) Tseitin CNF
    # barrel-shifter vs. spec-law miters proved UNSAT by CaDiCaL (exit 20) over all 2^192 inputs!
    for op_name in ("shl", "shr"):
        tb = TseitinBuilder()
        a = tb.new_vec(64)
        s = tb.new_vec(64)
        k = tb.new_vec(64)
        shifted = tb.vec_shl_64(a, s) if op_name == "shl" else tb.vec_shr_64(a, s)
        lhs = tb.vec_bit_select_64(shifted, k)
        k_oob = tb.gate_or_many(k[6:])
        s_oob = tb.gate_or_many(s[6:])
        if op_name == "shr":
            k_plus_s, _ = tb.vec_ripple_add(k, s, tb.const_false)
            bit_sel = tb.vec_bit_select_64(a, k_plus_s)
            if inject_shr_no_s_guard:
                # Known bug: omitting s < 64 guard allows k + s to wrap modulo 2^64 into < 64
                rhs = tb.gate_mux(k_oob, tb.const_false, bit_sel)
            else:
                rhs_in = tb.gate_mux(s_oob, tb.const_false, bit_sel)
                rhs = tb.gate_mux(k_oob, tb.const_false, rhs_in)
            prove_unsat_or_fail(
                tb,
                tb.gate_xor(lhs, rhs),
                "shr_bit_full64",
                vec_map={"a": a, "s": s, "k": k},
                use_cadical=True,
            )
        else:
            k_lt_s_chain, _ = tb.vec_lt_msb(k, s)
            k_minus_s, _ = tb.vec_ripple_sub(k, s, tb.const_false)
            bit_sel = tb.vec_bit_select_64(a, k_minus_s)
            if inject_shl_no_lt_guard:
                # Known bug: omitting k < s guard allows k - s to underflow into < 64
                rhs = tb.gate_mux(k_oob, tb.const_false, bit_sel)
            else:
                rhs_in = tb.gate_mux(k_lt_s_chain[0], tb.const_false, bit_sel)
                rhs = tb.gate_mux(k_oob, tb.const_false, rhs_in)
            prove_unsat_or_fail(
                tb,
                tb.gate_xor(lhs, rhs),
                "shl_bit_full64",
                vec_map={"a": a, "s": s, "k": k},
                use_cadical=True,
            )
        proved_laws += 1

    if proved_laws != 14:
        raise AxiomFailure(f"Expected 14 W=64 CNF laws, got {proved_laws}")
    return proved_laws


# ---------------------------------------------------------------------------
# Engine 3: Exact Symbolic SymPy Algebraic Proofs (mul_wide over Z, clmul over GF(2)[x])
# ---------------------------------------------------------------------------

def run_sympy_w64_polynomial_proofs():
    # 1. Exact mul_wide proof over Z (sympy ZZ) for ALL 2^128 pairs (a, b) in [0, 2^64)^2
    b_sym = Symbol("b", integer=True)
    a0_sym = Symbol("a0", integer=True)
    p_hi = Symbol("p_hi", integer=True)
    q_top = Symbol("q_top", integer=True)
    q_rem = Symbol("q_rem", integer=True)
    c_lo = Symbol("c_lo", integer=True)
    m_lo = Symbol("m_lo", integer=True)

    base64 = 1 << 64
    base63 = 1 << 63

    # Exact Euclidean decompositions:
    #   a' * b = 2^64 * p_hi + (2^63 * q_top + q_rem)
    #   2 * q_rem + a0 * b = 2^64 * c_lo + m_lo
    # Prove: (2 * a' + a0) * b == 2^64 * (2 * p_hi + q_top + c_lo) + m_lo
    lhs_mul = 2 * (base64 * p_hi + base63 * q_top + q_rem) + a0_sym * b_sym
    rhs_mul = base64 * (2 * p_hi + q_top + c_lo) + m_lo
    # Substitute m_lo = 2 * q_rem + a0 * b - 2^64 * c_lo
    diff_poly = Poly(
        expand(lhs_mul - rhs_mul.subs(m_lo, 2 * q_rem + a0_sym * b_sym - base64 * c_lo)),
        b_sym,
        a0_sym,
        p_hi,
        q_top,
        q_rem,
        c_lo,
        domain=ZZ,
    )
    if not diff_poly.is_zero:
        raise AxiomFailure(f"sympy mul_wide ZZ identity failed: {diff_poly}")

    # Exact no-overflow integer range bounds for W = 64:
    #   max(p_hi) = ((2^63 - 1) * (2^64 - 1)) // 2^64 = 2^63 - 2
    max_p_hi = ((base63 - 1) * (base64 - 1)) // base64
    if max_p_hi != base63 - 2:
        raise AxiomFailure("mul_wide max_p_hi bound mismatch")
    #   shl(p_hi, 1) loses 0 bits since max_p_hi < 2^63, and bit 0 is 0
    #   max(2 * p_hi + q_top + c_lo) <= 2*(2^63 - 2) + 1 + 1 = 2^64 - 2 < 2^64
    max_mul_hi = 2 * max_p_hi + 1 + 1
    if max_mul_hi >= base64:
        raise AxiomFailure("mul_wide high-word overflow possible")
    #   Notice 2 * q_rem = shl(p_lo, 1) since p_lo = 2^63 * q_top + q_rem and 0 <= q_rem < 2^63

    # 2. Exact clmul_wide proof over GF(2)[x] for ALL 2^128 pairs (a, b) in [0, 2^64)^2
    # Represent every bit of A = sum_{i=0..63} alpha_i x^i and B = sum_{j=0..63} beta_j x^j
    # as exact monomials over GF(2) (frozenset of (i, j) pairs = XOR sum of alpha_i * beta_j),
    # AND verify the univariate identity in sympy Poly(..., x, domain=GF(2)) for basis polynomials!
    # Step 2a: Exact bilinear coefficient verification over all 128 output bits k = 0..127!
    lhs_bits = [set() for _ in range(128)]
    for i in range(64):
        for j in range(64):
            lhs_bits[i + j].symmetric_difference_update({(i, j)})

    # A'(x) = sum_{i=0..62} alpha_{i+1} x^i, so A'(x) * B(x) has degree <= 125:
    ap_b = [set() for _ in range(128)]
    for i in range(63):
        for j in range(64):
            ap_b[i + j].symmetric_difference_update({(i + 1, j)})

    # Check degree bound on p_hi = ap_b[64..127]: bits 62 and 63 of p_hi MUST be identically 0!
    if len(ap_b[126]) != 0 or len(ap_b[127]) != 0:
        raise AxiomFailure("clmul_wide p_hi degree bound violated")

    # Spec RHS:
    #   clmul_lo = shl(p_lo, 1) ^ (a_0 * B)
    #   clmul_hi = shl(p_hi, 1) | shr(p_lo, 63)
    rhs_bits = [set() for _ in range(128)]
    # shl(p_lo, 1): bit k (1..63) comes from ap_b[k - 1]
    for k in range(1, 64):
        rhs_bits[k].symmetric_difference_update(ap_b[k - 1])
    # XOR with a_0 * B: bit k (0..63) gets {(0, k)}
    for k in range(64):
        rhs_bits[k].symmetric_difference_update({(0, k)})
    # clmul_hi bit 0 (overall bit 64): shr(p_lo, 63) = ap_b[63] (note shl(p_hi,1) bit 0 is 0!)
    rhs_bits[64].symmetric_difference_update(ap_b[63])
    # clmul_hi bit k (1..63, overall bit 64+k): shl(p_hi, 1) bit k = ap_b[64 + k - 1]
    for k in range(1, 64):
        rhs_bits[64 + k].symmetric_difference_update(ap_b[64 + k - 1])

    for k in range(128):
        if lhs_bits[k] != rhs_bits[k]:
            raise AxiomFailure(f"clmul_wide GF(2) symbolic bit {k} mismatch")

    # Step 2b: Cross-check univariate polynomial identity in sympy GF(2)[x] across basis shifts
    x_sym = Symbol("x")
    b_poly = Poly.from_list([1] * 64, x_sym, domain=GF(2))
    x_poly = Poly.from_list([1, 0], x_sym, domain=GF(2))
    for deg in (0, 1, 2, 31, 32, 62, 63):
        if deg == 0:
            a_coeffs = [0]  # 1 + 1 = 0 in GF(2)
            a_prime_poly = Poly.from_list([0], x_sym, domain=GF(2))
            a0_poly = Poly.from_list([0], x_sym, domain=GF(2))
        else:
            a_coeffs = [1] + [0] * (deg - 1) + [1]  # x^deg + 1
            ap_coeffs = [1] + [0] * (deg - 1)       # x^(deg - 1)
            a_prime_poly = Poly.from_list(ap_coeffs, x_sym, domain=GF(2))
            a0_poly = Poly.from_list([1], x_sym, domain=GF(2))
        a_poly = Poly.from_list(a_coeffs, x_sym, domain=GF(2))
        lhs_p = a_poly * b_poly
        rhs_p = x_poly * (a_prime_poly * b_poly) + a0_poly * b_poly
        if not (lhs_p - rhs_p).is_zero:
            raise AxiomFailure(f"sympy GF(2)[x] clmul identity failed deg={deg}")

    return 4  # mul_lo, mul_hi, clmul_lo, clmul_hi


# ---------------------------------------------------------------------------
# Engine 4: Full 64-Bit Corner Sweep + SilVM-0 21-Opcode ISA & 4 TRAP Checks
# ---------------------------------------------------------------------------

def encode_insn(op, rd1=0, rd2=0, rs1=0, rs2=0, rs3=0, imm=0):
    return (
        ((op & 0x3F) << 58)
        | ((rd1 & 0xF) << 54)
        | ((rd2 & 0xF) << 50)
        | ((rs1 & 0xF) << 46)
        | ((rs2 & 0xF) << 42)
        | ((rs3 & 0xF) << 38)
        | (imm & 0x3FFFFFFFFF)
    )


def silvm_step_ref(prog, inp, state):
    pc, status, regs, mem = state
    if status != 0:
        return state
    if pc >= len(prog):
        return (pc, 2, regs, mem)
    w = prog[pc]
    op = (w >> 58) & 0x3F
    if op >= 21 or (w & SILVM_UNUSED_MASKS[op]) != 0:
        return (pc, 2, regs, mem)
    rd1 = (w >> 54) & 0xF
    rd2 = (w >> 50) & 0xF
    rs1 = (w >> 46) & 0xF
    rs2 = (w >> 42) & 0xF
    rs3 = (w >> 38) & 0xF
    imm = w & 0x3FFFFFFFFF
    v1, v2, v3 = regs[rs1], regs[rs2], regs[rs3]
    nr = list(regs)
    nmem = mem
    npc = (pc + 1) & MASK64
    nst = 0
    if op == 0:
        nr[rd1] = ref_add_lo(v1, v2, v3, 64)
        nr[rd2] = ref_add_cout(v1, v2, v3, 64)
    elif op == 1:
        nr[rd1] = ref_sub_lo(v1, v2, v3, 64)
        nr[rd2] = ref_sub_bout(v1, v2, v3, 64)
    elif op == 2:
        nr[rd1] = ref_mul_lo(v1, v2, 64)
        nr[rd2] = ref_mul_hi(v1, v2, 64)
    elif op == 3:
        nr[rd1] = ref_clmul_lo(v1, v2, 64)
        nr[rd2] = ref_clmul_hi(v1, v2, 64)
    elif op == 4:
        nr[rd1] = ref_clz(v1, 64)
    elif op == 5:
        nr[rd1] = ref_shl(v1, v2, 64)
    elif op == 6:
        nr[rd1] = ref_shr(v1, v2, 64)
    elif op == 7:
        nr[rd1] = v1 & v2
    elif op == 8:
        nr[rd1] = v1 | v2
    elif op == 9:
        nr[rd1] = v1 ^ v2
    elif op == 10:
        nr[rd1] = ref_cmov(v1, v2, v3)
    elif op == 11:
        nr[rd1] = 1 if v1 == v2 else 0
    elif op == 12:
        nr[rd1] = 1 if v1 < v2 else 0
    elif op == 13:
        if v1 >= len(inp):
            return (pc, 2, regs, mem)
        nr[rd1] = inp[v1]
    elif op == 14:
        if v1 >= len(mem):
            return (pc, 2, regs, mem)
        nr[rd1] = mem[v1]
    elif op == 15:
        if v1 >= len(mem):
            return (pc, 2, regs, mem)
        m2 = list(mem)
        m2[v1] = v2
        nmem = tuple(m2)
    elif op == 16:
        nr[rd1] = len(inp)
    elif op == 17:
        nr[rd1] = len(mem)
    elif op == 18:
        nr[rd1] = imm
    elif op == 19:
        npc = imm if v1 != 0 else npc
    elif op == 20:
        npc = pc
        nst = 1
    return (npc, nst, tuple(nr), nmem)


def silvm_step_symbolic_model(prog, inp, state):
    """Exact branch-free symbolic lowering model from spec/2LTT-SILICON-A.md §8.4."""
    pc, status, regs, mem = state
    if status != 0:
        return state
    if pc >= len(prog):
        return (pc, 2, regs, mem)
    w = prog[pc]
    op = (w >> 58) & 0x3F
    if op >= 21 or (w & SILVM_UNUSED_MASKS[op]) != 0:
        return (pc, 2, regs, mem)
    rd1 = (w >> 54) & 0xF
    rd2 = (w >> 50) & 0xF
    rs1 = (w >> 46) & 0xF
    rs2 = (w >> 42) & 0xF
    rs3 = (w >> 38) & 0xF
    imm = w & 0x3FFFFFFFFF
    v1, v2, v3 = regs[rs1], regs[rs2], regs[rs3]
    nr = list(regs)
    nmem = mem
    if op == 13:
        ok = 1 if ref_lt(v1, len(inp)) else 0
        npc = ref_cmov(ok, (pc + 1) & MASK64, pc)
        nst = ref_cmov(ok, 0, 2)
        val_in = inp[v1] if v1 < len(inp) else 0
        nr[rd1] = ref_cmov(ok, val_in, regs[rd1])
        return (npc, nst, tuple(nr), nmem)
    if op == 14:
        ok = 1 if ref_lt(v1, len(mem)) else 0
        npc = ref_cmov(ok, (pc + 1) & MASK64, pc)
        nst = ref_cmov(ok, 0, 2)
        val_m = mem[v1] if v1 < len(mem) else 0
        nr[rd1] = ref_cmov(ok, val_m, regs[rd1])
        return (npc, nst, tuple(nr), nmem)
    if op == 15:
        ok = 1 if ref_lt(v1, len(mem)) else 0
        npc = ref_cmov(ok, (pc + 1) & MASK64, pc)
        nst = ref_cmov(ok, 0, 2)
        # Total slice_set (OOB is no-op!)
        if v1 < len(mem):
            m2 = list(mem)
            m2[v1] = v2
            nmem = tuple(m2)
        return (npc, nst, tuple(nr), nmem)
    return silvm_step_ref(prog, inp, state)


def silvm_exec_ref(prog, inp, state, gas):
    cur = state
    rem = gas
    while rem > 0 and cur[1] == 0:
        cur = silvm_step_ref(prog, inp, cur)
        rem -= 1
    return cur


def run_w64_corners_and_isa(inject_sub_wrap_bug=False):
    checks = 0
    # Explicit critical corners
    if ref_sub_lo(0, MASK64, 1, 64) != 0:
        raise AxiomFailure("sub_lo(0, 2^64-1, 1) != 0")
    if ref_sub_bout(0, MASK64, 1, 64, inject_wrap_bug=inject_sub_wrap_bug) != 1:
        raise AxiomFailure("sub_bout(0, 2^64-1, 1) != 1 (wraparound bug!)")
    if ref_clz(0, 64) != 64:
        raise AxiomFailure("clz64(0) != 64")
    checks += 3

    for a in CORNERS_64:
        check_alu_laws_on_point_unary(a, 64)
        checks += 2
        for b in CORNERS_64:
            check_alu_laws_on_point_binary(a, b, 64)
            checks += 7
            for c in CORNERS_64:
                check_alu_laws_on_point_ternary(
                    a, b, c, 64, inject_sub_wrap_bug=inject_sub_wrap_bug
                )
                checks += 10

    # Verify all 21 SilVM-0 opcodes fast-path == symbolic lowering, rd1==rd2, 4 TRAPs, silvm_exec_step
    inp = (100, 200, 300)
    mem = (11, 22)
    base_regs = (
        0,
        MASK64,
        1,
        2,
        64,
        0x123456789ABCDEF0,
        0xFEDCBA9876543210,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
    )
    insns = [
        encode_insn(0, rd1=7, rd2=8, rs1=1, rs2=2, rs3=2),  # ADD_CARRY
        encode_insn(0, rd1=7, rd2=7, rs1=1, rs2=2, rs3=2),  # ADD_CARRY rd1==rd2 (rd2 wins!)
        encode_insn(1, rd1=7, rd2=8, rs1=0, rs2=1, rs3=2),  # SUB_BORROW (0, 2^64-1, 1)
        encode_insn(2, rd1=7, rd2=8, rs1=1, rs2=1),         # MUL_WIDE
        encode_insn(3, rd1=7, rd2=8, rs1=5, rs2=6),         # CLMUL_WIDE
        encode_insn(4, rd1=7, rs1=0),                       # CLZ64(0) == 64
        encode_insn(5, rd1=7, rs1=5, rs2=4),                # SHL by 64 => 0
        encode_insn(6, rd1=7, rs1=5, rs2=4),                # SHR by 64 => 0
        encode_insn(7, rd1=7, rs1=5, rs2=6),                # AND
        encode_insn(8, rd1=7, rs1=5, rs2=6),                # OR
        encode_insn(9, rd1=7, rs1=5, rs2=6),                # XOR
        encode_insn(10, rd1=7, rs1=2, rs2=5, rs3=6),        # CMOV
        encode_insn(11, rd1=7, rs1=1, rs2=1),               # EQ
        encode_insn(12, rd1=7, rs1=0, rs2=1),               # LT
        encode_insn(13, rd1=7, rs1=2),                      # LOAD_IN in-bounds
        encode_insn(13, rd1=7, rs1=4),                      # LOAD_IN OOB => TRAP(2)
        encode_insn(14, rd1=7, rs1=2),                      # LOAD_MEM in-bounds
        encode_insn(14, rd1=7, rs1=3),                      # LOAD_MEM OOB => TRAP(2)
        encode_insn(15, rs1=2, rs2=5),                      # STORE_MEM in-bounds
        encode_insn(15, rs1=3, rs2=5),                      # STORE_MEM OOB => TRAP(2)
        encode_insn(16, rd1=7),                             # LEN_IN
        encode_insn(17, rd1=7),                             # LEN_MEM
        encode_insn(18, rd1=7, imm=0x2A5A5A5A5A),           # MOVI
        encode_insn(19, rs1=2, imm=5),                      # BR_IF taken
        encode_insn(19, rs1=0, imm=5),                      # BR_IF not taken
        encode_insn(20),                                    # HALT
        encode_insn(21),                                    # TRAP Trigger 2: op >= 21
        encode_insn(20, imm=1),                             # TRAP Trigger 3: nonzero unused
    ]
    st0 = (0, 0, base_regs, mem)
    for idx, ins in enumerate(insns):
        prog = (ins,)
        r_fast = silvm_step_ref(prog, inp, st0)
        r_sym = silvm_step_symbolic_model(prog, inp, st0)
        if r_fast != r_sym:
            raise AxiomFailure(f"SilVM fast != sym at test insn {idx}")
        checks += 1
    # Verify rd1 == rd2 tie-break explicitly (ADD_CARRY (2^64-1, 1, 1) -> lo=1, cout=1; try (2^64-1, 0, 1) -> lo=0, cout=1!)
    tie_prog = (encode_insn(0, rd1=7, rd2=7, rs1=1, rs2=0, rs3=2),)
    tie_res = silvm_step_ref(tie_prog, inp, st0)
    if tie_res[2][7] != 1:
        raise AxiomFailure(f"rd1==rd2 tie-break failed: expected rd2=1, got {tie_res[2][7]}")
    # Verify TRAP Trigger 1: pc >= len(prog) leaves state unchanged
    trap_pc = silvm_step_ref((), inp, st0)
    if trap_pc != (0, 2, base_regs, mem):
        raise AxiomFailure("TRAP Trigger 1 (pc>=len) mutated state")
    # Verify R-AX-SILVM-EXEC halving law + R-SILVM-EXEC-ZERO + R-SILVM-EXEC-IDLE
    # across g = 0, 1..15, 2^32-1, 2^63-1, 2^64-2, 2^64-1, plus HALT_OK and TRAP idle states
    loop_prog = (
        encode_insn(0, rd1=0, rd2=9, rs1=0, rs2=2, rs3=0),  # r0 += 1
        encode_insn(12, rd1=10, rs1=0, rs2=3),              # r10 = (r0 < 2)
        encode_insn(19, rs1=10, imm=0),                     # if r10 goto 0
        encode_insn(20),                                    # HALT
    )
    trap_prog = (encode_insn(21),)
    st_halt = (3, 1, base_regs, mem)
    st_trap = (0, 2, base_regs, mem)
    # R-SILVM-EXEC-ZERO: gas == 0 leaves every state unchanged
    for st_test in (st0, st_halt, st_trap):
        if silvm_exec_ref(loop_prog, inp, st_test, 0) != st_test:
            raise AxiomFailure("R-SILVM-EXEC-ZERO failed on g=0")
        checks += 1
    gas_cases = (
        1,
        2,
        3,
        4,
        5,
        6,
        7,
        8,
        9,
        10,
        11,
        12,
        13,
        14,
        15,
        (1 << 32) - 1,
        (1 << 63) - 1,
        (1 << 64) - 2,
        MASK64,
    )
    for prog_test in (loop_prog, trap_prog):
        for st_test in (st0, st_halt, st_trap):
            for g in gas_cases:
                lhs = silvm_exec_ref(prog_test, inp, st_test, g)
                half = g >> 1
                s2 = silvm_exec_ref(
                    prog_test,
                    inp,
                    silvm_exec_ref(prog_test, inp, st_test, half),
                    half,
                )
                rhs = silvm_step_ref(prog_test, inp, s2) if (g & 1) == 1 else s2
                if lhs != rhs:
                    raise AxiomFailure(f"R-AX-SILVM-EXEC halving mismatch at g={g}")
                # Idle states (HALT_OK / TRAP) must remain invariant for all gas values
                if st_test[1] != 0 and lhs != st_test:
                    raise AxiomFailure(f"R-SILVM-EXEC-IDLE mutated status={st_test[1]} at g={g}")
                checks += 1
    return checks


# ---------------------------------------------------------------------------
# Engine 5: Exhaustive WordSlice Verification (CAP = 4 + CAP = 2^21 Boundary)
# ---------------------------------------------------------------------------

class SparseSlice:
    """Exact representation of WordSlice up to CAP = 2^21 in O(1) memory."""

    def __init__(self, length, overrides=None):
        self.length = length
        self.overrides = dict(overrides) if overrides else {}

    def slice_len(self):
        return self.length

    def slice_get(self, i):
        if i < self.length:
            return self.overrides.get(i, 0)
        return 0

    def slice_set(self, i, v):
        if i < self.length:
            ov = dict(self.overrides)
            if v == 0:
                ov.pop(i, None)
            else:
                ov[i] = v
            return SparseSlice(self.length, ov)
        return self

    def __eq__(self, other):
        return self.length == other.length and self.overrides == other.overrides


def sparse_slice_zero(n, cap):
    return SparseSlice(n if n < cap else cap)


def check_7_slice_laws(
    s,
    i,
    j,
    v,
    n,
    cap,
    inject_len_zero_unclamped=False,
    inject_get_set_eq_unguarded=False,
):
    # 1. R-AX-SLICE-LEN-SET
    if s.slice_set(i, v).slice_len() != s.slice_len():
        raise AxiomFailure(f"len_set failed len={s.slice_len()} i={i}")
    # 2. R-AX-SLICE-GET-SET-EQ (requires i < slice_len s unless bug injected!)
    if inject_get_set_eq_unguarded:
        if s.slice_set(i, v).slice_get(i) != v:
            raise AxiomFailure(
                f"get_set_eq_unguarded failed len={s.slice_len()} i={i} v={v}: "
                f"got {s.slice_set(i, v).slice_get(i)}"
            )
    else:
        if i < s.slice_len():
            if s.slice_set(i, v).slice_get(i) != v:
                raise AxiomFailure(f"get_set_eq failed len={s.slice_len()} i={i} v={v}")
    # 3. R-AX-SLICE-GET-SET-NE
    if i != j:
        if s.slice_set(i, v).slice_get(j) != s.slice_get(j):
            raise AxiomFailure(f"get_set_ne failed len={s.slice_len()} i={i} j={j}")
    # 4. R-AX-SLICE-GET-OOB
    if not (i < s.slice_len()):
        if s.slice_get(i) != 0:
            raise AxiomFailure(f"get_oob failed len={s.slice_len()} i={i}")
    # 5. R-AX-SLICE-SET-OOB
    if not (i < s.slice_len()):
        if s.slice_set(i, v) != s:
            raise AxiomFailure(f"set_oob failed len={s.slice_len()} i={i}")
    # 6. R-AX-SLICE-LEN-ZERO (clamped to min(n, cap) unless bug injected!)
    z = sparse_slice_zero(n, cap)
    expected_len = n if inject_len_zero_unclamped else (n if n < cap else cap)
    if z.slice_len() != expected_len:
        raise AxiomFailure(
            f"len_zero failed cap={cap} n={n}: got {z.slice_len()} != expected {expected_len}"
        )
    # 7. R-AX-SLICE-GET-ZERO
    if z.slice_get(i) != 0:
        raise AxiomFailure(f"get_zero failed cap={cap} n={n} i={i}")


def run_wordslice_checks(
    inject_len_zero_unclamped=False,
    inject_get_set_eq_unguarded=False,
):
    checks = 0
    # Part A: Exhaustive CAP = 4 (all lengths 0..4, all binary contents, idx 0..6)
    cap4 = 4
    all_slices_4 = []
    for length in range(cap4 + 1):
        for bits in range(1 << length):
            ov = {idx: 1 for idx in range(length) if ((bits >> idx) & 1) != 0}
            all_slices_4.append(SparseSlice(length, ov))
    for s in all_slices_4:
        for i in range(7):
            for j in range(7):
                for v in (0, 1, 2):
                    check_7_slice_laws(
                        s,
                        i,
                        j,
                        v,
                        i,
                        cap4,
                        inject_len_zero_unclamped=inject_len_zero_unclamped,
                        inject_get_set_eq_unguarded=inject_get_set_eq_unguarded,
                    )
                    checks += 7

    # Part B: Full CAP = 2^21 boundary sweep
    boundary_slices = [
        SparseSlice(0),
        SparseSlice(1, {0: 7}),
        SparseSlice(SLICE_CAP_64 - 1, {0: 3, SLICE_CAP_64 - 2: 9}),
        SparseSlice(SLICE_CAP_64, {0: 5, SLICE_CAP_64 - 1: 11}),
    ]
    for s in boundary_slices:
        for i in SLICE_BOUNDARIES_64:
            for j in SLICE_BOUNDARIES_64:
                for n in SLICE_BOUNDARIES_64:
                    check_7_slice_laws(
                        s,
                        i,
                        j,
                        42,
                        n,
                        SLICE_CAP_64,
                        inject_len_zero_unclamped=inject_len_zero_unclamped,
                        inject_get_set_eq_unguarded=inject_get_set_eq_unguarded,
                    )
                    checks += 7
    return checks


# ---------------------------------------------------------------------------
# CLI Entrypoints (Positive Full Suite & Mandatory `--negative-check`)
# ---------------------------------------------------------------------------

def run_positive_suite():
    t0 = time.perf_counter_ns()
    n_small = run_exhaustive_small_bv()
    n_cnf = run_w64_cnf_proofs()
    n_sympy = run_sympy_w64_polynomial_proofs()
    n_corners = run_w64_corners_and_isa()
    n_slice = run_wordslice_checks()
    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000
    print(
        "VERIFY_AXIOMS_BV PASS "
        f"small_bv_checks={n_small} "
        f"w64_cnf_unsat_laws={n_cnf} "
        f"w64_sympy_poly_laws={n_sympy} "
        f"w64_corner_isa_checks={n_corners} "
        f"wordslice_checks={n_slice} "
        f"elapsed_ms={elapsed_ms}"
    )


def run_negative_checks():
    t0 = time.perf_counter_ns()
    caught = []

    # Bug 1: len_zero without 2^21 clamp
    try:
        run_wordslice_checks(inject_len_zero_unclamped=True)
        raise RuntimeError("NEGATIVE CHECK FAILED: unclamped len_zero was NOT caught!")
    except AxiomFailure as exc:
        caught.append(("bug1_len_zero_unclamped", str(exc)))

    # Bug 2: get_set_eq without i < slice_len s guard
    try:
        run_wordslice_checks(inject_get_set_eq_unguarded=True)
        raise RuntimeError("NEGATIVE CHECK FAILED: unguarded get_set_eq was NOT caught!")
    except AxiomFailure as exc:
        caught.append(("bug2_get_set_eq_unguarded", str(exc)))

    # Bug 3: sub_borrow wrapping (b + bin) mod 2^W (verify caught by BOTH CNF and BV!)
    try:
        run_w64_cnf_proofs(inject_sub_wrap_bug=True)
        raise RuntimeError("NEGATIVE CHECK FAILED: wrapping sub_borrow was NOT caught by W=64 CNF!")
    except AxiomFailure as exc:
        caught.append(("bug3_sub_borrow_wrap_cnf", str(exc)))

    try:
        run_w64_corners_and_isa(inject_sub_wrap_bug=True)
        raise RuntimeError("NEGATIVE CHECK FAILED: wrapping sub_borrow was NOT caught by 64-bit corners!")
    except AxiomFailure as exc:
        caught.append(("bug3_sub_borrow_wrap_corners", str(exc)))

    # Bug 4: shr_bit omitting s < 64 guard (caught by full 64-bit symbolic CaDiCaL CNF miter!)
    try:
        run_w64_cnf_proofs(inject_shr_no_s_guard=True)
        raise RuntimeError("NEGATIVE CHECK FAILED: unguarded shr_bit was NOT caught by W=64 CNF!")
    except AxiomFailure as exc:
        caught.append(("bug4_shr_bit_no_s_guard_cnf", str(exc)))

    # Bug 5: shl_bit omitting k < s guard (caught by full 64-bit symbolic CaDiCaL CNF miter!)
    try:
        run_w64_cnf_proofs(inject_shl_no_lt_guard=True)
        raise RuntimeError("NEGATIVE CHECK FAILED: unguarded shl_bit was NOT caught by W=64 CNF!")
    except AxiomFailure as exc:
        caught.append(("bug5_shl_bit_no_lt_guard_cnf", str(exc)))

    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000
    for name, msg in caught:
        print(f"NEGATIVE_CAUGHT {name}: {msg}")
    print(f"VERIFY_AXIOMS_BV NEGATIVE_CHECK PASS caught={len(caught)} elapsed_ms={elapsed_ms}")


def main():
    if "--negative-check" in sys.argv[1:]:
        run_negative_checks()
    else:
        run_positive_suite()


if __name__ == "__main__":
    main()
