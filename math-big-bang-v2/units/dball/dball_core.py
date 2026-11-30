"""Exact Pure-Integer `DBall<L>` (`L in {1, 2, 4, 8}`) & `SilVM-0` Bytecode Engine.

Spec: `spec/DBALL_CONTINUUM_3C.md` & `spec/SEMANTIC_ORACLE_GATE.md` §§2, 3.2, 4.
100% Zero-Float Cert-Plane Compliant (zero float literals, zero `/`, zero dynamic `**`).

Frozen Binary Word Layout (`L + 2` u64 words):
  w0 = [e_m:i30 (bits 0..29) | sign:1 (bit 30) | trap:1 (bit 31)
        | e_r:i30 (bits 32..61) | log2_L:2 (bits 62..63)]
  w1 = r_m:u64
  w2..w{L+1} = m[0..L-1]:u64 (little-endian 64*L-bit center mantissa)

Denotation (when trap == 0 and |e_m|, |e_r| <= 2^28):
  c = (-1)^sign * M * 2^(e_m),  r = r_m * 2^(e_r),  interval = [c - r, c + r].
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import silvm_asm as S  # noqa: E402

# ---------------------------------------------------------------------------
# Frozen Constants & Schema Magics
# ---------------------------------------------------------------------------

MASK30: int = (1 << 30) - 1
SIGN30: int = 1 << 29
MOD30: int = 1 << 30
MASK64: int = (1 << 64) - 1
E_MAX: int = 1 << 28  # 268,435,456

VALID_LS: Tuple[int, ...] = (1, 2, 4, 8)
L_TO_LOG2: Dict[int, int] = {1: 0, 2: 1, 4: 2, 8: 3}
LOG2_TO_L: Dict[int, int] = {0: 1, 1: 2, 2: 4, 3: 8}

MAGIC_DBALL: int = 0x4442414C4C563331   # "DBALLV31"
MAGIC_CHART: int = 0x4348415254563331   # "CHARTV31"
MAGIC_BANACH: int = 0x42414E4143483331  # "BANACH31"
MAGIC_TAYLOR: int = 0x5441594C4F523331  # "TAYLOR31"
MAGIC_REALIM: int = 0x5245414C494D3331  # "REALIM31"

OP_DBALL_ADD: int = 0
OP_DBALL_SUB: int = 1
OP_DBALL_MUL: int = 2
OP_DBALL_NEG: int = 3
OP_DBALL_SUB_INTERVAL: int = 4
OP_DBALL_ADD_LE_CERT: int = 5


class DBall(NamedTuple):
    """Exact unpacked pure-integer `DBall<L>` representation."""

    L: int
    sign: int
    trap: int
    e_m: int
    m: int
    e_r: int
    r_m: int


# ---------------------------------------------------------------------------
# Exact i30 Two's-Complement Codec & Binary Word Packing / Unpacking
# ---------------------------------------------------------------------------

def encode_i30(val: int) -> int:
    """Encode a signed integer in [-2^29, 2^29 - 1] into 30-bit two's complement."""
    v = int(val)
    if v < -SIGN30 or v >= SIGN30:
        raise ValueError(f"i30 out of 30-bit range: {v}")
    return v & MASK30


def decode_i30(raw30: int) -> int:
    """Explicit i30 two's-complement sign extension."""
    x = int(raw30) & MASK30
    return x - MOD30 if (x & SIGN30) else x


def _exp_valid(e: int) -> bool:
    return -E_MAX <= e <= E_MAX


def dball_trapped(L: int) -> DBall:
    """Return canonical trapped `DBall<L>` sentinel (`trap = 1`)."""
    if L not in L_TO_LOG2:
        raise ValueError(f"Invalid DBall L={L}; must be in {VALID_LS}")
    return DBall(L=L, sign=0, trap=1, e_m=0, m=0, e_r=0, r_m=0)


def pack_dball(b: DBall, *, allow_oob_exp: bool = False) -> Tuple[int, ...]:
    """Pack a `DBall<L>` into exact frozen `(w0, w1, m[0..L-1])` u64 word tuple."""
    if b.L not in L_TO_LOG2:
        raise ValueError(f"Invalid DBall L={b.L}")
    log2_l = L_TO_LOG2[b.L]
    trap = 1 if b.trap else 0
    if not allow_oob_exp and (not _exp_valid(b.e_m) or not _exp_valid(b.e_r)):
        trap = 1
    if trap == 1 and not allow_oob_exp:
        w0 = (1 << 31) | (log2_l << 62)
        return (w0, 0) + (0,) * b.L
    m_mask = (1 << (64 * b.L)) - 1
    m_val = int(b.m) & m_mask
    sign = 0 if (m_val == 0 and not allow_oob_exp) else (1 if b.sign else 0)
    e_m = 0 if (m_val == 0 and not allow_oob_exp) else int(b.e_m)
    r_m = int(b.r_m) & MASK64
    e_r = 0 if (r_m == 0 and not allow_oob_exp) else int(b.e_r)
    w0 = (
        encode_i30(e_m)
        | (sign << 30)
        | (trap << 31)
        | (encode_i30(e_r) << 32)
        | (log2_l << 62)
    )
    limbs = tuple((m_val >> (64 * i)) & MASK64 for i in range(b.L))
    return (w0, r_m) + limbs


def unpack_dball(
    words: Sequence[int],
    *,
    omit_i30_signext_mutant: bool = False,
) -> DBall:
    """Decode `(w0, w1, m[0..L-1])` into `DBall<L>`, setting `trap = 1` on invalid bounds."""
    if len(words) < 3:
        raise ValueError(f"DBall word sequence too short: {len(words)}")
    w0 = int(words[0]) & MASK64
    r_m = int(words[1]) & MASK64
    log2_l = (w0 >> 62) & 3
    L = LOG2_TO_L[log2_l]
    if len(words) != L + 2:
        raise ValueError(f"DBall word count {len(words)} != L+2 ({L + 2})")
    raw_em = w0 & MASK30
    raw_er = (w0 >> 32) & MASK30
    e_m = decode_i30(raw_em)
    if omit_i30_signext_mutant:
        # SM-15 mutant: omit i30 two's-complement sign extension on e_r!
        e_r = raw_er
    else:
        e_r = decode_i30(raw_er)
    sign = (w0 >> 30) & 1
    trap = (w0 >> 31) & 1
    if not _exp_valid(e_m) or (not omit_i30_signext_mutant and not _exp_valid(e_r)):
        trap = 1
    m_val = 0
    for i in range(L):
        m_val |= (int(words[2 + i]) & MASK64) << (64 * i)
    if m_val == 0:
        sign = 0
        e_m = 0
    return DBall(L=L, sign=sign, trap=trap, e_m=e_m, m=m_val, e_r=e_r, r_m=r_m)


def _is_trapped(b: DBall, *, omit_trap_prop_mutant: bool = False) -> bool:
    if omit_trap_prop_mutant:
        return False
    return b.trap != 0 or (not _exp_valid(b.e_m)) or (not _exp_valid(b.e_r))


# ---------------------------------------------------------------------------
# Exact Outward-Rounded Radius Primitives (`r_m: u64`, `e_r: i30`)
# ---------------------------------------------------------------------------

def _rad_from_big(val: int, exp: int) -> Tuple[int, int, int]:
    """Outward-round exact non-negative `val * 2^exp` into `(r_m, e_r, trap)`."""
    if val < 0:
        raise ValueError("Radius value must be non-negative")
    if val == 0:
        return (0, 0, 0)
    bl = val.bit_length()
    if bl > 64:
        sh = bl - 64
        q = val >> sh
        rem = val & ((1 << sh) - 1)
        if rem != 0:
            q += 1
        exp += sh
        if q >= (1 << 64):
            q = 1 << 63
            exp += 1
    else:
        q = val
    if exp > E_MAX:
        return (0, 0, 1)
    if exp < -E_MAX:
        d = (-E_MAX) - exp
        if d >= 64:
            return (1, -E_MAX, 0)
        rem = q & ((1 << d) - 1)
        q = (q >> d) + (1 if rem != 0 else 0)
        exp = -E_MAX
        if q >= (1 << 64):
            q = 1 << 63
            exp += 1
    return (q, exp, 0)


def _rad_add(r1: int, e1: int, r2: int, e2: int) -> Tuple[int, int, int]:
    """Outward-rounded exact sum `(r1*2^e1) + (r2*2^e2)` -> `(r_out, e_out, trap)`."""
    if r1 == 0:
        if r2 == 0:
            return (0, 0, 0)
        return _rad_from_big(r2, e2)
    if r2 == 0:
        return _rad_from_big(r1, e1)
    if e1 < e2:
        r1, e1, r2, e2 = r2, e2, r1, e1
    d = e1 - e2
    if d >= 64:
        # Mandatory +1 ULP sticky bit for r2 > 0 shifted >= 64 bits
        s = r1 + 1
        if s >= (1 << 64):
            e_out = e1 + 1
            if e_out > E_MAX:
                return (0, 0, 1)
            return (1 << 63, e_out, 0)
        if e1 > E_MAX:
            return (0, 0, 1)
        return (s, e1, 0)
    r2_hi = r2 >> d
    sticky = 1 if (d > 0 and (r2 & ((1 << d) - 1)) != 0) else 0
    s = r1 + r2_hi + sticky
    if s >= (1 << 64):
        rem0 = s & 1
        r_out = (s >> 1) + rem0
        e_out = e1 + 1
        if r_out >= (1 << 64):
            r_out = 1 << 63
            e_out += 1
        if e_out > E_MAX:
            return (0, 0, 1)
        return (r_out, e_out, 0)
    if e1 > E_MAX:
        return (0, 0, 1)
    return (s, e1, 0)


def _norm_center(L: int, m: int, e_m: int) -> Tuple[int, int]:
    """Exact lossless left-normalization of `(m, e_m)` down to `e_m >= -E_MAX`."""
    if m == 0:
        return (0, 0)
    bits = 64 * L
    lz = bits - m.bit_length()
    if lz <= 0:
        return (m, e_m)
    avail = e_m - (-E_MAX)
    if avail <= 0:
        return (m, e_m)
    sh = lz if lz < avail else avail
    return (m << sh, e_m - sh)


# ---------------------------------------------------------------------------
# Exact O(1)-Memory Clustered Dyadic Comparison (Zero Huge Shifts!)
# ---------------------------------------------------------------------------

def dyadic_sum_sign(terms: Sequence[Tuple[int, int, int]]) -> int:
    """Exact sign in {-1, 0, +1} of `sum s_i * m_i * 2^{e_i}` (`s_i in {-1, +1}`, `m_i >= 0`).

    Uses top-down clustered exact cancellation so exponents in `[-2^28, +2^28]`
    never allocate huge integers (peak integer width <= 2200 bits for <= 4 terms).
    """
    rem: List[Tuple[int, int, int]] = [(s, m, e) for (s, m, e) in terms if m > 0 and s != 0]
    while rem:
        # Sort by top bit position `e + m.bit_length()` descending
        rem.sort(key=lambda t: t[2] + t[1].bit_length(), reverse=True)
        cluster = [rem[0]]
        min_e = rem[0][2]
        rest: List[Tuple[int, int, int]] = []
        changed = True
        remaining = rem[1:]
        while changed:
            changed = False
            next_remaining: List[Tuple[int, int, int]] = []
            for t in remaining:
                top_t = t[2] + t[1].bit_length()
                if top_t >= min_e - 4:
                    cluster.append(t)
                    if t[2] < min_e:
                        min_e = t[2]
                    changed = True
                else:
                    next_remaining.append(t)
            remaining = next_remaining
        rest = remaining
        acc = 0
        for s, m, e in cluster:
            acc += s * (m << (e - min_e))
        if acc > 0:
            return 1
        if acc < 0:
            return -1
        rem = rest
    return 0


def _ball_center_term(b: DBall) -> Tuple[int, int, int]:
    return (-1 if b.sign else 1, b.m, b.e_m)


def dball_contains_zero(b: DBall) -> bool:
    """Return True iff `0 in [c - r, c + r]` (or `b` is trapped)."""
    if _is_trapped(b):
        return True
    if b.m == 0:
        return True
    # 0 in [c - r, c + r] <=> |c| <= r <=> |c| - r <= 0
    return dyadic_sum_sign([(1, b.m, b.e_m), (-1, b.r_m, b.e_r)]) <= 0


def dball_sub_interval(a: DBall, b: DBall) -> bool:
    """Exact certified containment `a subseteq b` (`b_lo <= a_lo` and `a_hi <= b_hi`)."""
    if _is_trapped(a) or _is_trapped(b):
        return False
    sa, ma, ea = _ball_center_term(a)
    sb, mb, eb = _ball_center_term(b)
    # b_lo <= a_lo <=> (c_b - r_b) - (c_a - r_a) <= 0
    lo_ok = dyadic_sum_sign([(sb, mb, eb), (-1, b.r_m, b.e_r), (-sa, ma, ea), (1, a.r_m, a.e_r)]) <= 0
    if not lo_ok:
        return False
    # a_hi <= b_hi <=> (c_a + r_a) - (c_b + r_b) <= 0
    hi_ok = dyadic_sum_sign([(sa, ma, ea), (1, a.r_m, a.e_r), (-sb, mb, eb), (-1, b.r_m, b.e_r)]) <= 0
    return hi_ok


def dball_le_cert(a: DBall, b: DBall) -> bool:
    """Certified inequality `forall x in a, y in b: x <= y`, i.e., `upper(a) <= lower(b)`."""
    if _is_trapped(a) or _is_trapped(b):
        return False
    sa, ma, ea = _ball_center_term(a)
    sb, mb, eb = _ball_center_term(b)
    # (c_a + r_a) - (c_b - r_b) <= 0
    return dyadic_sum_sign([(sa, ma, ea), (1, a.r_m, a.e_r), (-sb, mb, eb), (1, b.r_m, b.e_r)]) <= 0


def dball_lt_cert(a: DBall, b: DBall) -> bool:
    """Certified strict inequality `forall x in a, y in b: x < y`, i.e., `upper(a) < lower(b)`."""
    if _is_trapped(a) or _is_trapped(b):
        return False
    sa, ma, ea = _ball_center_term(a)
    sb, mb, eb = _ball_center_term(b)
    return dyadic_sum_sign([(sa, ma, ea), (1, a.r_m, a.e_r), (-sb, mb, eb), (1, b.r_m, b.e_r)]) < 0


# ---------------------------------------------------------------------------
# Constructors & Exact Core Operations (`neg`, `add`, `sub`, `mul`, `div`)
# ---------------------------------------------------------------------------

def dball_from_dyadic(L: int, num: int, exp: int) -> DBall:
    """Construct exact outward-rounded `DBall<L>` enclosing `num * 2^exp`."""
    if L not in L_TO_LOG2:
        raise ValueError(f"Invalid DBall L={L}")
    if num == 0:
        return DBall(L=L, sign=0, trap=0, e_m=0, m=0, e_r=0, r_m=0)
    sign = 1 if num < 0 else 0
    mag = -num if num < 0 else num
    bits = 64 * L
    bl = mag.bit_length()
    r_m, e_r = 0, 0
    if bl > bits:
        sh = bl - bits
        rem = mag & ((1 << sh) - 1)
        mag >>= sh
        exp += sh
        if rem != 0:
            r_m, e_r = 1, exp
    if exp > E_MAX:
        return dball_trapped(L)
    if exp < -E_MAX:
        d = (-E_MAX) - exp
        if d >= bits:
            return DBall(L=L, sign=0, trap=0, e_m=0, m=0, e_r=-E_MAX, r_m=1)
        rem = mag & ((1 << d) - 1)
        mag >>= d
        exp = -E_MAX
        if rem != 0 or r_m != 0:
            r_m, e_r = 1, -E_MAX
    mag, exp = _norm_center(L, mag, exp)
    if r_m != 0 and not _exp_valid(e_r):
        return dball_trapped(L)
    return DBall(L=L, sign=sign if mag != 0 else 0, trap=0, e_m=exp if mag != 0 else 0, m=mag, e_r=e_r, r_m=r_m)


def dball_from_int(L: int, n: int) -> DBall:
    """Construct exact outward-rounded `DBall<L>` enclosing integer `n`."""
    return dball_from_dyadic(L, int(n), 0)


def dball_from_rat(L: int, num: int, den: int) -> DBall:
    """Construct exact outward-rounded `DBall<L>` enclosing exact rational `num / den`."""
    if den == 0:
        return dball_trapped(L)
    if den < 0:
        num = -num
        den = -den
    if num == 0:
        return DBall(L=L, sign=0, trap=0, e_m=0, m=0, e_r=0, r_m=0)
    sign = 1 if num < 0 else 0
    anum = -num if num < 0 else num
    bits = 64 * L
    bl_n = anum.bit_length()
    bl_d = den.bit_length()
    sh = bits + bl_d - bl_n
    if sh >= 0:
        q, rem = divmod(anum << sh, den)
        exp = -sh
    else:
        q, rem = divmod(anum, den << (-sh))
        exp = -sh
    while q >= (1 << bits):
        rem_b = q & 1
        q >>= 1
        exp += 1
        if rem_b:
            rem = 1
    r_m, e_r = (1, exp) if rem != 0 else (0, 0)
    if exp > E_MAX:
        return dball_trapped(L)
    if exp < -E_MAX:
        d = (-E_MAX) - exp
        if d >= bits:
            return DBall(L=L, sign=0, trap=0, e_m=0, m=0, e_r=-E_MAX, r_m=1)
        dropped = q & ((1 << d) - 1)
        q >>= d
        exp = -E_MAX
        if dropped != 0 or rem != 0:
            r_m, e_r = 1, -E_MAX
    q, exp = _norm_center(L, q, exp)
    return DBall(L=L, sign=sign if q != 0 else 0, trap=0, e_m=exp if q != 0 else 0, m=q, e_r=e_r, r_m=r_m)


def dball_neg(a: DBall, *, omit_trap_prop_mutant: bool = False) -> DBall:
    """Exact negation of `DBall<L>` with mandatory trap propagation."""
    if _is_trapped(a, omit_trap_prop_mutant=omit_trap_prop_mutant):
        return dball_trapped(a.L)
    if a.m == 0:
        return DBall(L=a.L, sign=0, trap=0, e_m=0, m=0, e_r=a.e_r, r_m=a.r_m)
    return DBall(L=a.L, sign=1 - a.sign, trap=0, e_m=a.e_m, m=a.m, e_r=a.e_r, r_m=a.r_m)


def dball_add(
    a: DBall,
    b: DBall,
    *,
    omit_sticky_mutant: bool = False,
    omit_trap_prop_mutant: bool = False,
) -> DBall:
    """Exact outward-rounded `DBall<L>` addition with mandatory `+1` ULP sticky bit."""
    if a.L != b.L:
        return dball_trapped(a.L)
    L = a.L
    if _is_trapped(a, omit_trap_prop_mutant=omit_trap_prop_mutant) or _is_trapped(
        b, omit_trap_prop_mutant=omit_trap_prop_mutant
    ):
        return dball_trapped(L)
    bits = 64 * L
    r_m, e_r, r_trap = _rad_add(a.r_m, a.e_r, b.r_m, b.e_r)
    if r_trap and not omit_trap_prop_mutant:
        return dball_trapped(L)

    if a.m == 0:
        bm, be = _norm_center(L, b.m, b.e_m)
        return DBall(L=L, sign=b.sign if bm != 0 else 0, trap=0, e_m=be, m=bm, e_r=e_r, r_m=r_m)
    if b.m == 0:
        am, ae = _norm_center(L, a.m, a.e_m)
        return DBall(L=L, sign=a.sign if am != 0 else 0, trap=0, e_m=ae, m=am, e_r=e_r, r_m=r_m)

    am, ae = _norm_center(L, a.m, a.e_m)
    bm, be = _norm_center(L, b.m, b.e_m)
    a_sign, b_sign = a.sign, b.sign

    # Order (big, small) by exact magnitude `(e, m)`
    if (ae, am) >= (be, bm):
        big_m, big_e, big_s = am, ae, a_sign
        sm_m, sm_e, sm_s = bm, be, b_sign
    else:
        big_m, big_e, big_s = bm, be, b_sign
        sm_m, sm_e, sm_s = am, ae, a_sign

    d = big_e - sm_e
    if d >= bits:
        sm_aligned = 0
        # Mandatory +1 ULP sticky bit when right-shifting non-zero mantissa by d >= 64*L
        sticky = 0 if omit_sticky_mutant else 1
    else:
        sm_aligned = sm_m >> d
        dropped = sm_m & ((1 << d) - 1) if d > 0 else 0
        sticky = 1 if dropped != 0 else 0

    err_exp = big_e
    if big_s == sm_s:
        m_sum = big_m + sm_aligned
        if m_sum >= (1 << bits):
            lsb = m_sum & 1
            m_out = m_sum >> 1
            e_out = big_e + 1
            if e_out > E_MAX:
                return dball_trapped(L)
            err_flag = 1 if (lsb != 0 or sticky != 0) else 0
            err_exp = e_out
        else:
            m_out = m_sum
            e_out = big_e
            err_flag = sticky
        out_sign = big_s
    else:
        m_out = big_m - sm_aligned
        e_out = big_e
        err_flag = sticky
        out_sign = big_s if m_out != 0 else 0
        if m_out == 0:
            e_out = 0

    if err_flag != 0:
        r_m, e_r, r_trap = _rad_add(r_m, e_r, 1, err_exp)
        if r_trap and not omit_trap_prop_mutant:
            return dball_trapped(L)

    m_out, e_out = _norm_center(L, m_out, e_out)
    if m_out == 0:
        out_sign = 0
        e_out = 0
    if not _exp_valid(e_out) or not _exp_valid(e_r):
        if not omit_trap_prop_mutant:
            return dball_trapped(L)
    return DBall(L=L, sign=out_sign, trap=0, e_m=e_out, m=m_out, e_r=e_r, r_m=r_m)


def dball_sub(
    a: DBall,
    b: DBall,
    *,
    omit_sticky_mutant: bool = False,
    omit_trap_prop_mutant: bool = False,
) -> DBall:
    """Exact outward-rounded `DBall<L>` subtraction `a - b`."""
    return dball_add(
        a,
        dball_neg(b, omit_trap_prop_mutant=omit_trap_prop_mutant),
        omit_sticky_mutant=omit_sticky_mutant,
        omit_trap_prop_mutant=omit_trap_prop_mutant,
    )


def dball_mul(
    a: DBall,
    b: DBall,
    *,
    omit_trap_prop_mutant: bool = False,
) -> DBall:
    """Exact outward-rounded `DBall<L>` multiplication."""
    if a.L != b.L:
        return dball_trapped(a.L)
    L = a.L
    if _is_trapped(a, omit_trap_prop_mutant=omit_trap_prop_mutant) or _is_trapped(
        b, omit_trap_prop_mutant=omit_trap_prop_mutant
    ):
        return dball_trapped(L)
    bits = 64 * L
    p = a.m * b.m
    r_m, e_r = 0, 0

    if p == 0:
        m_out, e_out, out_sign = 0, 0, 0
    else:
        out_sign = a.sign ^ b.sign
        e_p = a.e_m + b.e_m
        bl = p.bit_length()
        c_err_m, c_err_e = 0, 0
        if bl > bits:
            sh = bl - bits
            m_out = p >> sh
            rem = p & ((1 << sh) - 1)
            e_out = e_p + sh
            if rem != 0:
                c_err_m, c_err_e = 1, e_out
        else:
            m_out = p
            e_out = e_p
        if e_out > E_MAX:
            return dball_trapped(L)
        if e_out < -E_MAX:
            d = (-E_MAX) - e_out
            if d >= bits:
                m_out, e_out, out_sign = 0, 0, 0
                c_err_m, c_err_e = 1, -E_MAX
            else:
                dropped = m_out & ((1 << d) - 1)
                m_out >>= d
                e_out = -E_MAX
                if dropped != 0 or c_err_m != 0:
                    c_err_m, c_err_e = 1, -E_MAX
        if c_err_m != 0:
            r_m, e_r, rt = _rad_add(r_m, e_r, c_err_m, c_err_e)
            if rt:
                return dball_trapped(L)

    # Add |c_a|*r_b + |c_b|*r_a + r_a*r_b outward-rounded
    for mag_val, exp_val in (
        (a.m * b.r_m, a.e_m + b.e_r),
        (b.m * a.r_m, b.e_m + a.e_r),
        (a.r_m * b.r_m, a.e_r + b.e_r),
    ):
        if mag_val != 0:
            tm, te, tt = _rad_from_big(mag_val, exp_val)
            if tt:
                return dball_trapped(L)
            r_m, e_r, rt = _rad_add(r_m, e_r, tm, te)
            if rt:
                return dball_trapped(L)

    m_out, e_out = _norm_center(L, m_out, e_out)
    if m_out == 0:
        out_sign, e_out = 0, 0
    if not _exp_valid(e_out) or not _exp_valid(e_r):
        return dball_trapped(L)
    return DBall(L=L, sign=out_sign, trap=0, e_m=e_out, m=m_out, e_r=e_r, r_m=r_m)


def _abs_lower_bound(b: DBall) -> Optional[Tuple[int, int]]:
    """Compute exact positive lower bound `(bm, be)` with `0 < bm * 2^be <= |c_b| - r_b`, else None."""
    if b.m == 0:
        return None
    if b.r_m == 0:
        return (b.m, b.e_m)
    if dball_contains_zero(b):
        return None
    # Strictly |c_b| > r_b. Align into <= 64*L + 128 bits, rounding r_b UP!
    top_c = b.e_m + b.m.bit_length()
    top_r = b.e_r + b.r_m.bit_length()
    if top_c - top_r >= 64 * b.L + 70:
        # r_b < 2^{top_c - 64L - 70} <= (b.m * 2^{b.e_m}) * 2^{-64L - 69}; subtract 1 ULP at b.e_m!
        # Wait: if b.m == 1, scale up by 2 first so b.m - 1 > 0
        m2 = b.m << 2
        e2 = b.e_m - 2
        return (m2 - 1, e2)
    # Moderate exponent gap: compute exact aligned difference
    e_lo = b.e_m if b.e_m < b.e_r else b.e_r
    c_al = b.m << (b.e_m - e_lo)
    r_al = b.r_m << (b.e_r - e_lo)
    diff = c_al - r_al
    if diff <= 0:
        return None
    # Compress diff downward if wider than 128 bits (strictly lower bound by truncating!)
    bl = diff.bit_length()
    if bl > 128:
        sh = bl - 128
        diff >>= sh
        e_lo += sh
    return (diff, e_lo)


def _div_ceil_rad(num_m: int, num_e: int, den_m: int, den_e: int) -> Tuple[int, int, int]:
    """Compute strict upper bound `(r_m, e_r, trap)` on `(num_m * 2^num_e) / (den_m * 2^den_e)`."""
    if num_m == 0:
        return (0, 0, 0)
    bl_n = num_m.bit_length()
    bl_d = den_m.bit_length()
    sh = 64 + bl_d - bl_n
    if sh >= 0:
        n_s = num_m << sh
        d_s = den_m
        exp = num_e - den_e - sh
    else:
        n_s = num_m
        d_s = den_m << (-sh)
        exp = num_e - den_e - sh
    q = (n_s + d_s - 1) // d_s
    return _rad_from_big(q, exp)


def dball_div(
    a: DBall,
    b: DBall,
    *,
    omit_trap_prop_mutant: bool = False,
) -> DBall:
    """Exact outward-rounded `DBall<L>` division `a / b`, trapping on `0 in b`."""
    if a.L != b.L:
        return dball_trapped(a.L)
    L = a.L
    if _is_trapped(a, omit_trap_prop_mutant=omit_trap_prop_mutant) or _is_trapped(
        b, omit_trap_prop_mutant=omit_trap_prop_mutant
    ):
        return dball_trapped(L)
    b_lo = _abs_lower_bound(b)
    if b_lo is None:
        return dball_trapped(L)
    b_min_m, b_min_e = b_lo
    bits = 64 * L

    # Term 1: r_a / b_min
    r_m, e_r, rt = _div_ceil_rad(a.r_m, a.e_r, b_min_m, b_min_e)
    if rt:
        return dball_trapped(L)

    if a.m == 0:
        return DBall(L=L, sign=0, trap=0, e_m=0, m=0, e_r=e_r, r_m=r_m)

    out_sign = a.sign ^ b.sign
    bl_a = a.m.bit_length()
    bl_b = b.m.bit_length()
    sh = bits + bl_b - bl_a
    if sh >= 0:
        q, rem = divmod(a.m << sh, b.m)
        e_q = a.e_m - b.e_m - sh
    else:
        q, rem = divmod(a.m, b.m << (-sh))
        e_q = a.e_m - b.e_m - sh
    while q >= (1 << bits):
        rem_b = q & 1
        q >>= 1
        e_q += 1
        if rem_b:
            rem = 1

    # Upper bound on |c_a / c_b| is (q + (1 if rem else 0)) * 2^{e_q}
    q_up = q + (1 if rem != 0 else 0)
    # Term 2: (|c_a| / |c_b|) * (r_b / b_min) <= (q_up * r_b * 2^{e_q + e_{r,b}}) / (b_min_m * 2^{b_min_e})
    if b.r_m != 0:
        t2_m, t2_e, t2_t = _div_ceil_rad(q_up * b.r_m, e_q + b.e_r, b_min_m, b_min_e)
        if t2_t:
            return dball_trapped(L)
        r_m, e_r, rt = _rad_add(r_m, e_r, t2_m, t2_e)
        if rt:
            return dball_trapped(L)

    # Center clamping & truncation error Term 3
    if e_q > E_MAX:
        return dball_trapped(L)
    c_err_m, c_err_e = (1, e_q) if rem != 0 else (0, 0)
    if e_q < -E_MAX:
        d = (-E_MAX) - e_q
        if d >= bits:
            q, e_q, out_sign = 0, 0, 0
            c_err_m, c_err_e = 1, -E_MAX
        else:
            dropped = q & ((1 << d) - 1)
            q >>= d
            e_q = -E_MAX
            if dropped != 0 or rem != 0:
                c_err_m, c_err_e = 1, -E_MAX
    if c_err_m != 0:
        r_m, e_r, rt = _rad_add(r_m, e_r, c_err_m, c_err_e)
        if rt:
            return dball_trapped(L)

    q, e_q = _norm_center(L, q, e_q)
    if q == 0:
        out_sign, e_q = 0, 0
    if not _exp_valid(e_q) or not _exp_valid(e_r):
        return dball_trapped(L)
    return DBall(L=L, sign=out_sign, trap=0, e_m=e_q, m=q, e_r=e_r, r_m=r_m)


# ---------------------------------------------------------------------------
# `TaylorZonoModel` Polynomial & Zonotope Enclosure Evaluation
# ---------------------------------------------------------------------------

class TaylorZonoModel(NamedTuple):
    """Exact pure-integer `DBall<L>` Taylor/Zonotope model over `x`."""

    L: int
    coeffs: Tuple[DBall, ...]        # c_0, c_1, ..., c_d
    rem_bound: DBall                 # remainder enclosure (added outward)
    generators: Tuple[DBall, ...] = ()  # optional zonotope generators g_i * eps_i (eps_i in [-1, 1])

    def eval_poly(self, x: DBall, *, omit_trap_prop_mutant: bool = False) -> DBall:
        """Evaluate `sum_{k=0}^d coeffs[k] * x^k + rem_bound` via Horner's rule."""
        if not self.coeffs:
            return dball_trapped(self.L)
        if _is_trapped(x, omit_trap_prop_mutant=omit_trap_prop_mutant) or _is_trapped(
            self.rem_bound, omit_trap_prop_mutant=omit_trap_prop_mutant
        ):
            return dball_trapped(self.L)
        acc = self.coeffs[-1]
        if _is_trapped(acc, omit_trap_prop_mutant=omit_trap_prop_mutant):
            return dball_trapped(self.L)
        for k in range(len(self.coeffs) - 2, -1, -1):
            acc = dball_mul(acc, x, omit_trap_prop_mutant=omit_trap_prop_mutant)
            acc = dball_add(acc, self.coeffs[k], omit_trap_prop_mutant=omit_trap_prop_mutant)
        acc = dball_add(acc, self.rem_bound, omit_trap_prop_mutant=omit_trap_prop_mutant)
        # Include zonotope generator interval hull `+- sum |g_i|`
        for g in self.generators:
            if _is_trapped(g, omit_trap_prop_mutant=omit_trap_prop_mutant):
                return dball_trapped(self.L)
            # Symmetric ball centered at 0 with radius |c_g| + r_g
            cg_rm, cg_er, t1 = _rad_from_big(g.m, g.e_m)
            if t1:
                return dball_trapped(self.L)
            gr_m, gr_e, t2 = _rad_add(cg_rm, cg_er, g.r_m, g.e_r)
            if t2:
                return dball_trapped(self.L)
            sym_g = DBall(L=self.L, sign=0, trap=0, e_m=0, m=0, e_r=gr_e, r_m=gr_m)
            acc = dball_add(acc, sym_g, omit_trap_prop_mutant=omit_trap_prop_mutant)
        return acc


# ---------------------------------------------------------------------------
# Pure-Integer Rigorous Outward-Rounded Elementary Functions (`DBall<L>`)
# ---------------------------------------------------------------------------

def _isqrt(n: int) -> int:
    """Exact integer floor(sqrt(n)) via Newton iteration (zero math/float)."""
    if n < 0:
        raise ValueError("isqrt of negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + (n // x)) >> 1
        if y >= x:
            return x
        x = y


def dball_sqrt(a: DBall) -> DBall:
    """Exact outward-rounded `sqrt(a)`, trapping if `lower(a) < 0` or trapped."""
    if _is_trapped(a):
        return dball_trapped(a.L)
    L = a.L
    bits = 64 * L
    # Check lower(a) >= 0: c_a - r_a >= 0
    sa, ma, ea = _ball_center_term(a)
    if dyadic_sum_sign([(sa, ma, ea), (-1, a.r_m, a.e_r)]) < 0:
        return dball_trapped(L)
    if a.m == 0:
        # a = [0, 0] since lower(a) >= 0 and c == 0 => r == 0
        return DBall(L=L, sign=0, trap=0, e_m=0, m=0, e_r=0, r_m=0)

    # Center sqrt: align exponent to even value `2 * e_half` so scaled value has ~2*bits bits
    bl = a.m.bit_length()
    sh = 2 * bits - bl
    if (a.e_m - sh) & 1:
        sh += 1
    e_half = (a.e_m - sh) >> 1
    scaled = a.m << sh if sh >= 0 else (a.m >> (-sh))
    rem_shift = 0 if sh >= 0 else (a.m & ((1 << (-sh)) - 1))
    q = _isqrt(scaled)
    exact = (q * q == scaled) and (rem_shift == 0)
    # 0 <= sqrt(c_a) - q * 2^{e_half} < 1 * 2^{e_half} (when not exact)
    r_m, e_r = (1, e_half) if not exact else (0, 0)
    while q >= (1 << bits):
        lsb = q & 1
        q >>= 1
        e_half += 1
        if lsb or not exact:
            r_m, e_r = 1, e_half
            exact = False

    # Propagate input radius: for c >= r >= 0,
    # |sqrt(c + d) - sqrt(c)| <= |d| / sqrt(c)  (Wait: at c - r = 0, sqrt(c) - sqrt(0) = sqrt(c) = r / sqrt(c)!)
    # Check! For all 0 <= y, x: |sqrt(y) - sqrt(x)| = |y - x| / (sqrt(y) + sqrt(x)) <= |y - x| / sqrt(x)!
    # Since sqrt(c) >= q * 2^{e_half} > 0, |sqrt(c+d) - sqrt(c)| <= r_a / (q * 2^{e_half})!
    if a.r_m != 0:
        if q == 0:
            return dball_trapped(L)
        dr_m, dr_e, dt = _div_ceil_rad(a.r_m, a.e_r, q, e_half)
        if dt:
            return dball_trapped(L)
        r_m, e_r, rt = _rad_add(r_m, e_r, dr_m, dr_e)
        if rt:
            return dball_trapped(L)

    q, e_half = _norm_center(L, q, e_half)
    if not _exp_valid(e_half) or not _exp_valid(e_r):
        return dball_trapped(L)
    return DBall(L=L, sign=0, trap=0, e_m=e_half, m=q, e_r=e_r, r_m=r_m)


_LN2_CACHE: Dict[int, DBall] = {}
_PI_CACHE: Dict[int, DBall] = {}
_GAMMA_CACHE: Dict[int, DBall] = {}


def dball_ln2(L: int) -> DBall:
    """Certified pure-integer `DBall<L>` enclosure of `ln(2)` via `2 * atanh(1/3)`."""
    hit = _LN2_CACHE.get(L)
    if hit is not None:
        return hit
    # ln(2) = 2 * sum_{j=0}^{K-1} 1 / ((2j+1) * 9^j * 3)
    # Term j <= 1 / (3 * 9^j) => remainder <= (2/3) * (1/9^K) / (1 - 1/9) = (3/4) * 9^{-K} < 2^{-3.16*K}
    K = 24 + 24 * L  # L=4 -> K=120 -> err < 2^{-380}
    acc = dball_from_int(L, 0)
    p9 = 1
    for j in range(K):
        term = dball_from_rat(L, 2, (2 * j + 1) * 3 * p9)
        acc = dball_add(acc, term)
        p9 *= 9
    # Add rigorous upper bound on tail: 1 / 9^K
    tail = dball_from_rat(L, 1, p9)
    rm_t, er_t, _ = _rad_from_big(tail.m, tail.e_m)
    rm_t, er_t, _ = _rad_add(rm_t, er_t, tail.r_m, tail.e_r)
    rm_f, er_f, _ = _rad_add(acc.r_m, acc.e_r, rm_t, er_t)
    res = DBall(L=L, sign=acc.sign, trap=acc.trap, e_m=acc.e_m, m=acc.m, e_r=er_f, r_m=rm_f)
    _LN2_CACHE[L] = res
    return res


def _dball_atan_small(L: int, x: DBall) -> DBall:
    """Certified `atan(x)` for `|x| <= 1/4` via alternating Taylor series."""
    if _is_trapped(x):
        return dball_trapped(L)
    # |x| <= 1/4 => |x|^{2K+1}/(2K+1) <= 2^{-4K-2}
    K = 18 + 18 * L
    x2 = dball_mul(x, x)
    acc = dball_from_int(L, 0)
    xp = x
    for j in range(K):
        denom = dball_from_int(L, 2 * j + 1)
        term = dball_div(xp, denom)
        if j & 1:
            acc = dball_sub(acc, term)
        else:
            acc = dball_add(acc, term)
        xp = dball_mul(xp, x2)
    # Remainder bounded by |xp| / (2K + 1) <= |xp| (upper bound on |c| + r)
    rem_r_m, rem_e_r, t1 = _rad_from_big(xp.m, xp.e_m)
    if t1:
        return dball_trapped(L)
    rem_r_m, rem_e_r, t2 = _rad_add(rem_r_m, rem_e_r, xp.r_m, xp.e_r)
    if t2:
        return dball_trapped(L)
    rm_f, er_f, t3 = _rad_add(acc.r_m, acc.e_r, rem_r_m, rem_e_r)
    if t3:
        return dball_trapped(L)
    return DBall(L=L, sign=acc.sign, trap=acc.trap, e_m=acc.e_m, m=acc.m, e_r=er_f, r_m=rm_f)


def dball_atan(x: DBall) -> DBall:
    """Certified pure-integer `DBall<L>` enclosure of `atan(x)` via half-angle reduction."""
    if _is_trapped(x):
        return dball_trapped(x.L)
    L = x.L
    cur = x
    scale = 0
    quarter = dball_from_dyadic(L, 1, -2)
    neg_quarter = dball_neg(quarter)
    one = dball_from_int(L, 1)
    # Reduce via atan(t) = 2 * atan(t / (1 + sqrt(1 + t^2))) until cur subseteq [-1/4, 1/4]
    while not (dball_le_cert(neg_quarter, cur) and dball_le_cert(cur, quarter)):
        cur = dball_div(cur, dball_add(one, dball_sqrt(dball_add(one, dball_mul(cur, cur)))))
        scale += 1
        if scale > 40:
            return dball_trapped(L)
    res = _dball_atan_small(L, cur)
    if scale > 0:
        res = dball_mul(res, dball_from_dyadic(L, 1, scale))
    return res


def dball_pi(L: int) -> DBall:
    """Certified pure-integer `DBall<L>` enclosure of `pi` via Machin's formula."""
    hit = _PI_CACHE.get(L)
    if hit is not None:
        return hit
    t1 = dball_mul(dball_from_int(L, 16), _dball_atan_small(L, dball_from_rat(L, 1, 5)))
    t2 = dball_mul(dball_from_int(L, 4), _dball_atan_small(L, dball_from_rat(L, 1, 239)))
    res = dball_sub(t1, t2)
    _PI_CACHE[L] = res
    return res


def _dball_exp_small(L: int, r: DBall) -> DBall:
    """Certified `exp(r)` for `|r| <= 1/2` via Taylor series + exact Lagrange bound."""
    if _is_trapped(r):
        return dball_trapped(L)
    # |r| <= 1/2 => |r|^N / N! <= 2^{-N} / N! (at N = 40 + 18*L: L=4 -> N=112 -> < 2^{-700}!)
    N = 32 + 16 * L
    acc = dball_from_int(L, 1)
    term = dball_from_int(L, 1)
    for k in range(1, N):
        term = dball_div(dball_mul(term, r), dball_from_int(L, k))
        acc = dball_add(acc, term)
    # Lagrange remainder <= e^{1/2} * |r|^N / N! <= 2 * |term| * |r| / N <= 2 * |term|
    rm_t, er_t, t1 = _rad_from_big(term.m, term.e_m)
    if t1:
        return dball_trapped(L)
    rm_t, er_t, t2 = _rad_add(rm_t, er_t, term.r_m, term.e_r)
    if t2:
        return dball_trapped(L)
    # Multiply remainder bound by 2 (bump exponent by +1)
    rm_t, er_t, t3 = _rad_from_big(rm_t, er_t + 1)
    if t3:
        return dball_trapped(L)
    rm_f, er_f, t4 = _rad_add(acc.r_m, acc.e_r, rm_t, er_t)
    if t4:
        return dball_trapped(L)
    return DBall(L=L, sign=acc.sign, trap=acc.trap, e_m=acc.e_m, m=acc.m, e_r=er_f, r_m=rm_f)


def dball_exp(x: DBall) -> DBall:
    """Certified pure-integer `DBall<L>` enclosure of `exp(x)` via `2^k * exp(x - k ln 2)`."""
    if _is_trapped(x):
        return dball_trapped(x.L)
    L = x.L
    # Compute integer k = round(c_x / ln 2) using approximate rational 1/ln(2) ~ 1442695/1000000
    if x.m == 0:
        k = 0
    else:
        # Rough integer approximation to center c_x:
        top = x.e_m + x.m.bit_length()
        if top > 26:
            return dball_trapped(L)  # exp(2^26) overflows E_MAX = 2^28
        if top < -2:
            k = 0
        else:
            # Shift x.m to get floor(|c_x| * 2^16)
            sh = x.e_m + 16
            scaled = (x.m << sh) if sh >= 0 else (x.m >> (-sh))
            k_mag = (scaled * 94548 + (1 << 31)) >> 32  # 94548 / 2^16 ~ 1.442688 ~ 1/ln(2)
            k = -k_mag if x.sign else k_mag
    ln2 = dball_ln2(L)
    r = dball_sub(x, dball_mul(dball_from_int(L, k), ln2))
    # Halve r repeatedly until r subseteq [-1/2, 1/2], then square back!
    half = dball_from_dyadic(L, 1, -1)
    neg_half = dball_neg(half)
    halvings = 0
    while not (dball_le_cert(neg_half, r) and dball_le_cert(r, half)):
        r = dball_mul(r, half)
        halvings += 1
        if halvings > 30:
            return dball_trapped(L)
    res = _dball_exp_small(L, r)
    for _ in range(halvings):
        res = dball_mul(res, res)
    if k != 0:
        res = dball_mul(res, dball_from_dyadic(L, 1, k))
    return res


def dball_cosh(x: DBall) -> DBall:
    """Certified pure-integer `DBall<L>` enclosure of `cosh(x) = (exp(x) + exp(-x)) / 2`."""
    if _is_trapped(x):
        return dball_trapped(x.L)
    half = dball_from_dyadic(x.L, 1, -1)
    return dball_mul(dball_add(dball_exp(x), dball_exp(dball_neg(x))), half)


def dball_ln(x: DBall) -> DBall:
    """Certified pure-integer `DBall<L>` enclosure of `ln(x)`, trapping if `lower(x) <= 0`."""
    if _is_trapped(x):
        return dball_trapped(x.L)
    L = x.L
    zero = dball_from_int(L, 0)
    if not dball_lt_cert(zero, x):
        return dball_trapped(L)
    # Reduce x = m * 2^k so m's center is in [3/4, 3/2]
    k = x.e_m + x.m.bit_length() - 1
    # Check if m = x * 2^{-k} has center > 3/2 -> bump k += 1
    m = dball_mul(x, dball_from_dyadic(L, 1, -k))
    three_halves = dball_from_dyadic(L, 3, -1)
    if dball_lt_cert(three_halves, DBall(L=L, sign=m.sign, trap=0, e_m=m.e_m, m=m.m, e_r=0, r_m=0)):
        k += 1
        m = dball_mul(x, dball_from_dyadic(L, 1, -k))
    one = dball_from_int(L, 1)
    t = dball_div(dball_sub(m, one), dball_add(m, one))
    # Require |t| <= 1/2 (always true for tight balls in [3/4, 3/2], else use sqrt reduction!)
    half = dball_from_dyadic(L, 1, -1)
    neg_half = dball_neg(half)
    sq_steps = 0
    while not (dball_le_cert(neg_half, t) and dball_le_cert(t, half)):
        m = dball_sqrt(m)
        t = dball_div(dball_sub(m, one), dball_add(m, one))
        sq_steps += 1
        if sq_steps > 20:
            return dball_trapped(L)
    # Ensure |t| <= 1/4 for rapid convergence (at most 1 sqrt step)
    quarter = dball_from_dyadic(L, 1, -2)
    neg_quarter = dball_neg(quarter)
    while not (dball_le_cert(neg_quarter, t) and dball_le_cert(t, quarter)):
        m = dball_sqrt(m)
        t = dball_div(dball_sub(m, one), dball_add(m, one))
        sq_steps += 1
        if sq_steps > 24:
            return dball_trapped(L)

    # ln(m) = 2 * sum_{j=0}^{K-1} t^{2j+1} / (2j+1), |t| <= 1/4 => tail <= 2 * |t|^{2K+1} / (1 - 1/16) <= 3 * |t|^{2K+1}
    K = 18 + 18 * L
    t2 = dball_mul(t, t)
    acc = dball_from_int(L, 0)
    tp = t
    for j in range(K):
        term = dball_div(tp, dball_from_int(L, 2 * j + 1))
        acc = dball_add(acc, term)
        tp = dball_mul(tp, t2)
    res = dball_mul(acc, dball_from_int(L, 2))
    # Add rigorous tail bound: 3 * (|c(tp)| + r(tp))
    rem_m, rem_e, t1 = _rad_from_big(tp.m * 3, tp.e_m)
    if t1:
        return dball_trapped(L)
    rem_r, rem_re, t2 = _rad_from_big(tp.r_m * 3, tp.e_r)
    if t2:
        return dball_trapped(L)
    tot_r, tot_e, t3 = _rad_add(rem_m, rem_e, rem_r, rem_re)
    if t3:
        return dball_trapped(L)
    rf, ef, t4 = _rad_add(res.r_m, res.e_r, tot_r, tot_e)
    if t4:
        return dball_trapped(L)
    res = DBall(L=L, sign=res.sign, trap=res.trap, e_m=res.e_m, m=res.m, e_r=ef, r_m=rf)
    if sq_steps > 0:
        res = dball_mul(res, dball_from_dyadic(L, 1, sq_steps))
    if k != 0:
        res = dball_add(res, dball_mul(dball_from_int(L, k), dball_ln2(L)))
    return res


def _gcd(a: int, b: int) -> int:
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def _bernoulli_even_rationals(max_k: int) -> List[Tuple[int, int]]:
    """Compute exact reduced rationals B_{2k} = (num, den) for k = 1..max_k via Akiyama-Tanigawa."""
    n_max = 2 * max_k
    # A[m] = (num, den)
    a_num = [1] * (n_max + 1)
    a_den = [m + 1 for m in range(n_max + 1)]
    out: List[Tuple[int, int]] = []
    for m in range(n_max + 1):
        for j in range(m, 0, -1):
            # A[j-1] = j * (A[j-1] - A[j])
            n1, d1 = a_num[j - 1], a_den[j - 1]
            n2, d2 = a_num[j], a_den[j]
            num = j * (n1 * d2 - n2 * d1)
            den = d1 * d2
            g = _gcd(num, den)
            a_num[j - 1] = num // g
            a_den[j - 1] = den // g
        if m >= 2 and (m & 1) == 0:
            out.append((a_num[0], a_den[0]))
    return out


def dball_gamma_euler(L: int) -> DBall:
    """Certified pure-integer `DBall<L>` enclosure of Euler-Mascheroni `gamma` via Euler-Maclaurin."""
    hit = _GAMMA_CACHE.get(L)
    if hit is not None:
        return hit
    # gamma = H_M - ln(M) - 1/(2M) + sum_{k=1}^K B_{2k} / (2k * M^{2k}) + R_K(M)
    # Exact alternating remainder bound: |R_K(M)| <= |B_{2K+2}| / ((2K+2) * M^{2K+2}).
    M = 128  # 2^7 -> ln(128) = 7 * ln(2) exact!
    K = 18   # |B_38| / (38 * 128^38) < 2^{-220}
    h_acc = dball_from_int(L, 0)
    for j in range(1, M + 1):
        h_acc = dball_add(h_acc, dball_from_rat(L, 1, j))
    ln_m = dball_mul(dball_from_int(L, 7), dball_ln2(L))
    acc = dball_sub(dball_sub(h_acc, ln_m), dball_from_rat(L, 1, 2 * M))
    berns = _bernoulli_even_rationals(K + 1)
    m_pow = M * M
    for k in range(1, K + 1):
        b_num, b_den = berns[k - 1]
        term = dball_from_rat(L, b_num, b_den * (2 * k) * m_pow)
        acc = dball_add(acc, term)
        m_pow *= M * M
    # Rigorous remainder bound from first omitted term k = K + 1
    b_rem_n, b_rem_d = berns[K]
    b_rem_abs = -b_rem_n if b_rem_n < 0 else b_rem_n
    rem_ball = dball_from_rat(L, b_rem_abs, b_rem_d * (2 * K + 2) * m_pow)
    rm_t, er_t, _ = _rad_from_big(rem_ball.m, rem_ball.e_m)
    rm_t, er_t, _ = _rad_add(rm_t, er_t, rem_ball.r_m, rem_ball.e_r)
    rm_f, er_f, _ = _rad_add(acc.r_m, acc.e_r, rm_t, er_t)
    res = DBall(L=L, sign=acc.sign, trap=acc.trap, e_m=acc.e_m, m=acc.m, e_r=er_f, r_m=rm_f)
    _GAMMA_CACHE[L] = res
    return res


# ---------------------------------------------------------------------------
# Exact `SilVM-0` Bytecode Engine for `DBall<L>` (`L in {1, 2, 4, 8}`)
# ---------------------------------------------------------------------------
# Scratch memory layout for `assemble_dball_add_sub_prog(L)` (total 64 u64 words):
#   mem[0 .. L+1]     : Output DBall<L> (w0, r_m, m[0..L-1])
#   mem[16]           : op_code
#   mem[17]           : a_em (i64),  mem[18]: a_er (i64), mem[19]: a_sign, mem[20]: a_rm
#   mem[21]           : b_em (i64),  mem[22]: b_er (i64), mem[23]: b_sign, mem[24]: b_rm
#   mem[25]           : out_rm,      mem[26]: out_er (i64)
#   mem[27]           : out_em (i64), mem[28]: out_sign, mem[29]: err_flag, mem[30]: err_exp
#   mem[32 .. 32+L-1] : a_m[0..L-1] (normalized)
#   mem[40 .. 40+L-1] : b_m[0..L-1] (normalized)
#   mem[48 .. 48+L-1] : sm_aligned[0..L-1]
#   mem[56 .. 56+L-1] : out_m[0..L-1]

SILVM_DBALL_MEM_WORDS: int = 112
SILVM_ALU_MEM_WORDS: int = 256


def _emit_load_mem_const(a: S.SilVMAssembler, rd: str, addr: int, r_addr: str) -> None:
    a.movi(r_addr, addr)
    a.load_mem(rd, r_addr)


def _emit_store_mem_const(a: S.SilVMAssembler, addr: int, val_reg: str, r_addr: str) -> None:
    a.movi(r_addr, addr)
    a.store_mem(r_addr, val_reg)


def _emit_unpack_i30_and_validate(
    a: S.SilVMAssembler,
    r_raw30: str,
    r_out: str,
    r_tmp1: str,
    r_tmp2: str,
    trap_label: str,
    *,
    sign_extend: bool = True,
    check_bounds: bool = True,
) -> None:
    """Decode `r_raw30` (low 30 bits) to signed i64 in `r_out`, branching to `trap_label` if `|e| > 2^28`."""
    if sign_extend:
        a.movi(r_tmp1, 29)
        a.shr(r_tmp1, r_raw30, r_tmp1)
        a.mov64(r_tmp2, 0xFFFFFFFFC0000000, r_out)
        a.movi(r_out, 0)
        a.cmov(r_tmp1, r_tmp1, r_tmp2, r_out)
        a.bit_or(r_out, r_raw30, r_tmp1)
    else:
        a.movi(r_tmp1, 0)
        a.bit_or(r_out, r_raw30, r_tmp1)

    if check_bounds:
        # Valid iff (e + 2^28) < (2^29 + 1) unsigned!
        a.movi(r_tmp1, E_MAX)
        a.movi(r_tmp2, 0)
        a.add_carry(r_tmp1, r_tmp2, r_out, r_tmp1, r_tmp2)
        a.movi(r_tmp2, (E_MAX << 1) + 1)
        a.lt(r_tmp1, r_tmp1, r_tmp2)
        a.movi(r_tmp2, 1)
        a.bit_xor(r_tmp1, r_tmp1, r_tmp2)
        a.br_if(r_tmp1, trap_label)


def _emit_norm_limbs(
    a: S.SilVMAssembler,
    base_addr: int,
    em_addr: int,
    sign_addr: int,
    L: int,
    tag: str,
) -> None:
    """Losslessly left-normalize `mem[base_addr .. base_addr+L-1]` down to `e_m >= -E_MAX`."""
    # r1=idx, r2=limb, r3=lz, r4=sh, r5=word_sh, r6=bit_sh, r7=inv_bit_sh, r8..r11=temps
    # Find highest nonzero limb (top-down from L-1 down to 0)
    a.movi("r3", 64 * L)
    for idx in range(L - 1, -1, -1):
        _emit_load_mem_const(a, "r2", base_addr + idx, "r14")
        a.br_if("r2", f"{tag}_nz_{idx}")
    # All zero -> canonicalize sign = 0, e_m = 0
    a.movi("r2", 0)
    _emit_store_mem_const(a, em_addr, "r2", "r14")
    _emit_store_mem_const(a, sign_addr, "r2", "r14")
    a.movi("r1", 1)
    a.br_if("r1", f"{tag}_done")

    for idx in range(L - 1, -1, -1):
        a.label(f"{tag}_nz_{idx}")
        a.clz64("r3", "r2")
        if L - 1 - idx > 0:
            a.movi("r8", 64 * (L - 1 - idx))
            a.movi("r9", 0)
            a.add_carry("r3", "r10", "r3", "r8", "r9")
        a.movi("r1", 1)
        a.br_if("r1", f"{tag}_have_lz")

    a.label(f"{tag}_have_lz")
    # If lz == 0 -> done
    a.movi("r8", 0)
    a.eq("r9", "r3", "r8")
    a.br_if("r9", f"{tag}_done")

    # avail = e_m + E_MAX (unsigned >= 0)
    _emit_load_mem_const(a, "r8", em_addr, "r14")
    a.movi("r9", E_MAX)
    a.movi("r10", 0)
    a.add_carry("r11", "r12", "r8", "r9", "r10")  # r11 = avail
    a.lt("r9", "r3", "r11")
    a.cmov("r4", "r9", "r3", "r11")  # r4 = sh = min(lz, avail)
    a.movi("r9", 0)
    a.eq("r10", "r4", "r9")
    a.br_if("r10", f"{tag}_done")

    # e_m = e_m - sh
    a.movi("r10", 0)
    a.sub_borrow("r8", "r12", "r8", "r4", "r10")
    _emit_store_mem_const(a, em_addr, "r8", "r14")

    # word_sh = sh >> 6, bit_sh = sh & 63, inv_bit = 64 - bit_sh
    a.movi("r9", 6)
    a.shr("r5", "r4", "r9")
    a.movi("r9", 63)
    a.bit_and("r6", "r4", "r9")
    a.movi("r9", 64)
    a.movi("r10", 0)
    a.sub_borrow("r7", "r12", "r9", "r6", "r10")

    # Left shift in-place top-down: for dst = L-1 down to 0
    # new[dst] = (src[dst - word_sh] << bit_sh) | (src[dst - word_sh - 1] >> inv_bit)
    # Note: SilVM-0 shr(x, 64) == 0 automatically when bit_sh == 0 (inv_bit == 64)!
    for dst in range(L - 1, -1, -1):
        # Compute lo_val = (dst >= word_sh) ? mem[base + dst - word_sh] : 0
        a.movi("r8", dst)
        a.lt("r9", "r8", "r5")  # 1 if dst < word_sh
        a.movi("r10", 0)
        a.sub_borrow("r11", "r12", "r8", "r5", "r10")  # dst - word_sh
        a.movi("r10", base_addr)
        a.movi("r12", 0)
        a.add_carry("r11", "r13", "r11", "r10", "r12")
        a.cmov("r11", "r9", "r10", "r11")  # safe in-bounds addr when out of range
        a.load_mem("r2", "r11")
        a.movi("r10", 0)
        a.cmov("r2", "r9", "r10", "r2")
        a.shl("r2", "r2", "r6")  # part_hi

        # prev_val = (dst >= word_sh + 1) ? mem[base + dst - word_sh - 1] : 0
        a.movi("r10", 1)
        a.movi("r12", 0)
        a.add_carry("r13", "r14", "r5", "r10", "r12")  # word_sh + 1
        a.lt("r9", "r8", "r13")  # 1 if dst < word_sh + 1
        a.sub_borrow("r11", "r12", "r8", "r13", "r12")  # dst - word_sh - 1
        a.movi("r10", base_addr)
        a.movi("r12", 0)
        a.add_carry("r11", "r14", "r11", "r10", "r12")
        a.cmov("r11", "r9", "r10", "r11")
        a.load_mem("r13", "r11")
        a.movi("r10", 0)
        a.cmov("r13", "r9", "r10", "r13")
        a.shr("r13", "r13", "r7")  # shr by 64 yields 0 cleanly!

        a.bit_or("r2", "r2", "r13")
        _emit_store_mem_const(a, base_addr + dst, "r2", "r14")

    a.label(f"{tag}_done")


def _emit_rad_add_inline(
    a: S.SilVMAssembler,
    r1_reg: str,
    e1_reg: str,
    r2_reg: str,
    e2_reg: str,
    out_r_reg: str,
    out_e_reg: str,
    trap_label: str,
    tag: str,
    *,
    check_overflow_trap: bool = True,
) -> None:
    """Outward-rounded exact `rad_add(r1*2^e1, r2*2^e2)` -> `(out_r_reg, out_e_reg)`.

    Uses scratch registers r8, r9, r10, r11, r12, r13, r14, r15 (caller inputs in r1..r7).
    """
    # If r1 == 0 -> copy (r2, e2)
    a.movi("r8", 0)
    a.eq("r9", r1_reg, "r8")
    a.br_if("r9", f"{tag}_r1_zero")
    # If r2 == 0 -> copy (r1, e1)
    a.eq("r9", r2_reg, "r8")
    a.br_if("r9", f"{tag}_r2_zero")

    # Order so (r8=r_hi, r9=e_hi) has e_hi >= e_lo (r10=r_lo, r11=e_lo)
    # Signed compare via (e + E_MAX) unsigned!
    a.movi("r12", E_MAX)
    a.movi("r13", 0)
    a.add_carry("r14", "r15", e1_reg, "r12", "r13")
    a.add_carry("r15", "r13", e2_reg, "r12", "r13")
    a.lt("r12", "r14", "r15")  # 1 if e1 < e2
    a.cmov("r8", "r12", r2_reg, r1_reg)   # r_hi
    a.cmov("r9", "r12", e2_reg, e1_reg)   # e_hi
    a.cmov("r10", "r12", r1_reg, r2_reg)  # r_lo
    a.cmov("r11", "r12", e1_reg, e2_reg)  # e_lo

    # d = e_hi - e_lo (unsigned >= 0)
    a.movi("r13", 0)
    a.sub_borrow("r12", "r14", "r9", "r11", "r13")  # r12 = d
    a.movi("r14", 64)
    a.lt("r15", "r12", "r14")  # 1 if d < 64
    a.br_if("r15", f"{tag}_small_d")

    # d >= 64 and r_lo > 0 -> +1 ULP sticky bit!
    a.movi("r13", 1)
    a.movi("r14", 0)
    a.add_carry(out_r_reg, "r15", "r8", "r13", "r14")  # r_hi + 1, carry in r15
    a.movi("r14", 0)
    a.add_carry(out_e_reg, "r13", "r9", "r15", "r14")  # e_hi + carry
    a.mov64("r13", 1 << 63, "r14")
    a.cmov(out_r_reg, "r15", "r13", out_r_reg)
    a.movi("r14", 1)
    a.br_if("r14", f"{tag}_check_ov")

    a.label(f"{tag}_small_d")
    # 0 <= d < 64: r_lo_hi = r_lo >> d; sticky = (d > 0 && (r_lo << (64 - d)) != 0) ? 1 : 0
    a.shr("r13", "r10", "r12")  # r13 = r_lo_hi
    a.movi("r14", 64)
    a.movi("r15", 0)
    a.sub_borrow("r14", "r15", "r14", "r12", "r15")  # 64 - d (== 64 when d == 0 -> shl yields 0!)
    a.shl("r14", "r10", "r14")  # nonzero iff d > 0 and dropped bits != 0!
    a.movi("r15", 0)
    a.eq("r15", "r14", "r15")   # 1 if dropped == 0
    a.movi("r14", 1)
    a.bit_xor("r14", "r15", "r14")  # r14 = sticky in {0, 1}

    # s = r_hi + r_lo_hi + sticky (use ADD_CARRY with cin = sticky!)
    a.add_carry(out_r_reg, "r15", "r8", "r13", "r14")
    a.movi("r14", 0)
    a.bit_or(out_e_reg, "r9", "r14")
    a.eq("r13", "r15", "r14")
    a.br_if("r13", f"{tag}_check_ov")

    # Carry-out (r15 == 1): s = 2^64 + out_r_reg
    # r_out = (1 << 63) + (out_r_reg >> 1) + (out_r_reg & 1), e_out = e_hi + 1
    a.movi("r13", 1)
    a.bit_and("r14", out_r_reg, "r13")   # rem0
    a.shr(out_r_reg, out_r_reg, "r13")   # out_r >> 1
    a.mov64("r13", 1 << 63, "r12")
    a.bit_or(out_r_reg, out_r_reg, "r13")
    a.movi("r12", 0)
    a.add_carry(out_r_reg, "r15", out_r_reg, "r14", "r12")  # carry possible if out_r was all 1s
    a.movi("r13", 1)
    a.add_carry(out_e_reg, "r14", "r9", "r13", "r15")       # e_hi + 1 + extra_carry
    a.mov64("r13", 1 << 63, "r12")
    a.cmov(out_r_reg, "r15", "r13", out_r_reg)
    a.movi("r14", 1)
    a.br_if("r14", f"{tag}_check_ov")

    a.label(f"{tag}_r1_zero")
    a.movi("r8", 0)
    a.bit_or(out_r_reg, r2_reg, "r8")
    a.bit_or(out_e_reg, e2_reg, "r8")
    a.eq("r9", out_r_reg, "r8")
    a.cmov(out_e_reg, "r9", "r8", out_e_reg)
    a.movi("r14", 1)
    a.br_if("r14", f"{tag}_check_ov")

    a.label(f"{tag}_r2_zero")
    a.movi("r8", 0)
    a.bit_or(out_r_reg, r1_reg, "r8")
    a.bit_or(out_e_reg, e1_reg, "r8")

    a.label(f"{tag}_check_ov")
    if check_overflow_trap:
        a.movi("r12", E_MAX)
        a.movi("r13", 0)
        a.add_carry("r14", "r15", out_e_reg, "r12", "r13")
        a.movi("r12", (E_MAX << 1) + 1)
        a.lt("r14", "r14", "r12")
        a.movi("r12", 1)
        a.bit_xor("r14", "r14", "r12")
        a.br_if("r14", trap_label)


def emit_dball_mem_check_sign(
    a: S.SilVMAssembler,
    slot_addr: int,
    L: int,
    mode: str,
    reject_label: str,
    tag: str,
) -> None:
    """Exact `SilVM-0` check on packed `DBall<L>` at `mem[slot_addr..slot_addr+L+1]`.

    Modes:
      - `"gt0"`: `lower(d) > 0` (`trap == 0`, `m != 0`, `sign == 0`, `m * 2^{e_m} > r_m * 2^{e_r}`)
      - `"ge0"`: `lower(d) >= 0` (`trap == 0`, and (`m == 0 && r_m == 0`) or (`sign == 0 && m * 2^{e_m} >= r_m * 2^{e_r}`))
      - `"lt0"`: `upper(d) < 0` (`trap == 0`, `m != 0`, `sign == 1`, `m * 2^{e_m} > r_m * 2^{e_r}`)
    """
    assert mode in ("gt0", "ge0", "lt0")
    log2_l = L_TO_LOG2[L]
    # Load w0 -> r1
    _emit_load_mem_const(a, "r1", slot_addr, "r14")
    # Check log2_L
    a.movi("r2", 62)
    a.shr("r3", "r1", "r2")
    a.movi("r2", log2_l)
    a.eq("r3", "r3", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", reject_label)
    # Check trap == 0
    a.movi("r2", 31)
    a.shr("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_and("r3", "r3", "r2")
    a.br_if("r3", reject_label)
    # Unpack e_m -> r7, e_r -> r8
    a.movi("r2", MASK30)
    a.bit_and("r3", "r1", "r2")
    _emit_unpack_i30_and_validate(a, "r3", "r7", "r4", "r5", reject_label, sign_extend=True, check_bounds=True)
    a.movi("r2", 32)
    a.shr("r3", "r1", "r2")
    a.movi("r2", MASK30)
    a.bit_and("r3", "r3", "r2")
    _emit_unpack_i30_and_validate(a, "r3", "r8", "r4", "r5", reject_label, sign_extend=True, check_bounds=True)
    # Load r_m -> r9
    _emit_load_mem_const(a, "r9", slot_addr + 1, "r14")
    # Extract sign -> r6
    a.movi("r2", 30)
    a.shr("r6", "r1", "r2")
    a.movi("r2", 1)
    a.bit_and("r6", "r6", "r2")

    # Find highest nonzero limb of m[0..L-1]
    for idx in range(L - 1, -1, -1):
        _emit_load_mem_const(a, "r2", slot_addr + 2 + idx, "r14")
        a.br_if("r2", f"{tag}_nz_{idx}")
    # All limbs zero!
    if mode == "ge0":
        a.br_if("r9", reject_label)
        a.movi("r1", 1)
        a.br_if("r1", f"{tag}_pass")
    else:
        a.movi("r1", 1)
        a.br_if("r1", reject_label)

    # For each nonzero highest limb idx: extract top64_m -> r10, lo_nz -> r11, top_m_pos -> r12
    for idx in range(L - 1, -1, -1):
        a.label(f"{tag}_nz_{idx}")
        # Check required sign: 0 for gt0/ge0, 1 for lt0
        want_sign = 1 if mode == "lt0" else 0
        a.movi("r3", want_sign)
        a.eq("r4", "r6", "r3")
        a.movi("r3", 1)
        a.bit_xor("r4", "r4", "r3")
        a.br_if("r4", reject_label)
        # If r_m == 0 -> immediate pass!
        a.movi("r3", 0)
        a.eq("r4", "r9", "r3")
        a.br_if("r4", f"{tag}_pass")

        a.clz64("r3", "r2")  # r3 = lz in [0..63]
        # top_m_pos = e_m + 64*idx + (63 - lz) + (1 << 30)
        a.movi("r4", 64 * idx + 63 + (1 << 30))
        a.movi("r5", 0)
        a.add_carry("r12", "r13", "r7", "r4", "r5")
        a.sub_borrow("r12", "r13", "r12", "r3", "r5")
        # top64_m -> r10, lo_nz -> r11
        a.shl("r10", "r2", "r3")
        a.movi("r11", 0)
        if idx > 0:
            a.movi("r4", 64)
            a.sub_borrow("r4", "r13", "r4", "r3", "r5")  # inv_lz = 64 - lz
            _emit_load_mem_const(a, "r1", slot_addr + 2 + idx - 1, "r14")
            a.shr("r13", "r1", "r4")
            a.bit_or("r10", "r10", "r13")
            a.shl("r11", "r1", "r3")  # dropped bits from idx-1
            for k in range(idx - 1):
                _emit_load_mem_const(a, "r1", slot_addr + 2 + k, "r14")
                a.bit_or("r11", "r11", "r1")
        a.movi("r1", 1)
        a.br_if("r1", f"{tag}_cmp")

    a.label(f"{tag}_cmp")
    # Compute top_r_pos = e_r + (63 - clz64(r_m)) + (1 << 30) -> r4, top64_r = r_m << lz_r -> r5
    a.clz64("r3", "r9")
    a.movi("r1", 63 + (1 << 30))
    a.movi("r2", 0)
    a.add_carry("r4", "r13", "r8", "r1", "r2")
    a.sub_borrow("r4", "r13", "r4", "r3", "r2")
    a.shl("r5", "r9", "r3")

    # Compare top_m_pos (r12) vs top_r_pos (r4)
    a.lt("r1", "r4", "r12")  # r4 < r12 => m > r => pass
    a.br_if("r1", f"{tag}_pass")
    a.lt("r1", "r12", "r4")  # r12 < r4 => m < r => reject
    a.br_if("r1", reject_label)
    # Equal bit positions: compare top64_m (r10) vs top64_r (r5)
    a.lt("r1", "r5", "r10")  # r5 < r10 => m > r => pass
    a.br_if("r1", f"{tag}_pass")
    a.lt("r1", "r10", "r5")  # r10 < r5 => m < r => reject
    a.br_if("r1", reject_label)
    # Equal top 64 bits: if lo_nz (r11) != 0 => strictly m > r => pass!
    a.br_if("r11", f"{tag}_pass")
    # Exact tie m * 2^{e_m} == r_m * 2^{e_r}: pass iff mode == "ge0"
    if mode != "ge0":
        a.movi("r1", 1)
        a.br_if("r1", reject_label)
    a.label(f"{tag}_pass")


def _emit_dball_add_sub_core_from_mem(
    a: S.SilVMAssembler,
    L: int,
    slot_a: int,
    slot_b: int,
    slot_out: int,
    sub_flag_addr: int,
    scratch_base: int,
    trap_label: str,
    tag: str,
    *,
    omit_sticky_mutant: bool = False,
    omit_i30_signext_mutant: bool = False,
    omit_trap_prop_mutant: bool = False,
) -> None:
    """Emit exact `DBall<L>` `ADD`/`SUB` reading `mem[slot_a..]`, `mem[slot_b..]`, writing `mem[slot_out..]`.

    Uses `48` scratch words starting at `scratch_base` (`S+0 .. S+47`).
    """
    log2_l = L_TO_LOG2[L]
    bits = 64 * L
    S0 = scratch_base
    A_EM, A_ER, A_SG, A_RM = S0 + 0, S0 + 1, S0 + 2, S0 + 3
    B_EM, B_ER, B_SG, B_RM = S0 + 4, S0 + 5, S0 + 6, S0 + 7
    O_RM, O_ER, O_EM, O_SG = S0 + 8, S0 + 9, S0 + 10, S0 + 11
    ERR_FL, ERR_EX = S0 + 12, S0 + 13
    AM_BASE = S0 + 16
    BM_BASE = S0 + 24
    SM_BASE = S0 + 32
    OM_BASE = S0 + 40

    # Unpack A and B from memory slots
    for mem_off, em_addr, er_addr, sg_addr, rm_addr, m_base in (
        (slot_a, A_EM, A_ER, A_SG, A_RM, AM_BASE),
        (slot_b, B_EM, B_ER, B_SG, B_RM, BM_BASE),
    ):
        _emit_load_mem_const(a, "r1", mem_off, "r14")
        a.movi("r2", 62)
        a.shr("r3", "r1", "r2")
        a.movi("r2", log2_l)
        a.eq("r3", "r3", "r2")
        a.movi("r2", 1)
        a.bit_xor("r3", "r3", "r2")
        a.br_if("r3", trap_label)

        if not omit_trap_prop_mutant:
            a.movi("r2", 31)
            a.shr("r3", "r1", "r2")
            a.movi("r2", 1)
            a.bit_and("r3", "r3", "r2")
            a.br_if("r3", trap_label)

        a.movi("r2", 30)
        a.shr("r3", "r1", "r2")
        a.movi("r2", 1)
        a.bit_and("r3", "r3", "r2")
        _emit_store_mem_const(a, sg_addr, "r3", "r14")

        a.movi("r2", MASK30)
        a.bit_and("r3", "r1", "r2")
        _emit_unpack_i30_and_validate(
            a, "r3", "r4", "r5", "r6", trap_label,
            sign_extend=True, check_bounds=(not omit_trap_prop_mutant),
        )
        _emit_store_mem_const(a, em_addr, "r4", "r14")

        a.movi("r2", 32)
        a.shr("r3", "r1", "r2")
        a.movi("r2", MASK30)
        a.bit_and("r3", "r3", "r2")
        _emit_unpack_i30_and_validate(
            a, "r3", "r4", "r5", "r6", trap_label,
            sign_extend=(not omit_i30_signext_mutant),
            check_bounds=(not omit_i30_signext_mutant and not omit_trap_prop_mutant),
        )
        _emit_store_mem_const(a, er_addr, "r4", "r14")

        _emit_load_mem_const(a, "r3", mem_off + 1, "r14")
        _emit_store_mem_const(a, rm_addr, "r3", "r14")

        for i in range(L):
            _emit_load_mem_const(a, "r3", mem_off + 2 + i, "r14")
            _emit_store_mem_const(a, m_base + i, "r3", "r14")

    _emit_norm_limbs(a, AM_BASE, A_EM, A_SG, L, f"{tag}_na")
    _emit_norm_limbs(a, BM_BASE, B_EM, B_SG, L, f"{tag}_nb")

    # If sub_flag != 0: flip b_sign
    _emit_load_mem_const(a, "r1", sub_flag_addr, "r14")
    a.movi("r2", 0)
    a.eq("r3", "r1", "r2")
    a.br_if("r3", f"{tag}_noflip")
    _emit_load_mem_const(a, "r3", B_SG, "r14")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    _emit_store_mem_const(a, B_SG, "r3", "r14")
    a.label(f"{tag}_noflip")

    # 1. Combined initial radius
    _emit_load_mem_const(a, "r1", A_RM, "r14")
    _emit_load_mem_const(a, "r2", A_ER, "r14")
    _emit_load_mem_const(a, "r3", B_RM, "r14")
    _emit_load_mem_const(a, "r4", B_ER, "r14")
    _emit_rad_add_inline(
        a, "r1", "r2", "r3", "r4", "r5", "r6", trap_label, f"{tag}_rinit",
        check_overflow_trap=(not omit_trap_prop_mutant),
    )
    _emit_store_mem_const(a, O_RM, "r5", "r14")
    _emit_store_mem_const(a, O_ER, "r6", "r14")

    # 2. Zero shortcuts
    a.movi("r1", 0)
    for i in range(L):
        _emit_load_mem_const(a, "r2", AM_BASE + i, "r14")
        a.bit_or("r1", "r1", "r2")
    a.br_if("r1", f"{tag}_anz")
    for i in range(L):
        _emit_load_mem_const(a, "r2", BM_BASE + i, "r14")
        _emit_store_mem_const(a, OM_BASE + i, "r2", "r14")
    _emit_load_mem_const(a, "r2", B_EM, "r14")
    _emit_store_mem_const(a, O_EM, "r2", "r14")
    _emit_load_mem_const(a, "r2", B_SG, "r14")
    _emit_store_mem_const(a, O_SG, "r2", "r14")
    a.movi("r1", 1)
    a.br_if("r1", f"{tag}_fin")

    a.label(f"{tag}_anz")
    a.movi("r1", 0)
    for i in range(L):
        _emit_load_mem_const(a, "r2", BM_BASE + i, "r14")
        a.bit_or("r1", "r1", "r2")
    a.br_if("r1", f"{tag}_bnz")
    for i in range(L):
        _emit_load_mem_const(a, "r2", AM_BASE + i, "r14")
        _emit_store_mem_const(a, OM_BASE + i, "r2", "r14")
    _emit_load_mem_const(a, "r2", A_EM, "r14")
    _emit_store_mem_const(a, O_EM, "r2", "r14")
    _emit_load_mem_const(a, "r2", A_SG, "r14")
    _emit_store_mem_const(a, O_SG, "r2", "r14")
    a.movi("r1", 1)
    a.br_if("r1", f"{tag}_fin")

    # 3. Both nonzero: ensure slot A >= slot B
    a.label(f"{tag}_bnz")
    _emit_load_mem_const(a, "r1", A_EM, "r14")
    _emit_load_mem_const(a, "r2", B_EM, "r14")
    a.movi("r3", E_MAX)
    a.movi("r4", 0)
    a.add_carry("r5", "r6", "r1", "r3", "r4")
    a.add_carry("r6", "r4", "r2", "r3", "r4")
    a.lt("r7", "r6", "r5")
    a.br_if("r7", f"{tag}_abig")
    a.lt("r7", "r5", "r6")
    a.br_if("r7", f"{tag}_swap")
    for i in range(L - 1, -1, -1):
        _emit_load_mem_const(a, "r5", AM_BASE + i, "r14")
        _emit_load_mem_const(a, "r6", BM_BASE + i, "r14")
        a.lt("r7", "r6", "r5")
        a.br_if("r7", f"{tag}_abig")
        a.lt("r7", "r5", "r6")
        a.br_if("r7", f"{tag}_swap")
    a.movi("r1", 1)
    a.br_if("r1", f"{tag}_abig")

    a.label(f"{tag}_swap")
    for addr_a, addr_b in ((A_EM, B_EM), (A_SG, B_SG)):
        _emit_load_mem_const(a, "r1", addr_a, "r14")
        _emit_load_mem_const(a, "r2", addr_b, "r14")
        _emit_store_mem_const(a, addr_a, "r2", "r14")
        _emit_store_mem_const(a, addr_b, "r1", "r14")
    for i in range(L):
        _emit_load_mem_const(a, "r1", AM_BASE + i, "r14")
        _emit_load_mem_const(a, "r2", BM_BASE + i, "r14")
        _emit_store_mem_const(a, AM_BASE + i, "r2", "r14")
        _emit_store_mem_const(a, BM_BASE + i, "r1", "r14")

    a.label(f"{tag}_abig")
    _emit_load_mem_const(a, "r1", A_EM, "r14")
    _emit_load_mem_const(a, "r2", B_EM, "r14")
    a.movi("r3", 0)
    a.sub_borrow("r4", "r5", "r1", "r2", "r3")
    _emit_store_mem_const(a, ERR_EX, "r1", "r14")

    a.movi("r5", bits)
    a.lt("r6", "r4", "r5")
    a.br_if("r6", f"{tag}_shlt")

    a.movi("r1", 0)
    for i in range(L):
        _emit_store_mem_const(a, SM_BASE + i, "r1", "r14")
    a.movi("r2", 0 if omit_sticky_mutant else 1)
    _emit_store_mem_const(a, ERR_FL, "r2", "r14")
    a.movi("r1", 1)
    a.br_if("r1", f"{tag}_comb")

    a.label(f"{tag}_shlt")
    a.movi("r5", 6)
    a.shr("r5", "r4", "r5")
    a.movi("r6", 63)
    a.bit_and("r6", "r4", "r6")
    a.movi("r7", 64)
    a.movi("r8", 0)
    a.sub_borrow("r7", "r8", "r7", "r6", "r8")

    a.movi("r3", 0)
    for k in range(L):
        _emit_load_mem_const(a, "r8", BM_BASE + k, "r14")
        a.movi("r9", k)
        a.lt("r10", "r9", "r5")
        a.movi("r11", 0)
        a.cmov("r12", "r10", "r8", "r11")
        a.bit_or("r3", "r3", "r12")
        a.eq("r10", "r9", "r5")
        a.shl("r12", "r8", "r7")
        a.cmov("r12", "r10", "r12", "r11")
        a.bit_or("r3", "r3", "r12")

    a.movi("r8", 0)
    a.eq("r9", "r3", "r8")
    a.movi("r8", 1)
    a.bit_xor("r9", "r9", "r8")
    _emit_store_mem_const(a, ERR_FL, "r9", "r14")

    for dst in range(L):
        a.movi("r8", dst)
        a.movi("r9", 0)
        a.add_carry("r10", "r11", "r8", "r5", "r9")
        a.movi("r11", L)
        a.lt("r12", "r10", "r11")
        a.movi("r11", BM_BASE)
        a.add_carry("r13", "r14", "r10", "r11", "r9")
        a.cmov("r13", "r12", "r13", "r11")
        a.load_mem("r2", "r13")
        a.cmov("r2", "r12", "r2", "r9")
        a.shr("r2", "r2", "r6")

        a.movi("r11", 1)
        a.add_carry("r10", "r14", "r10", "r11", "r9")
        a.movi("r11", L)
        a.lt("r12", "r10", "r11")
        a.movi("r11", BM_BASE)
        a.add_carry("r13", "r14", "r10", "r11", "r9")
        a.cmov("r13", "r12", "r13", "r11")
        a.load_mem("r13", "r13")
        a.cmov("r13", "r12", "r13", "r9")
        a.shl("r13", "r13", "r7")

        a.bit_or("r2", "r2", "r13")
        _emit_store_mem_const(a, SM_BASE + dst, "r2", "r14")

    # 4. Combine big and sm_aligned
    a.label(f"{tag}_comb")
    _emit_load_mem_const(a, "r1", A_SG, "r14")
    _emit_load_mem_const(a, "r2", B_SG, "r14")
    _emit_store_mem_const(a, O_SG, "r1", "r14")
    _emit_load_mem_const(a, "r3", A_EM, "r14")
    _emit_store_mem_const(a, O_EM, "r3", "r14")

    a.eq("r4", "r1", "r2")
    a.br_if("r4", f"{tag}_samesg")

    a.movi("r5", 0)
    for i in range(L):
        _emit_load_mem_const(a, "r1", AM_BASE + i, "r14")
        _emit_load_mem_const(a, "r2", SM_BASE + i, "r14")
        a.sub_borrow("r3", "r5", "r1", "r2", "r5")
        _emit_store_mem_const(a, OM_BASE + i, "r3", "r14")
    a.movi("r1", 1)
    a.br_if("r1", f"{tag}_sticky")

    a.label(f"{tag}_samesg")
    a.movi("r5", 0)
    for i in range(L):
        _emit_load_mem_const(a, "r1", AM_BASE + i, "r14")
        _emit_load_mem_const(a, "r2", SM_BASE + i, "r14")
        a.add_carry("r3", "r5", "r1", "r2", "r5")
        _emit_store_mem_const(a, OM_BASE + i, "r3", "r14")

    a.movi("r1", 0)
    a.eq("r2", "r5", "r1")
    a.br_if("r2", f"{tag}_sticky")

    _emit_load_mem_const(a, "r1", OM_BASE, "r14")
    a.movi("r2", 1)
    a.bit_and("r1", "r1", "r2")
    _emit_load_mem_const(a, "r3", ERR_FL, "r14")
    a.bit_or("r3", "r3", "r1")
    _emit_store_mem_const(a, ERR_FL, "r3", "r14")

    a.movi("r6", 1)
    a.movi("r7", 63)
    for i in range(L):
        _emit_load_mem_const(a, "r1", OM_BASE + i, "r14")
        a.shr("r1", "r1", "r6")
        if i + 1 < L:
            _emit_load_mem_const(a, "r2", OM_BASE + i + 1, "r14")
            a.shl("r2", "r2", "r7")
        else:
            a.mov64("r2", 1 << 63, "r3")
        a.bit_or("r1", "r1", "r2")
        _emit_store_mem_const(a, OM_BASE + i, "r1", "r14")

    _emit_load_mem_const(a, "r1", O_EM, "r14")
    a.movi("r2", 1)
    a.movi("r3", 0)
    a.add_carry("r1", "r4", "r1", "r2", "r3")
    _emit_store_mem_const(a, O_EM, "r1", "r14")
    _emit_store_mem_const(a, ERR_EX, "r1", "r14")
    if not omit_trap_prop_mutant:
        a.movi("r2", E_MAX)
        a.add_carry("r4", "r5", "r1", "r2", "r3")
        a.movi("r2", (E_MAX << 1) + 1)
        a.lt("r4", "r4", "r2")
        a.movi("r2", 1)
        a.bit_xor("r4", "r4", "r2")
        a.br_if("r4", trap_label)

    # 5. Add sticky bit if err_flag != 0
    a.label(f"{tag}_sticky")
    _emit_load_mem_const(a, "r1", ERR_FL, "r14")
    a.movi("r2", 0)
    a.eq("r3", "r1", "r2")
    a.br_if("r3", f"{tag}_fin")
    _emit_load_mem_const(a, "r1", O_RM, "r14")
    _emit_load_mem_const(a, "r2", O_ER, "r14")
    a.movi("r3", 1)
    _emit_load_mem_const(a, "r4", ERR_EX, "r14")
    _emit_rad_add_inline(
        a, "r1", "r2", "r3", "r4", "r5", "r6", trap_label, f"{tag}_rstick",
        check_overflow_trap=(not omit_trap_prop_mutant),
    )
    _emit_store_mem_const(a, O_RM, "r5", "r14")
    _emit_store_mem_const(a, O_ER, "r6", "r14")

    # 6. Normalize out_m and pack into mem[slot_out..slot_out+L+1]
    a.label(f"{tag}_fin")
    _emit_norm_limbs(a, OM_BASE, O_EM, O_SG, L, f"{tag}_nout")
    _emit_load_mem_const(a, "r1", O_EM, "r14")
    a.movi("r2", MASK30)
    a.bit_and("r1", "r1", "r2")
    _emit_load_mem_const(a, "r3", O_SG, "r14")
    a.movi("r4", 30)
    a.shl("r3", "r3", "r4")
    a.bit_or("r1", "r1", "r3")
    _emit_load_mem_const(a, "r3", O_ER, "r14")
    a.bit_and("r3", "r3", "r2")
    a.movi("r4", 32)
    a.shl("r3", "r3", "r4")
    a.bit_or("r1", "r1", "r3")
    a.movi("r3", log2_l)
    a.movi("r4", 62)
    a.shl("r3", "r3", "r4")
    a.bit_or("r1", "r1", "r3")
    _emit_store_mem_const(a, slot_out, "r1", "r14")
    _emit_load_mem_const(a, "r1", O_RM, "r14")
    _emit_store_mem_const(a, slot_out + 1, "r1", "r14")
    for i in range(L):
        _emit_load_mem_const(a, "r1", OM_BASE + i, "r14")
        _emit_store_mem_const(a, slot_out + 2 + i, "r1", "r14")


def _emit_rad_from_limbs_inline(
    a: S.SilVMAssembler,
    m_base: int,
    em_addr: int,
    L: int,
    rm_dst: int,
    er_dst: int,
    trap_label: str,
    tag: str,
) -> None:
    """Outward-rounded 64-bit upper bound `(rm_dst, er_dst) >= m[0..L-1] * 2^{em}`."""
    for idx in range(L - 1, -1, -1):
        _emit_load_mem_const(a, "r2", m_base + idx, "r14")
        a.br_if("r2", f"{tag}_nz_{idx}")
    a.movi("r1", 0)
    _emit_store_mem_const(a, rm_dst, "r1", "r14")
    _emit_store_mem_const(a, er_dst, "r1", "r14")
    a.movi("r1", 1)
    a.br_if("r1", f"{tag}_done")

    for idx in range(L - 1, -1, -1):
        a.label(f"{tag}_nz_{idx}")
        _emit_load_mem_const(a, "r7", em_addr, "r14")
        if idx == 0:
            _emit_store_mem_const(a, rm_dst, "r2", "r14")
            _emit_store_mem_const(a, er_dst, "r7", "r14")
            a.movi("r1", 1)
            a.br_if("r1", f"{tag}_done")
        else:
            a.clz64("r3", "r2")  # lz in 0..63
            a.movi("r4", 64)
            a.movi("r5", 0)
            a.sub_borrow("r4", "r13", "r4", "r3", "r5")  # inv_lz = 64 - lz
            a.shl("r10", "r2", "r3")
            _emit_load_mem_const(a, "r1", m_base + idx - 1, "r14")
            a.shr("r13", "r1", "r4")
            a.bit_or("r10", "r10", "r13")  # top64
            a.shl("r11", "r1", "r3")  # dropped from idx-1
            for k in range(idx - 1):
                _emit_load_mem_const(a, "r1", m_base + k, "r14")
                a.bit_or("r11", "r11", "r1")
            # e_top = e_m + 64*idx - lz
            a.movi("r6", 64 * idx)
            a.add_carry("r7", "r13", "r7", "r6", "r5")
            a.sub_borrow("r7", "r13", "r7", "r3", "r5")
            # If dropped != 0: bump top64 += 1 (on wrap to 0: top64 = 1<<63, e_top += 1)
            a.movi("r6", 0)
            a.eq("r8", "r11", "r6")
            a.br_if("r8", f"{tag}_nb_{idx}")
            a.movi("r6", 1)
            a.add_carry("r10", "r9", "r10", "r6", "r5")
            a.mov64("r12", 1 << 63, "r13")
            a.cmov("r10", "r9", "r12", "r10")
            a.add_carry("r7", "r13", "r7", "r9", "r5")
            a.label(f"{tag}_nb_{idx}")
            # Bounds check |e_top| <= E_MAX
            a.movi("r6", E_MAX)
            a.add_carry("r8", "r13", "r7", "r6", "r5")
            a.movi("r6", (E_MAX << 1) + 1)
            a.lt("r8", "r8", "r6")
            a.movi("r6", 1)
            a.bit_xor("r8", "r8", "r6")
            a.br_if("r8", trap_label)
            _emit_store_mem_const(a, rm_dst, "r10", "r14")
            _emit_store_mem_const(a, er_dst, "r7", "r14")
            a.movi("r1", 1)
            a.br_if("r1", f"{tag}_done")
    a.label(f"{tag}_done")


def _emit_rad_mul_u64_inline(
    a: S.SilVMAssembler,
    m1_addr: int,
    e1_addr: int,
    m2_addr: int,
    e2_addr: int,
    rm_dst: int,
    er_dst: int,
    trap_label: str,
    tag: str,
) -> None:
    """Outward-rounded 64-bit `(rm_dst, er_dst) >= (m1 * 2^{e1}) * (m2 * 2^{e2})`."""
    _emit_load_mem_const(a, "r1", m1_addr, "r14")
    _emit_load_mem_const(a, "r2", m2_addr, "r14")
    a.movi("r3", 0)
    a.eq("r4", "r1", "r3")
    a.br_if("r4", f"{tag}_zero")
    a.eq("r4", "r2", "r3")
    a.br_if("r4", f"{tag}_zero")

    a.mul_wide("r5", "r6", "r1", "r2")  # r5=lo, r6=hi
    _emit_load_mem_const(a, "r7", e1_addr, "r14")
    _emit_load_mem_const(a, "r8", e2_addr, "r14")
    a.add_carry("r7", "r9", "r7", "r8", "r3")  # r7 = e1 + e2

    a.br_if("r6", f"{tag}_hi")
    # hi == 0 -> exact (r5, r7)
    a.movi("r10", 0)
    a.bit_or("r10", "r5", "r10")
    a.movi("r1", 1)
    a.br_if("r1", f"{tag}_chk")

    a.label(f"{tag}_hi")
    a.clz64("r8", "r6")  # lz in 0..63
    a.movi("r9", 64)
    a.sub_borrow("r9", "r13", "r9", "r8", "r3")  # inv_lz = 64 - lz in 1..64
    a.shl("r10", "r6", "r8")
    a.shr("r11", "r5", "r9")
    a.bit_or("r10", "r10", "r11")  # top64
    a.shl("r11", "r5", "r8")  # dropped bits
    a.add_carry("r7", "r13", "r7", "r9", "r3")  # e += inv_lz
    a.eq("r12", "r11", "r3")
    a.br_if("r12", f"{tag}_chk")
    a.movi("r12", 1)
    a.add_carry("r10", "r9", "r10", "r12", "r3")
    a.mov64("r12", 1 << 63, "r13")
    a.cmov("r10", "r9", "r12", "r10")
    a.add_carry("r7", "r13", "r7", "r9", "r3")

    a.label(f"{tag}_chk")
    a.movi("r1", E_MAX)
    a.add_carry("r2", "r13", "r7", "r1", "r3")
    a.movi("r1", (E_MAX << 1) + 1)
    a.lt("r2", "r2", "r1")
    a.movi("r1", 1)
    a.bit_xor("r2", "r2", "r1")
    a.br_if("r2", trap_label)
    _emit_store_mem_const(a, rm_dst, "r10", "r14")
    _emit_store_mem_const(a, er_dst, "r7", "r14")
    a.movi("r1", 1)
    a.br_if("r1", f"{tag}_done")

    a.label(f"{tag}_zero")
    _emit_store_mem_const(a, rm_dst, "r3", "r14")
    _emit_store_mem_const(a, er_dst, "r3", "r14")
    a.label(f"{tag}_done")


def _emit_dball_mul_core_from_mem(
    a: S.SilVMAssembler,
    L: int,
    slot_a: int,
    slot_b: int,
    slot_out: int,
    scratch_base: int,
    trap_label: str,
    tag: str,
) -> None:
    """Emit exact outward-rounded `DBall<L>` `MUL` reading `mem[slot_a..]`, `mem[slot_b..]`, writing `mem[slot_out..]`.

    Uses `64` scratch words starting at `scratch_base` (`S+0 .. S+63`).
    """
    log2_l = L_TO_LOG2[L]
    bits = 64 * L
    S0 = scratch_base
    A_EM, A_ER, A_SG, A_RM = S0 + 0, S0 + 1, S0 + 2, S0 + 3
    B_EM, B_ER, B_SG, B_RM = S0 + 4, S0 + 5, S0 + 6, S0 + 7
    O_RM, O_ER, O_EM, O_SG = S0 + 8, S0 + 9, S0 + 10, S0 + 11
    CERR_M, CERR_E = S0 + 12, S0 + 13
    CA_M, CA_E = S0 + 14, S0 + 15
    AM_BASE = S0 + 16
    BM_BASE = S0 + 24
    PROD_BASE = S0 + 32  # 2*L limbs (up to 16)
    OM_BASE = S0 + 48    # L limbs (up to 8)
    CB_M, CB_E = S0 + 56, S0 + 57
    TMP_M, TMP_E = S0 + 58, S0 + 59
    ACC_M, ACC_E = S0 + 60, S0 + 61

    # 1. Unpack A and B
    for mem_off, em_addr, er_addr, sg_addr, rm_addr, m_base in (
        (slot_a, A_EM, A_ER, A_SG, A_RM, AM_BASE),
        (slot_b, B_EM, B_ER, B_SG, B_RM, BM_BASE),
    ):
        _emit_load_mem_const(a, "r1", mem_off, "r14")
        a.movi("r2", 62)
        a.shr("r3", "r1", "r2")
        a.movi("r2", log2_l)
        a.eq("r3", "r3", "r2")
        a.movi("r2", 1)
        a.bit_xor("r3", "r3", "r2")
        a.br_if("r3", trap_label)

        a.movi("r2", 31)
        a.shr("r3", "r1", "r2")
        a.movi("r2", 1)
        a.bit_and("r3", "r3", "r2")
        a.br_if("r3", trap_label)

        a.movi("r2", 30)
        a.shr("r3", "r1", "r2")
        a.movi("r2", 1)
        a.bit_and("r3", "r3", "r2")
        _emit_store_mem_const(a, sg_addr, "r3", "r14")

        a.movi("r2", MASK30)
        a.bit_and("r3", "r1", "r2")
        _emit_unpack_i30_and_validate(a, "r3", "r4", "r5", "r6", trap_label, sign_extend=True, check_bounds=True)
        _emit_store_mem_const(a, em_addr, "r4", "r14")

        a.movi("r2", 32)
        a.shr("r3", "r1", "r2")
        a.movi("r2", MASK30)
        a.bit_and("r3", "r3", "r2")
        _emit_unpack_i30_and_validate(a, "r3", "r4", "r5", "r6", trap_label, sign_extend=True, check_bounds=True)
        _emit_store_mem_const(a, er_addr, "r4", "r14")

        _emit_load_mem_const(a, "r3", mem_off + 1, "r14")
        _emit_store_mem_const(a, rm_addr, "r3", "r14")
        for i in range(L):
            _emit_load_mem_const(a, "r3", mem_off + 2 + i, "r14")
            _emit_store_mem_const(a, m_base + i, "r3", "r14")

    # out_sign = a_sign ^ b_sign
    _emit_load_mem_const(a, "r1", A_SG, "r14")
    _emit_load_mem_const(a, "r2", B_SG, "r14")
    a.bit_xor("r1", "r1", "r2")
    _emit_store_mem_const(a, O_SG, "r1", "r14")

    # 2. Schoolbook 2L-limb product P[0..2L-1] = a_m * b_m
    a.movi("r15", 0)
    for k in range(2 * L):
        _emit_store_mem_const(a, PROD_BASE + k, "r15", "r14")
    for i in range(L):
        _emit_load_mem_const(a, "r1", AM_BASE + i, "r14")
        a.movi("r10", 0)  # carry
        for j in range(L):
            _emit_load_mem_const(a, "r2", BM_BASE + j, "r14")
            a.mul_wide("r3", "r4", "r1", "r2")  # r3=lo, r4=hi
            _emit_load_mem_const(a, "r5", PROD_BASE + i + j, "r14")
            a.add_carry("r6", "r7", "r5", "r3", "r15")
            a.add_carry("r6", "r8", "r6", "r10", "r15")
            _emit_store_mem_const(a, PROD_BASE + i + j, "r6", "r14")
            a.add_carry("r10", "r9", "r4", "r7", "r15")
            a.add_carry("r10", "r9", "r10", "r8", "r15")
        _emit_store_mem_const(a, PROD_BASE + i + L, "r10", "r14")

    # 3. Reduce P[0..2L-1] -> OM_BASE[0..L-1], O_EM, (CERR_M, CERR_E)
    _emit_load_mem_const(a, "r1", A_EM, "r14")
    _emit_load_mem_const(a, "r2", B_EM, "r14")
    a.add_carry("r7", "r13", "r1", "r2", "r15")  # r7 = e_sum = a_em + b_em

    for hi_idx in range(2 * L - 1, -1, -1):
        _emit_load_mem_const(a, "r2", PROD_BASE + hi_idx, "r14")
        a.br_if("r2", f"{tag}_pnz_{hi_idx}")
    # Product == 0
    for k in range(L):
        _emit_store_mem_const(a, OM_BASE + k, "r15", "r14")
    _emit_store_mem_const(a, O_EM, "r15", "r14")
    _emit_store_mem_const(a, O_SG, "r15", "r14")
    _emit_store_mem_const(a, CERR_M, "r15", "r14")
    _emit_store_mem_const(a, CERR_E, "r15", "r14")
    a.movi("r1", 1)
    a.br_if("r1", f"{tag}_rad")

    for hi_idx in range(2 * L - 1, -1, -1):
        a.label(f"{tag}_pnz_{hi_idx}")
        if hi_idx < L:
            # Fits in L limbs with zero rounding!
            for k in range(L):
                _emit_load_mem_const(a, "r3", PROD_BASE + k, "r14")
                _emit_store_mem_const(a, OM_BASE + k, "r3", "r14")
            _emit_store_mem_const(a, O_EM, "r7", "r14")
            _emit_store_mem_const(a, CERR_M, "r15", "r14")
            _emit_store_mem_const(a, CERR_E, "r15", "r14")
            a.movi("r1", 1)
            a.br_if("r1", f"{tag}_emchk")
        else:
            # hi_idx >= L: top_bits = 64*hi_idx + (64 - clz64(P[hi_idx])) > 64*L
            # shift = 64*(hi_idx - L + 1) - clz64(P[hi_idx]) in [1..64*L]
            a.clz64("r3", "r2")  # lz in 0..63
            # word_sh = hi_idx - L + (1 if lz == 0 else 0), bit_sh = (64 - lz) & 63
            # Simpler: sh = 64*(hi_idx - L + 1) - lz; word_sh = sh >> 6; bit_sh = sh & 63
            a.movi("r4", 64 * (hi_idx - L + 1))
            a.sub_borrow("r4", "r13", "r4", "r3", "r15")  # r4 = sh >= 1
            a.add_carry("r8", "r13", "r7", "r4", "r15")   # r8 = out_em = e_sum + sh
            _emit_store_mem_const(a, O_EM, "r8", "r14")

            a.movi("r5", 6)
            a.shr("r5", "r4", "r5")  # word_sh
            a.movi("r6", 63)
            a.bit_and("r6", "r4", "r6")  # bit_sh
            a.movi("r9", 64)
            a.sub_borrow("r9", "r13", "r9", "r6", "r15")  # inv_bit = 64 - bit_sh

            # Check sticky dropped bits in P[0..word_sh]
            a.movi("r10", 0)  # dropped_or
            for k in range(hi_idx + 1):
                _emit_load_mem_const(a, "r1", PROD_BASE + k, "r14")
                a.movi("r11", k)
                a.lt("r12", "r11", "r5")
                a.cmov("r13", "r12", "r1", "r15")
                a.bit_or("r10", "r10", "r13")
                a.eq("r12", "r11", "r5")
                a.shl("r13", "r1", "r9")
                a.cmov("r13", "r12", "r13", "r15")
                a.bit_or("r10", "r10", "r13")
            a.eq("r12", "r10", "r15")
            a.movi("r11", 1)
            a.bit_xor("r12", "r12", "r11")  # 1 if dropped != 0 else 0
            _emit_store_mem_const(a, CERR_M, "r12", "r14")
            _emit_store_mem_const(a, CERR_E, "r8", "r14")

            # Shift right into OM_BASE[0..L-1]
            for dst in range(L):
                a.movi("r11", dst)
                a.add_carry("r12", "r13", "r11", "r5", "r15")  # src = dst + word_sh
                a.movi("r11", 2 * L)
                a.lt("r10", "r12", "r11")
                a.movi("r11", PROD_BASE)
                a.add_carry("r13", "r14", "r12", "r11", "r15")
                a.cmov("r13", "r10", "r13", "r11")
                a.load_mem("r1", "r13")
                a.cmov("r1", "r10", "r1", "r15")
                a.shr("r1", "r1", "r6")

                a.movi("r11", 1)
                a.add_carry("r12", "r14", "r12", "r11", "r15")
                a.movi("r11", 2 * L)
                a.lt("r10", "r12", "r11")
                a.movi("r11", PROD_BASE)
                a.add_carry("r13", "r14", "r12", "r11", "r15")
                a.cmov("r13", "r10", "r13", "r11")
                a.load_mem("r2", "r13")
                a.cmov("r2", "r10", "r2", "r15")
                a.shl("r2", "r2", "r9")
                a.bit_or("r1", "r1", "r2")
                _emit_store_mem_const(a, OM_BASE + dst, "r1", "r14")
            a.movi("r1", 1)
            a.br_if("r1", f"{tag}_emchk")

    a.label(f"{tag}_emchk")
    _emit_load_mem_const(a, "r1", O_EM, "r14")
    a.movi("r2", E_MAX)
    a.add_carry("r3", "r13", "r1", "r2", "r15")
    a.movi("r2", (E_MAX << 1) + 1)
    a.lt("r3", "r3", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", trap_label)

    # 4. Exact outward radius: |c_a|*r_b + |c_b|*r_a + r_a*r_b + cerr
    a.label(f"{tag}_rad")
    _emit_rad_from_limbs_inline(a, AM_BASE, A_EM, L, CA_M, CA_E, trap_label, f"{tag}_rca")
    _emit_rad_from_limbs_inline(a, BM_BASE, B_EM, L, CB_M, CB_E, trap_label, f"{tag}_rcb")
    _emit_rad_mul_u64_inline(a, CA_M, CA_E, B_RM, B_ER, ACC_M, ACC_E, trap_label, f"{tag}_rm1")
    _emit_rad_mul_u64_inline(a, CB_M, CB_E, A_RM, A_ER, TMP_M, TMP_E, trap_label, f"{tag}_rm2")
    _emit_load_mem_const(a, "r1", ACC_M, "r14")
    _emit_load_mem_const(a, "r2", ACC_E, "r14")
    _emit_load_mem_const(a, "r3", TMP_M, "r14")
    _emit_load_mem_const(a, "r4", TMP_E, "r14")
    _emit_rad_add_inline(a, "r1", "r2", "r3", "r4", "r5", "r6", trap_label, f"{tag}_ra1")
    _emit_store_mem_const(a, ACC_M, "r5", "r14")
    _emit_store_mem_const(a, ACC_E, "r6", "r14")

    _emit_rad_mul_u64_inline(a, A_RM, A_ER, B_RM, B_ER, TMP_M, TMP_E, trap_label, f"{tag}_rm3")
    _emit_load_mem_const(a, "r1", ACC_M, "r14")
    _emit_load_mem_const(a, "r2", ACC_E, "r14")
    _emit_load_mem_const(a, "r3", TMP_M, "r14")
    _emit_load_mem_const(a, "r4", TMP_E, "r14")
    _emit_rad_add_inline(a, "r1", "r2", "r3", "r4", "r5", "r6", trap_label, f"{tag}_ra2")
    _emit_store_mem_const(a, ACC_M, "r5", "r14")
    _emit_store_mem_const(a, ACC_E, "r6", "r14")

    _emit_load_mem_const(a, "r1", ACC_M, "r14")
    _emit_load_mem_const(a, "r2", ACC_E, "r14")
    _emit_load_mem_const(a, "r3", CERR_M, "r14")
    _emit_load_mem_const(a, "r4", CERR_E, "r14")
    _emit_rad_add_inline(a, "r1", "r2", "r3", "r4", "r5", "r6", trap_label, f"{tag}_ra3")
    _emit_store_mem_const(a, O_RM, "r5", "r14")
    _emit_store_mem_const(a, O_ER, "r6", "r14")

    # 5. Normalize OM_BASE and pack into mem[slot_out..slot_out+L+1]
    _emit_norm_limbs(a, OM_BASE, O_EM, O_SG, L, f"{tag}_nout")
    _emit_load_mem_const(a, "r1", O_EM, "r14")
    a.movi("r2", MASK30)
    a.bit_and("r1", "r1", "r2")
    _emit_load_mem_const(a, "r3", O_SG, "r14")
    a.movi("r4", 30)
    a.shl("r3", "r3", "r4")
    a.bit_or("r1", "r1", "r3")
    _emit_load_mem_const(a, "r3", O_ER, "r14")
    a.bit_and("r3", "r3", "r2")
    a.movi("r4", 32)
    a.shl("r3", "r3", "r4")
    a.bit_or("r1", "r1", "r3")
    a.movi("r3", log2_l)
    a.movi("r4", 62)
    a.shl("r3", "r3", "r4")
    a.bit_or("r1", "r1", "r3")
    _emit_store_mem_const(a, slot_out, "r1", "r14")
    _emit_load_mem_const(a, "r1", O_RM, "r14")
    _emit_store_mem_const(a, slot_out + 1, "r1", "r14")
    for i in range(L):
        _emit_load_mem_const(a, "r1", OM_BASE + i, "r14")
        _emit_store_mem_const(a, slot_out + 2 + i, "r1", "r14")


class SilVMDBallALU:
    """Reusable `O(1)`-code-size `SilVM-0` `DBall<L>` ALU (`add`/`sub`/`mul`/`check_sign`/`sub_interval`).

    Memory layout (`SILVM_ALU_MEM_WORDS = 256`):
      - `mem[0..9]`:   ARG_A
      - `mem[10..19]`: ARG_B
      - `mem[20..29]`: RES
      - `mem[30]`:     sub_flag (0=add, 1=sub)
      - `mem[31]`:     ret_id
      - `mem[32..95]`: ALU internal scratch (64 words)
      - `mem[96..255]`: Caller local `DBall<L>` slots (allocated via `alloc_slot()`)
    """

    ARG_A: int = 0
    ARG_B: int = 10
    RES: int = 20
    SUB_FLAG: int = 30
    RET_ID: int = 31
    SCRATCH: int = 32

    def __init__(self, a: S.SilVMAssembler, L: int, *, use_mul: bool = True) -> None:
        self.a = a
        self.L = L
        self.stride = L + 2
        self.use_mul = use_mul
        self._next_slot = 96
        self._add_rets: List[str] = []
        self._mul_rets: List[str] = []
        self._tag_ctr = 0

    def alloc_slot(self) -> int:
        addr = self._next_slot
        self._next_slot += self.stride
        assert self._next_slot <= SILVM_ALU_MEM_WORDS, f"ALU slot overflow: {self._next_slot}"
        return addr

    def load_in_slot(self, inp_off: int, dst_slot: int) -> None:
        for i in range(self.stride):
            self.a.movi("r14", inp_off + i)
            self.a.load_in("r1", "r14")
            _emit_store_mem_const(self.a, dst_slot + i, "r1", "r14")

    def load_in_reg_slot(self, base_reg: str, dst_slot: int) -> None:
        """Load `L+2` words starting at dynamic input index `base_reg` into `mem[dst_slot..]`."""
        self.a.movi("r15", 0)
        for i in range(self.stride):
            if i == 0:
                self.a.load_in("r1", base_reg)
            else:
                self.a.movi("r2", i)
                self.a.add_carry("r13", "r14", base_reg, "r2", "r15")
                self.a.load_in("r1", "r13")
            _emit_store_mem_const(self.a, dst_slot + i, "r1", "r14")

    def copy_slot(self, src_slot: int, dst_slot: int) -> None:
        for i in range(self.stride):
            _emit_load_mem_const(self.a, "r1", src_slot + i, "r14")
            _emit_store_mem_const(self.a, dst_slot + i, "r1", "r14")

    def store_const_ball(self, ball: DBall, dst_slot: int) -> None:
        words = pack_dball(ball)
        for i, w in enumerate(words):
            self.a.mov64("r1", w, "r2")
            _emit_store_mem_const(self.a, dst_slot + i, "r1", "r14")

    def store_u64_ball(self, val_reg: str, dst_slot: int) -> None:
        """Encode exact unsigned 64-bit integer `val_reg` as exact `DBall<L>` `[val +- 0]`."""
        w0 = L_TO_LOG2[self.L] << 62
        self.a.mov64("r1", w0, "r2")
        _emit_store_mem_const(self.a, dst_slot, "r1", "r14")
        self.a.movi("r1", 0)
        _emit_store_mem_const(self.a, dst_slot + 1, "r1", "r14")
        _emit_store_mem_const(self.a, dst_slot + 2, val_reg, "r14")
        for i in range(1, self.L):
            _emit_store_mem_const(self.a, dst_slot + 2 + i, "r1", "r14")

    def call_add(self, slot_a: int, slot_b: int, slot_dst: int) -> None:
        self._call_add_sub(slot_a, slot_b, slot_dst, sub=0)

    def call_sub(self, slot_a: int, slot_b: int, slot_dst: int) -> None:
        self._call_add_sub(slot_a, slot_b, slot_dst, sub=1)

    def _call_add_sub(self, slot_a: int, slot_b: int, slot_dst: int, *, sub: int) -> None:
        self.copy_slot(slot_a, self.ARG_A)
        self.copy_slot(slot_b, self.ARG_B)
        self.a.movi("r1", sub)
        _emit_store_mem_const(self.a, self.SUB_FLAG, "r1", "r14")
        rid = len(self._add_rets)
        rlbl = f"alu_add_ret_{rid}"
        self._add_rets.append(rlbl)
        self.a.movi("r1", rid)
        _emit_store_mem_const(self.a, self.RET_ID, "r1", "r14")
        self.a.movi("r1", 1)
        self.a.br_if("r1", "alu_fn_add_sub")
        self.a.label(rlbl)
        self.copy_slot(self.RES, slot_dst)

    def call_mul(self, slot_a: int, slot_b: int, slot_dst: int) -> None:
        assert self.use_mul
        self.copy_slot(slot_a, self.ARG_A)
        self.copy_slot(slot_b, self.ARG_B)
        rid = len(self._mul_rets)
        rlbl = f"alu_mul_ret_{rid}"
        self._mul_rets.append(rlbl)
        self.a.movi("r1", rid)
        _emit_store_mem_const(self.a, self.RET_ID, "r1", "r14")
        self.a.movi("r1", 1)
        self.a.br_if("r1", "alu_fn_mul")
        self.a.label(rlbl)
        self.copy_slot(self.RES, slot_dst)

    def emit_check_sign(self, slot: int, mode: str, reject_label: str) -> None:
        self._tag_ctr += 1
        emit_dball_mem_check_sign(self.a, slot, self.L, mode, reject_label, f"alu_sgn_{self._tag_ctr}")

    def emit_make_center_point(self, src_slot: int, dst_slot: int, reject_label: str) -> None:
        """Copy center of `src_slot` into exact point ball `[c +- 0]` at `dst_slot`, rejecting if trapped."""
        _emit_load_mem_const(self.a, "r1", src_slot, "r14")
        # Reject if trap == 1
        self.a.movi("r2", 31)
        self.a.shr("r3", "r1", "r2")
        self.a.movi("r2", 1)
        self.a.bit_and("r3", "r3", "r2")
        self.a.br_if("r3", reject_label)
        # Clear e_r bits (32..61) so e_r = 0, keep e_m (0..29), sign (30), log2_L (62..63)
        self.a.mov64("r2", 0xC00000007FFFFFFF, "r3")
        self.a.bit_and("r1", "r1", "r2")
        _emit_store_mem_const(self.a, dst_slot, "r1", "r14")
        self.a.movi("r1", 0)
        _emit_store_mem_const(self.a, dst_slot + 1, "r1", "r14")
        for i in range(self.L):
            _emit_load_mem_const(self.a, "r1", src_slot + 2 + i, "r14")
            _emit_store_mem_const(self.a, dst_slot + 2 + i, "r1", "r14")

    def emit_make_radius_point(self, src_slot: int, dst_slot: int, reject_label: str) -> None:
        """Extract exact non-negative point ball `[r_m * 2^{e_r} +- 0]` from `src_slot` into `dst_slot`."""
        _emit_load_mem_const(self.a, "r1", src_slot, "r14")
        self.a.movi("r2", 31)
        self.a.shr("r3", "r1", "r2")
        self.a.movi("r2", 1)
        self.a.bit_and("r3", "r3", "r2")
        self.a.br_if("r3", reject_label)
        # Extract e_r (bits 32..61) into e_m (bits 0..29); sign=0, trap=0, e_r=0, log2_L kept
        self.a.movi("r2", 32)
        self.a.shr("r3", "r1", "r2")
        self.a.movi("r2", MASK30)
        self.a.bit_and("r3", "r3", "r2")
        self.a.mov64("r2", L_TO_LOG2[self.L] << 62, "r4")
        self.a.bit_or("r3", "r3", "r2")
        _emit_store_mem_const(self.a, dst_slot, "r3", "r14")
        self.a.movi("r2", 0)
        _emit_store_mem_const(self.a, dst_slot + 1, "r2", "r14")
        _emit_load_mem_const(self.a, "r4", src_slot + 1, "r14")  # r_m
        _emit_store_mem_const(self.a, dst_slot + 2, "r4", "r14")
        for i in range(1, self.L):
            _emit_store_mem_const(self.a, dst_slot + 2 + i, "r2", "r14")

    def emit_check_sub_interval(
        self,
        slot_inner: int,
        slot_outer: int,
        tmp1: int,
        tmp2: int,
        tmp3: int,
        reject_label: str,
    ) -> None:
        """Sound `SilVM-0` certification of `slot_inner subseteq slot_outer` (`|c_in - c_out| + r_in <= r_out`)."""
        self.emit_make_center_point(slot_inner, tmp1, reject_label)
        self.emit_make_center_point(slot_outer, tmp2, reject_label)
        self.call_sub(tmp1, tmp2, tmp3)  # tmp3 = c_in - c_out (outward)
        # Clear sign bit of tmp3 -> abs_diff = |c_in - c_out|
        _emit_load_mem_const(self.a, "r1", tmp3, "r14")
        self.a.mov64("r2", MASK64 ^ (1 << 30), "r3")
        self.a.bit_and("r1", "r1", "r2")
        _emit_store_mem_const(self.a, tmp3, "r1", "r14")
        self.emit_make_radius_point(slot_inner, tmp1, reject_label)
        self.call_add(tmp3, tmp1, tmp2)  # tmp2 = |c_in - c_out| + r_in (outward)
        self.emit_make_radius_point(slot_outer, tmp1, reject_label)
        self.call_sub(tmp1, tmp2, tmp3)  # tmp3 = r_out - (|c_in - c_out| + r_in)
        self.emit_check_sign(tmp3, "ge0", reject_label)

    def emit_subroutines(self) -> None:
        """Emit `alu_fn_add_sub` (and `alu_fn_mul` if enabled) ONCE at the end of the program."""
        log2_l = L_TO_LOG2[self.L]
        if self._add_rets:
            self.a.label("alu_fn_add_sub")
            _emit_dball_add_sub_core_from_mem(
                self.a, self.L, self.ARG_A, self.ARG_B, self.RES, self.SUB_FLAG, self.SCRATCH,
                "alu_add_trap", "alu_as",
            )
            self.a.movi("r1", 1)
            self.a.br_if("r1", "alu_add_dispatch")
            self.a.label("alu_add_trap")
            self.a.mov64("r1", (1 << 31) | (log2_l << 62), "r2")
            _emit_store_mem_const(self.a, self.RES, "r1", "r14")
            self.a.movi("r2", 0)
            for i in range(1, self.stride):
                _emit_store_mem_const(self.a, self.RES + i, "r2", "r14")
            self.a.label("alu_add_dispatch")
            _emit_load_mem_const(self.a, "r1", self.RET_ID, "r14")
            for rid, rlbl in enumerate(self._add_rets):
                self.a.movi("r2", rid)
                self.a.eq("r3", "r1", "r2")
                self.a.br_if("r3", rlbl)
            self.a.halt()

        if self.use_mul and self._mul_rets:
            self.a.label("alu_fn_mul")
            _emit_dball_mul_core_from_mem(
                self.a, self.L, self.ARG_A, self.ARG_B, self.RES, self.SCRATCH,
                "alu_mul_trap", "alu_ml",
            )
            self.a.movi("r1", 1)
            self.a.br_if("r1", "alu_mul_dispatch")
            self.a.label("alu_mul_trap")
            self.a.mov64("r1", (1 << 31) | (log2_l << 62), "r2")
            _emit_store_mem_const(self.a, self.RES, "r1", "r14")
            self.a.movi("r2", 0)
            for i in range(1, self.stride):
                _emit_store_mem_const(self.a, self.RES + i, "r2", "r14")
            self.a.label("alu_mul_dispatch")
            _emit_load_mem_const(self.a, "r1", self.RET_ID, "r14")
            for rid, rlbl in enumerate(self._mul_rets):
                self.a.movi("r2", rid)
                self.a.eq("r3", "r1", "r2")
                self.a.br_if("r3", rlbl)
            self.a.halt()


def assemble_dball_add_sub_prog(
    L: int,
    *,
    omit_sticky_mutant: bool = False,
    omit_i30_signext_mutant: bool = False,
    omit_trap_prop_mutant: bool = False,
) -> Tuple[int, ...]:
    """Assemble exact `SilVM-0` bytecode for `DBall<L>` `ADD`/`SUB`/`ADD_LE_CERT` (`L in {1,2,4,8}`).

    Input WordSlice (`MAGIC_DBALL`):
      [MAGIC_DBALL, op_code, L, a[0..L+1], b[0..L+1], (optional c[0..L+1])]
    Output:
      mem[0..L+1] = resulting DBall<L> words (`a + b` for ADD/ADD_LE_CERT, `a - b` for SUB);
      r0 = 1 (valid / cert true), 2 (trapped on arith), or 0 (cert false).
    """
    if L not in L_TO_LOG2:
        raise ValueError(f"Invalid DBall L={L}")
    log2_l = L_TO_LOG2[L]
    stride = L + 2
    a = S.SilVMAssembler()

    # Memory map (SILVM_DBALL_MEM_WORDS = 112):
    #   mem[0..9]   : OUT (final DBall<L>)
    #   mem[10]     : op_code
    #   mem[11]     : sub_flag
    #   mem[12]     : pass_phase (0 = main a+-b, 1 = LE_CERT check c - out >= 0)
    #   mem[16..25] : SLOT_A
    #   mem[26..35] : SLOT_B
    #   mem[36..83] : CORE_SCRATCH (48 words)
    #   mem[84..93] : SAVED_OUT (preserves a + b during Pass 1 of OP_DBALL_ADD_LE_CERT)
    OP_ADDR, SUB_ADDR, PHASE_ADDR = 10, 11, 12
    SLOT_A, SLOT_B, SCRATCH, SAVED_OUT = 16, 26, 36, 84

    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_DBALL, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "emit_trap")

    a.movi("r14", 1)
    a.load_in("r1", "r14")
    _emit_store_mem_const(a, OP_ADDR, "r1", "r14")

    a.movi("r14", 2)
    a.load_in("r1", "r14")
    a.movi("r2", L)
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "emit_trap")

    # Copy inp a -> SLOT_A, inp b -> SLOT_B; set phase=0, sub_flag=(op==SUB)
    for i in range(stride):
        a.movi("r14", 3 + i)
        a.load_in("r1", "r14")
        _emit_store_mem_const(a, SLOT_A + i, "r1", "r14")
        a.movi("r14", 3 + stride + i)
        a.load_in("r1", "r14")
        _emit_store_mem_const(a, SLOT_B + i, "r1", "r14")
    a.movi("r1", 0)
    _emit_store_mem_const(a, PHASE_ADDR, "r1", "r14")
    _emit_load_mem_const(a, "r1", OP_ADDR, "r14")
    a.movi("r2", OP_DBALL_SUB)
    a.eq("r3", "r1", "r2")
    _emit_store_mem_const(a, SUB_ADDR, "r3", "r14")

    a.label("run_core")
    _emit_dball_add_sub_core_from_mem(
        a, L, SLOT_A, SLOT_B, 0, SUB_ADDR, SCRATCH, "emit_trap", "main",
        omit_sticky_mutant=omit_sticky_mutant,
        omit_i30_signext_mutant=omit_i30_signext_mutant,
        omit_trap_prop_mutant=omit_trap_prop_mutant,
    )

    # Check if we just finished Pass 1 (diff = c - out)
    _emit_load_mem_const(a, "r1", PHASE_ADDR, "r14")
    a.br_if("r1", "le_cert_eval")

    # Check if op_code == OP_DBALL_ADD_LE_CERT -> start Pass 1 (diff = c - out)!
    _emit_load_mem_const(a, "r1", OP_ADDR, "r14")
    a.movi("r2", OP_DBALL_ADD_LE_CERT)
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "start_le_pass1")

    a.movi("r0", 1)
    a.halt()

    a.label("start_le_pass1")
    # Save Pass-0 out (a + b) -> SAVED_OUT and SLOT_B; load c -> SLOT_A; set sub=1, phase=1
    c_off = 3 + 2 * stride
    for i in range(stride):
        _emit_load_mem_const(a, "r1", i, "r14")
        _emit_store_mem_const(a, SAVED_OUT + i, "r1", "r14")
        _emit_store_mem_const(a, SLOT_B + i, "r1", "r14")
        a.movi("r14", c_off + i)
        a.load_in("r2", "r14")
        _emit_store_mem_const(a, SLOT_A + i, "r2", "r14")
    a.movi("r1", 1)
    _emit_store_mem_const(a, SUB_ADDR, "r1", "r14")
    _emit_store_mem_const(a, PHASE_ADDR, "r1", "r14")
    a.br_if("r1", "run_core")

    a.label("le_cert_eval")
    # mem[0..L+1] now holds exact outward-rounded `diff = c - (a + b)`!
    # Certified `upper(a + b) <= lower(c)` iff `lower(diff) >= 0`!
    emit_dball_mem_check_sign(a, 0, L, "ge0", "le_cert_false", "le_cmp")
    # Restore a + b into mem[0..L+1] and return r0 = 1
    for i in range(stride):
        _emit_load_mem_const(a, "r1", SAVED_OUT + i, "r14")
        _emit_store_mem_const(a, i, "r1", "r14")
    a.movi("r0", 1)
    a.halt()

    a.label("le_cert_false")
    for i in range(stride):
        _emit_load_mem_const(a, "r1", SAVED_OUT + i, "r14")
        _emit_store_mem_const(a, i, "r1", "r14")
    a.movi("r0", 0)
    a.halt()

    a.label("emit_trap")
    a.mov64("r1", (1 << 31) | (log2_l << 62), "r2")
    _emit_store_mem_const(a, 0, "r1", "r14")
    a.movi("r2", 0)
    for i in range(1, stride):
        _emit_store_mem_const(a, i, "r2", "r14")
    _emit_load_mem_const(a, "r3", OP_ADDR, "r14")
    a.movi("r4", OP_DBALL_ADD_LE_CERT)
    a.eq("r3", "r3", "r4")
    a.movi("r4", 0)
    a.movi("r5", 2)
    a.cmov("r0", "r3", "r4", "r5")
    a.halt()

    return a.assemble()


def encode_dball_op_slice(
    op_code: int,
    L: int,
    a_words: Sequence[int],
    b_words: Sequence[int],
    c_words: Optional[Sequence[int]] = None,
) -> Tuple[int, ...]:
    """Encode frozen `DBALLV31` `WordSlice` for `SilVM-0` execution."""
    out = [MAGIC_DBALL, op_code, L]
    out.extend(int(w) & MASK64 for w in a_words)
    out.extend(int(w) & MASK64 for w in b_words)
    if c_words is not None:
        out.extend(int(w) & MASK64 for w in c_words)
    return tuple(out)


def run_silvm_dball_op(
    op_code: int,
    L: int,
    a_words: Sequence[int],
    b_words: Sequence[int],
    c_words: Optional[Sequence[int]] = None,
    *,
    omit_sticky_mutant: bool = False,
    omit_i30_signext_mutant: bool = False,
    omit_trap_prop_mutant: bool = False,
    gas: int = 8192,
) -> Tuple[int, Tuple[int, ...], int]:
    """Run assembled `SilVM-0` `DBall<L>` bytecode and return `(r0, out_dball_words, steps)`."""
    prog = assemble_dball_add_sub_prog(
        L,
        omit_sticky_mutant=omit_sticky_mutant,
        omit_i30_signext_mutant=omit_i30_signext_mutant,
        omit_trap_prop_mutant=omit_trap_prop_mutant,
    )
    inp = encode_dball_op_slice(op_code, L, a_words, b_words, c_words)
    st0 = S.make_initial_state(mem_words=(0,) * SILVM_DBALL_MEM_WORDS)
    st_f, steps = S.silvm_exec(prog, inp, st0, gas)
    if st_f.status != S.STATUS_HALT_OK:
        raise RuntimeError(f"SilVM-0 DBall<{L}> did not HALT_OK: status={st_f.status}, pc={st_f.pc}")
    return (st_f.regs[0], st_f.mem[: L + 2], steps)


# ---------------------------------------------------------------------------
# Subprocess Batch CLI (Allows Clean-Room `oracle_rh_dball.py` Zero-Import Testing!)
# ---------------------------------------------------------------------------

def _eval_batch_cli() -> int:
    """Read JSON batch requests from stdin, execute pure-integer `DBall<L>` ops, emit JSON to stdout."""
    req = json.loads(sys.stdin.read())
    mut_sticky = bool(req.get("omit_sticky_mutant", False))
    mut_i30 = bool(req.get("omit_i30_signext_mutant", False))
    mut_trap = bool(req.get("omit_trap_prop_mutant", False))
    cases: List[Dict[str, Any]] = req["cases"]
    results: List[Dict[str, Any]] = []

    for c in cases:
        op = c["op"]
        L = int(c["L"])
        if op == "neg":
            a = unpack_dball(c["a"], omit_i30_signext_mutant=mut_i30)
            out = dball_neg(a, omit_trap_prop_mutant=mut_trap)
            results.append({"words": list(pack_dball(out))})
        elif op == "add":
            a = unpack_dball(c["a"], omit_i30_signext_mutant=mut_i30)
            b = unpack_dball(c["b"], omit_i30_signext_mutant=mut_i30)
            out = dball_add(a, b, omit_sticky_mutant=mut_sticky, omit_trap_prop_mutant=mut_trap)
            results.append({"words": list(pack_dball(out))})
        elif op == "sub":
            a = unpack_dball(c["a"], omit_i30_signext_mutant=mut_i30)
            b = unpack_dball(c["b"], omit_i30_signext_mutant=mut_i30)
            out = dball_sub(a, b, omit_sticky_mutant=mut_sticky, omit_trap_prop_mutant=mut_trap)
            results.append({"words": list(pack_dball(out))})
        elif op == "mul":
            a = unpack_dball(c["a"], omit_i30_signext_mutant=mut_i30)
            b = unpack_dball(c["b"], omit_i30_signext_mutant=mut_i30)
            out = dball_mul(a, b, omit_trap_prop_mutant=mut_trap)
            results.append({"words": list(pack_dball(out))})
        elif op == "div":
            a = unpack_dball(c["a"], omit_i30_signext_mutant=mut_i30)
            b = unpack_dball(c["b"], omit_i30_signext_mutant=mut_i30)
            out = dball_div(a, b, omit_trap_prop_mutant=mut_trap)
            results.append({"words": list(pack_dball(out))})
        elif op == "sub_interval":
            a = unpack_dball(c["a"], omit_i30_signext_mutant=mut_i30)
            b = unpack_dball(c["b"], omit_i30_signext_mutant=mut_i30)
            results.append({"ok": bool(dball_sub_interval(a, b))})
        elif op == "taylor":
            coeffs = tuple(unpack_dball(w, omit_i30_signext_mutant=mut_i30) for w in c["coeffs"])
            rem = unpack_dball(c["rem"], omit_i30_signext_mutant=mut_i30)
            gens = tuple(unpack_dball(w, omit_i30_signext_mutant=mut_i30) for w in c.get("generators", ()))
            x = unpack_dball(c["x"], omit_i30_signext_mutant=mut_i30)
            tm = TaylorZonoModel(L=L, coeffs=coeffs, rem_bound=rem, generators=gens)
            out = tm.eval_poly(x, omit_trap_prop_mutant=mut_trap)
            results.append({"words": list(pack_dball(out))})
        elif op == "silvm_add":
            r0, out_w, steps = run_silvm_dball_op(
                OP_DBALL_ADD,
                L,
                c["a"],
                c["b"],
                omit_sticky_mutant=mut_sticky,
                omit_i30_signext_mutant=mut_i30,
                omit_trap_prop_mutant=mut_trap,
            )
            results.append({"r0": r0, "words": list(out_w), "steps": steps})
        elif op == "silvm_sub":
            r0, out_w, steps = run_silvm_dball_op(
                OP_DBALL_SUB,
                L,
                c["a"],
                c["b"],
                omit_sticky_mutant=mut_sticky,
                omit_i30_signext_mutant=mut_i30,
                omit_trap_prop_mutant=mut_trap,
            )
            results.append({"r0": r0, "words": list(out_w), "steps": steps})
        else:
            raise ValueError(f"Unknown op: {op}")
    sys.stdout.write(json.dumps({"results": results}))
    return 0


def _self_test() -> int:
    # 1. Exact i30 roundtrip including extremes
    for v in (-SIGN30, -E_MAX - 1, -E_MAX, -600, -1, 0, 1, 600, E_MAX, E_MAX + 1, SIGN30 - 1):
        assert decode_i30(encode_i30(v)) == v

    # 2. SilVM-0 == Python bit-exact parity across ALL L in {1, 2, 4, 8} on cliff cases
    for L in VALID_LS:
        one = dball_from_int(L, 1)
        eps = dball_from_dyadic(L, 1, -600)
        py_s = dball_add(one, eps)
        assert py_s.trap == 0 and py_s.r_m == 1
        assert not dball_le_cert(py_s, one), f"L={L}: 1+2^-600 must NOT certify <= 1!"
        r0, vm_w, _ = run_silvm_dball_op(OP_DBALL_ADD, L, pack_dball(one), pack_dball(eps))
        assert r0 == 1 and vm_w == pack_dball(py_s), f"SilVM mismatch at L={L}: {vm_w} vs {pack_dball(py_s)}"
        r0_le, _, _ = run_silvm_dball_op(OP_DBALL_ADD_LE_CERT, L, pack_dball(one), pack_dball(eps), pack_dball(one))
        assert r0_le == 0, f"SilVM LE_CERT must return 0 on 1+2^-600 <= 1 at L={L}"
        # Verify SM-14 mutant returns r0_le == 1!
        r0_mut, _, _ = run_silvm_dball_op(
            OP_DBALL_ADD_LE_CERT, L, pack_dball(one), pack_dball(eps), pack_dball(one), omit_sticky_mutant=True
        )
        assert r0_mut == 1, f"SM-14 mutant expected r0=1 at L={L}"

        # r_m = 0xFFFFFFFFFFFFFFFF carry bump & overflow trap
        b_rmax = DBall(L=L, sign=0, trap=0, e_m=0, m=1, e_r=0, r_m=MASK64)
        b_small = DBall(L=L, sign=0, trap=0, e_m=0, m=0, e_r=-64, r_m=1)
        s_rm = dball_add(b_rmax, b_small)
        assert s_rm.trap == 0 and s_rm.r_m == (1 << 63) and s_rm.e_r == 1
        r0_rm, vm_rm, _ = run_silvm_dball_op(OP_DBALL_ADD, L, pack_dball(b_rmax), pack_dball(b_small))
        assert r0_rm == 1 and vm_rm == pack_dball(s_rm)

        b_ov = DBall(L=L, sign=0, trap=0, e_m=0, m=1, e_r=E_MAX, r_m=MASK64)
        b_ov2 = DBall(L=L, sign=0, trap=0, e_m=0, m=0, e_r=E_MAX - 64, r_m=1)
        s_ov = dball_add(b_ov, b_ov2)
        assert s_ov.trap == 1
        r0_ov, vm_ov, _ = run_silvm_dball_op(OP_DBALL_ADD, L, pack_dball(b_ov), pack_dball(b_ov2))
        assert r0_ov == 2 and unpack_dball(vm_ov).trap == 1

        # Zero divisor trap
        z_ball = DBall(L=L, sign=0, trap=0, e_m=-10, m=1, e_r=-9, r_m=1)  # contains 0!
        assert dball_div(one, z_ball).trap == 1

    # 3. Elementary functions smoke check (L = 4)
    eg = dball_exp(dball_gamma_euler(4))
    n5040 = dball_from_int(4, 5040)
    robin_5040 = dball_mul(dball_mul(eg, n5040), dball_ln(dball_ln(n5040)))
    sig_5040 = dball_from_int(4, 19344)
    assert dball_lt_cert(robin_5040, sig_5040), "Robin violation at n=5040 must be certified!"
    print("dball_core self-test PASS (L in {1,2,4,8}, SilVM==Py parity, Robin 5040 certified)")
    return 0


if __name__ == "__main__":
    if "--eval-batch" in sys.argv:
        raise SystemExit(_eval_batch_cli())
    raise SystemExit(_self_test())
