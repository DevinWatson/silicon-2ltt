// Pure-Silicon Mathematical "Big Bang" — Apex 2 (Epochs 77..80) Kernel Suite
// (`kernels/apex2_robin_lagarias_dedekind.hip`: Self-Certifying `S128` (`2^-64`)
// Constants `ln(2)`, `gamma`, `exp(gamma)` + `1,048,576`-Integer (`1 <= n <= 2^20`)
// Robin & Lagarias Positivity Certifier + All `27` Exact Robin Exceptions +
// `65,536`-Pair Exact Integer Dedekind Sawtooth Reciprocity & Kubert Invariance +
// `Q = 1..256` Haros Unimodular Farey Traversal & Franel Discrepancy Evaluator).
//
// Zero non-integer types or instructions exist anywhere in this file.
// Mandatory Scope Note: Finite-n evaluations of Lagarias, Robin, Mertens,
// Dedekind, and Franel-Farey quantities say nothing about the zeros of zeta(s)
// over Q; literature equivalences remain on paper_inputs and no route to RH is claimed.

#if defined(BB_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <thread>
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
#define __shared__ __attribute__((shared))
#define BB_SYNC() do { \
    __builtin_amdgcn_fence(__ATOMIC_SEQ_CST, "agent"); \
    __builtin_amdgcn_s_barrier(); \
    __builtin_amdgcn_fence(__ATOMIC_SEQ_CST, "agent"); \
} while (0)
typedef unsigned char uint8_t;
typedef signed char int8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#endif

static constexpr uint32_t A2_N_MAX       = 1048576u; // 2^20
static constexpr uint32_t A2_BLOCK_SZ    = 256u;
static constexpr uint32_t A2_N_BLOCKS    = A2_N_MAX / A2_BLOCK_SZ; // 4,096
static constexpr uint32_t A2_DEDEKIND_M  = 256u;     // 256 x 256 = 65,536 pairs
static constexpr uint32_t A2_FRANEL_QMAX = 256u;     // Farey orders Q = 1..256
static constexpr uint32_t A2_N_CHECKPTS  = 16u;

// ===========================================================================
// Freestanding Two's-Complement 128-Bit (`S128`, scale `1 == 2^64`) & `U256`
// ===========================================================================
struct S128 {
    uint64_t lo;
    uint64_t hi;
};
static_assert(sizeof(S128) == 16, "S128 must be 16 bytes");

struct U256 {
    uint64_t w[4];
};

DEV S128 s128_zero() {
    S128 r = {0ULL, 0ULL};
    return r;
}

DEV S128 s128_from_u64_int(uint64_t v) {
    S128 r = {0ULL, v};
    return r;
}

DEV S128 s128_ulp() {
    S128 r = {1ULL, 0ULL};
    return r;
}

DEV bool s128_is_neg(const S128& a) {
    return (a.hi >> 63u) != 0ULL;
}

DEV bool s128_is_zero(const S128& a) {
    return (a.lo | a.hi) == 0ULL;
}

DEV S128 s128_add(const S128& a, const S128& b) {
    uint64_t lo = a.lo + b.lo;
    uint64_t c  = (lo < a.lo) ? 1ULL : 0ULL;
    S128 r = {lo, a.hi + b.hi + c};
    return r;
}

DEV S128 s128_neg(const S128& a) {
    uint64_t lo = (~a.lo) + 1ULL;
    uint64_t c  = (lo == 0ULL) ? 1ULL : 0ULL;
    S128 r = {lo, (~a.hi) + c};
    return r;
}

DEV S128 s128_sub(const S128& a, const S128& b) {
    return s128_add(a, s128_neg(b));
}

DEV S128 s128_abs_u(const S128& a) {
    return s128_is_neg(a) ? s128_neg(a) : a;
}

DEV int s128_cmp(const S128& a, const S128& b) {
    bool na = s128_is_neg(a);
    bool nb = s128_is_neg(b);
    if (na != nb) return na ? -1 : 1;
    if (a.hi != b.hi) return (a.hi < b.hi) ? -1 : 1;
    if (a.lo != b.lo) return (a.lo < b.lo) ? -1 : 1;
    return 0;
}

DEV bool u128_ge(const S128& a, const S128& b) {
    if (a.hi != b.hi) return a.hi > b.hi;
    return a.lo >= b.lo;
}

DEV S128 s128_shl(const S128& a, uint32_t sh) {
    if (sh == 0u) return a;
    if (sh >= 128u) return s128_zero();
    if (sh >= 64u) {
        S128 r = {0ULL, a.lo << (sh - 64u)};
        return r;
    }
    S128 r = {a.lo << sh, (a.hi << sh) | (a.lo >> (64u - sh))};
    return r;
}

DEV S128 u128_shr_floor(const S128& a, uint32_t sh) {
    if (sh == 0u) return a;
    if (sh >= 128u) return s128_zero();
    if (sh >= 64u) {
        S128 r = {a.hi >> (sh - 64u), 0ULL};
        return r;
    }
    S128 r = {(a.lo >> sh) | (a.hi << (64u - sh)), a.hi >> sh};
    return r;
}

DEV S128 u128_shr_ceil(const S128& a, uint32_t sh) {
    if (sh == 0u) return a;
    S128 fl = u128_shr_floor(a, sh);
    bool rem = false;
    if (sh >= 128u) {
        rem = !s128_is_zero(a);
    } else if (sh >= 64u) {
        uint64_t mask = (sh == 64u) ? 0ULL : ((1ULL << (sh - 64u)) - 1ULL);
        rem = (a.lo != 0ULL) || ((a.hi & mask) != 0ULL);
    } else {
        uint64_t mask = (1ULL << sh) - 1ULL;
        rem = (a.lo & mask) != 0ULL;
    }
    return rem ? s128_add(fl, s128_ulp()) : fl;
}

DEV S128 s128_mul_u32(const S128& a, uint32_t m) {
    S128 acc = s128_zero();
    S128 cur = a;
    uint32_t v = m;
    while (v != 0u) {
        if ((v & 1u) != 0u) acc = s128_add(acc, cur);
        cur = s128_add(cur, cur);
        v >>= 1u;
    }
    return acc;
}

DEV void mul64_u128_a2(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) {
    uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32u;
    uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32u;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    lo = (p00 & 0xFFFFFFFFULL) | (mid << 32u);
    hi = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
}

DEV U256 u128_mul_u256(const S128& a, const S128& b) {
    U256 p = {{0ULL, 0ULL, 0ULL, 0ULL}};
    uint64_t av[2] = {a.lo, a.hi};
    uint64_t bv[2] = {b.lo, b.hi};
    for (uint32_t i = 0u; i < 2u; ++i) {
        uint64_t carry = 0ULL;
        for (uint32_t j = 0u; j < 2u; ++j) {
            uint64_t lo, hi;
            mul64_u128_a2(av[i], bv[j], lo, hi);
            uint64_t s1 = p.w[i + j] + lo;
            uint64_t c1 = (s1 < p.w[i + j]) ? 1ULL : 0ULL;
            uint64_t s2 = s1 + carry;
            uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
            p.w[i + j] = s2;
            carry = hi + c1 + c2;
        }
        p.w[i + 2u] += carry;
    }
    return p;
}

DEV S128 s128_mul_pos_lo(const S128& a, const S128& b) {
    U256 p = u128_mul_u256(a, b);
    S128 r = {p.w[1], p.w[2]};
    return r;
}

DEV S128 s128_mul_pos_hi(const S128& a, const S128& b) {
    U256 p = u128_mul_u256(a, b);
    S128 r = {p.w[1], p.w[2]};
    if (p.w[0] != 0ULL) r = s128_add(r, s128_ulp());
    return r;
}

DEV void s128_mul_signed_fc(const S128& a, const S128& b, S128& fl, S128& cl) {
    bool neg = s128_is_neg(a) ^ s128_is_neg(b);
    S128 ua = s128_abs_u(a);
    S128 ub = s128_abs_u(b);
    U256 p  = u128_mul_u256(ua, ub);
    S128 q  = {p.w[1], p.w[2]};
    bool rem = (p.w[0] != 0ULL);
    if (!neg) {
        fl = q;
        cl = rem ? s128_add(q, s128_ulp()) : q;
    } else {
        cl = s128_neg(q);
        fl = rem ? s128_neg(s128_add(q, s128_ulp())) : cl;
    }
}

DEV void s128_mul_iv(
    const S128& a_lo, const S128& a_hi,
    const S128& b_lo, const S128& b_hi,
    S128& out_lo, S128& out_hi)
{
    S128 fl0, cl0, fl1, cl1, fl2, cl2, fl3, cl3;
    s128_mul_signed_fc(a_lo, b_lo, fl0, cl0);
    s128_mul_signed_fc(a_lo, b_hi, fl1, cl1);
    s128_mul_signed_fc(a_hi, b_lo, fl2, cl2);
    s128_mul_signed_fc(a_hi, b_hi, fl3, cl3);
    out_lo = fl0;
    if (s128_cmp(fl1, out_lo) < 0) out_lo = fl1;
    if (s128_cmp(fl2, out_lo) < 0) out_lo = fl2;
    if (s128_cmp(fl3, out_lo) < 0) out_lo = fl3;
    out_hi = cl0;
    if (s128_cmp(cl1, out_hi) > 0) out_hi = cl1;
    if (s128_cmp(cl2, out_hi) > 0) out_hi = cl2;
    if (s128_cmp(cl3, out_hi) > 0) out_hi = cl3;
}

// Unsigned division of `S128` (`>= 0`) by `uint32_t d >= 1` (`floor` and `ceil`)
DEV void u128_div_u32_fc(const S128& a, uint32_t d, S128& fl, S128& cl) {
    uint64_t d64 = static_cast<uint64_t>(d);
    uint64_t q_hi = a.hi / d64;
    uint64_t rem  = a.hi % d64;
    uint64_t q_lo = 0ULL;
    for (int bit = 63; bit >= 0; --bit) {
        rem = (rem << 1u) | ((a.lo >> static_cast<uint32_t>(bit)) & 1ULL);
        if (rem >= d64) {
            rem -= d64;
            q_lo |= (1ULL << static_cast<uint32_t>(bit));
        }
    }
    fl.lo = q_lo;
    fl.hi = q_hi;
    cl = (rem != 0ULL) ? s128_add(fl, s128_ulp()) : fl;
}

// Exact `[floor((num * 2^64) / den), ceil((num * 2^64) / den)]` for `0 <= num < den < 2^88`
DEV void u128_div_2p64_frac_fc(const S128& num, const S128& den, S128& fl, S128& cl) {
    S128 rem = num;
    uint64_t q = 0ULL;
    for (int bit = 63; bit >= 0; --bit) {
        rem = s128_shl(rem, 1u);
        if (u128_ge(rem, den)) {
            rem = s128_sub(rem, den);
            q |= (1ULL << static_cast<uint32_t>(bit));
        }
    }
    fl.lo = q;
    fl.hi = 0ULL;
    cl = (!s128_is_zero(rem)) ? s128_add(fl, s128_ulp()) : fl;
}

// Exact `[floor(2^64 / m), ceil(2^64 / m)]` for `1 <= m <= 2^31` in ONE 64-bit divide!
DEV void inv_u32_s128_fc(uint32_t m, S128& inv_lo, S128& inv_hi) {
    if (m == 1u) {
        inv_lo = s128_from_u64_int(1ULL);
        inv_hi = inv_lo;
        return;
    }
    uint64_t m64 = static_cast<uint64_t>(m);
    uint64_t q = 0xFFFFFFFFFFFFFFFFULL / m64;
    uint64_t r = (0xFFFFFFFFFFFFFFFFULL % m64) + 1ULL;
    if (r == m64) {
        q += 1ULL;
        r = 0ULL;
    }
    inv_lo.lo = q;
    inv_lo.hi = 0ULL;
    inv_hi.lo = (r != 0ULL) ? (q + 1ULL) : q;
    inv_hi.hi = 0ULL;
}

// ===========================================================================
// Certified `S128` (`2^-64`) Elementary Enclosures: `s128_ln_iv` & `s128_exp_iv`
// ===========================================================================
DEV uint32_t u128_msb_index(const S128& x) {
    if (x.hi != 0ULL) {
        uint32_t b = 63u;
        while (((x.hi >> b) & 1ULL) == 0ULL) --b;
        return 64u + b;
    }
    uint32_t b = 63u;
    while (b > 0u && ((x.lo >> b) & 1ULL) == 0ULL) --b;
    return b;
}

DEV void s128_ln_scalar_iv(
    const S128& X,
    const S128& ln2_lo,
    const S128& ln2_hi,
    S128& out_lo,
    S128& out_hi)
{
    uint32_t msb = u128_msb_index(X);
    int32_t k = static_cast<int32_t>(msb) - 64;
    S128 P_k = s128_shl(s128_ulp(), static_cast<uint32_t>(64 + k));
    // Check `3 * X > 4 * P_k` so `|X - P_k| / (X + P_k) <= 1/5`
    S128 three_X = s128_add(s128_add(X, X), X);
    S128 four_Pk = s128_shl(P_k, 2u);
    if (u128_ge(three_X, four_Pk) && s128_cmp(three_X, four_Pk) > 0) {
        k += 1;
        P_k = s128_shl(P_k, 1u);
    }

    S128 a_lo = s128_zero();
    S128 a_hi = s128_zero();
    bool ge = (s128_cmp(X, P_k) >= 0);
    if (s128_cmp(X, P_k) != 0) {
        S128 num = ge ? s128_sub(X, P_k) : s128_sub(P_k, X);
        S128 den = s128_add(X, P_k);
        S128 t_lo, t_hi;
        u128_div_2p64_frac_fc(num, den, t_lo, t_hi);
        S128 t2_lo = s128_mul_pos_lo(t_lo, t_lo);
        S128 t2_hi = s128_mul_pos_hi(t_hi, t_hi);
        S128 cur_lo = t_lo;
        S128 cur_hi = t_hi;
        for (uint32_t j = 0u; j < 17u; ++j) {
            uint32_t d = 2u * j + 1u;
            S128 two_lo = s128_add(cur_lo, cur_lo);
            S128 two_hi = s128_add(cur_hi, cur_hi);
            S128 term_lo, dummy_hi, dummy_lo, term_hi;
            u128_div_u32_fc(two_lo, d, term_lo, dummy_hi);
            u128_div_u32_fc(two_hi, d, dummy_lo, term_hi);
            a_lo = s128_add(a_lo, term_lo);
            a_hi = s128_add(a_hi, term_hi);
            cur_lo = s128_mul_pos_lo(cur_lo, t2_lo);
            cur_hi = s128_mul_pos_hi(cur_hi, t2_hi);
        }
        // Geometric tail `2 * sum_{j>=17} t^{2j+1}/(2j+1) <= (5/84) * t^35 < cur_hi`
        a_hi = s128_add(a_hi, cur_hi);
    }

    S128 k_ln2_lo = s128_zero();
    S128 k_ln2_hi = s128_zero();
    if (k > 0) {
        uint32_t uk = static_cast<uint32_t>(k);
        k_ln2_lo = s128_mul_u32(ln2_lo, uk);
        k_ln2_hi = s128_mul_u32(ln2_hi, uk);
    } else if (k < 0) {
        uint32_t uk = static_cast<uint32_t>(-k);
        k_ln2_lo = s128_neg(s128_mul_u32(ln2_hi, uk));
        k_ln2_hi = s128_neg(s128_mul_u32(ln2_lo, uk));
    }

    if (ge) {
        out_lo = s128_add(k_ln2_lo, a_lo);
        out_hi = s128_add(k_ln2_hi, a_hi);
    } else {
        out_lo = s128_sub(k_ln2_lo, a_hi);
        out_hi = s128_sub(k_ln2_hi, a_lo);
    }
}

DEV void s128_ln_iv(
    const S128& x_lo,
    const S128& x_hi,
    const S128& ln2_lo,
    const S128& ln2_hi,
    S128& out_lo,
    S128& out_hi)
{
    S128 d_hi, d_lo;
    s128_ln_scalar_iv(x_lo, ln2_lo, ln2_hi, out_lo, d_hi);
    s128_ln_scalar_iv(x_hi, ln2_lo, ln2_hi, d_lo, out_hi);
}

DEV S128 s128_exp_scalar_lo(const S128& x_lo, const S128& ln2_hi) {
    uint32_t k = 0u;
    while (s128_cmp(s128_mul_u32(ln2_hi, k + 1u), x_lo) <= 0) {
        ++k;
    }
    S128 r_lo   = s128_sub(x_lo, s128_mul_u32(ln2_hi, k));
    S128 acc_lo = s128_from_u64_int(1ULL);
    S128 term   = acc_lo;
    for (uint32_t j = 1u; j <= 27u; ++j) {
        S128 prod = s128_mul_pos_lo(term, r_lo);
        S128 next_fl, next_cl;
        u128_div_u32_fc(prod, j, next_fl, next_cl);
        term   = next_fl;
        acc_lo = s128_add(acc_lo, term);
    }
    return s128_shl(acc_lo, k);
}

DEV S128 s128_exp_scalar_hi(const S128& x_hi, const S128& ln2_lo, const S128& ln2_hi) {
    uint32_t k = 0u;
    while (s128_cmp(s128_mul_u32(ln2_hi, k + 1u), x_hi) <= 0) {
        ++k;
    }
    S128 r_hi   = s128_sub(x_hi, s128_mul_u32(ln2_lo, k));
    S128 acc_hi = s128_from_u64_int(1ULL);
    S128 term   = acc_hi;
    for (uint32_t j = 1u; j <= 27u; ++j) {
        S128 prod = s128_mul_pos_hi(term, r_hi);
        S128 next_fl, next_cl;
        u128_div_u32_fc(prod, j, next_fl, next_cl);
        term   = next_cl;
        acc_hi = s128_add(acc_hi, term);
    }
    S128 prod28 = s128_mul_pos_hi(term, r_hi);
    S128 t28_fl, t28_cl;
    u128_div_u32_fc(prod28, 28u, t28_fl, t28_cl);
    acc_hi = s128_add(acc_hi, s128_add(t28_cl, t28_cl));
    return s128_shl(acc_hi, k);
}

DEV void s128_exp_iv(
    const S128& x_lo,
    const S128& x_hi,
    const S128& ln2_lo,
    const S128& ln2_hi,
    S128& out_lo,
    S128& out_hi)
{
    out_lo = s128_exp_scalar_lo(x_lo, ln2_hi);
    out_hi = s128_exp_scalar_hi(x_hi, ln2_lo, ln2_hi);
}

// ===========================================================================
// Output & Checkpoint Structs (`0` non-integer fields)
// ===========================================================================
struct A2ConstantsOut {
    S128 ln2_lo;
    S128 ln2_hi;
    S128 gamma_lo;
    S128 gamma_hi;
    S128 egamma_lo;
    S128 egamma_hi;
};
static_assert(sizeof(A2ConstantsOut) == 96, "A2ConstantsOut must be 96 bytes");

struct A2BlockSummary {
    uint32_t lag_pass;
    uint32_t lag_fail;
    uint32_t lag_undecided;
    uint32_t rob_pass;
    uint32_t rob_exc;
    uint32_t rob_undecided;
    int32_t  mu_sum;
    uint32_t prime_count;
    uint64_t max_sigma1;
    uint32_t argmax_sigma1_n;
    uint32_t first_rob_exc_n;
    uint32_t last_rob_exc_n;
    uint32_t pad[3];
};
static_assert(sizeof(A2BlockSummary) == 64, "A2BlockSummary must be 64 bytes");

struct A2RobinExcRecord {
    uint32_t n;
    uint32_t pad;
    uint64_t sigma1;
    S128     robin_lo;
    S128     robin_hi;
};
static_assert(sizeof(A2RobinExcRecord) == 48, "A2RobinExcRecord must be 48 bytes");

struct A2CheckpointRecord {
    uint32_t n;
    int32_t  mu;
    uint64_t sigma1;
    S128     H_lo;
    S128     H_hi;
    S128     lag_rhs_lo;
    S128     lag_rhs_hi;
    S128     rob_rhs_lo;
    S128     rob_rhs_hi;
    uint32_t lag_status;
    uint32_t rob_status;
    uint64_t pad;
};
static_assert(sizeof(A2CheckpointRecord) == 128, "A2CheckpointRecord must be 128 bytes");

struct A2DedekindRowSummary {
    uint32_t coprime_pairs;
    uint32_t recip_pass;
    uint32_t zero_rem_pass;
    uint32_t kubert_pass;
    int64_t  sum_s12_coprime;
    int64_t  max_abs_s12;
};
static_assert(sizeof(A2DedekindRowSummary) == 32, "A2DedekindRowSummary must be 32 bytes");

struct A2FranelRecord {
    uint32_t Q;
    uint32_t farey_len;        // Phi(Q) = sum_{m=1}^Q phi(m)
    uint32_t unimodular_ok;    // 1 iff every step had p_{i} q_{i-1} - p_{i-1} q_i == 1
    uint32_t endpoint_ok;      // 1 iff terminal fraction reached 1/1
    uint64_t raw_sq_num_sum;   // sum_{i=1}^Phi (Phi * p_i - i * q_i)^2
    uint64_t pad;
    S128     franel_lo;        // certified lower bound on J(Q) * 2^64
    S128     franel_hi;        // certified upper bound on J(Q) * 2^64
};
static_assert(sizeof(A2FranelRecord) == 64, "A2FranelRecord must be 64 bytes");

// ===========================================================================
// Kernel 1: Self-Certifying Constants (`ln(2)`, `gamma`, `exp(gamma)`) at `2^-96 -> 2^-64`
// ===========================================================================
DEV void u128_inv_u32_scale96_fc(uint32_t m, S128& fl, S128& cl) {
    S128 one96 = {0ULL, 1ULL << 32u};
    u128_div_u32_fc(one96, m, fl, cl);
}

DEV void a2_self_cert_constants_body(A2ConstantsOut& out) {
    // 1. Compute `ln(2) = 2 * atanh(1/3)` at `scale = 2^96` (`35` terms: `3^-71 < 2^-112`)
    S128 cur_lo, cur_hi;
    u128_inv_u32_scale96_fc(3u, cur_lo, cur_hi);
    S128 ln2_96_lo = s128_zero();
    S128 ln2_96_hi = s128_zero();
    for (uint32_t j = 0u; j < 35u; ++j) {
        uint32_t d = 2u * j + 1u;
        S128 two_lo = s128_add(cur_lo, cur_lo);
        S128 two_hi = s128_add(cur_hi, cur_hi);
        S128 t_lo, dummy_hi, dummy_lo, t_hi;
        u128_div_u32_fc(two_lo, d, t_lo, dummy_hi);
        u128_div_u32_fc(two_hi, d, dummy_lo, t_hi);
        ln2_96_lo = s128_add(ln2_96_lo, t_lo);
        ln2_96_hi = s128_add(ln2_96_hi, t_hi);
        u128_div_u32_fc(cur_lo, 9u, cur_lo, dummy_hi);
        u128_div_u32_fc(cur_hi, 9u, dummy_lo, cur_hi);
    }
    ln2_96_hi = s128_add(ln2_96_hi, cur_hi); // geometric tail `< cur_hi`

    out.ln2_lo = u128_shr_floor(ln2_96_lo, 32u);
    out.ln2_hi = u128_shr_ceil(ln2_96_hi, 32u);

    // 2. Sum `H_M` for `M = 16,384 = 2^14` at `scale = 2^96`
    S128 H_96_lo = s128_zero();
    S128 H_96_hi = s128_zero();
    for (uint32_t m = 1u; m <= 16384u; ++m) {
        S128 ilo, ihi;
        u128_inv_u32_scale96_fc(m, ilo, ihi);
        H_96_lo = s128_add(H_96_lo, ilo);
        H_96_hi = s128_add(H_96_hi, ihi);
    }

    // 3. Euler-Maclaurin at `M = 2^14`:
    //    `gamma in [H_M - 14*ln2 - 1/(2M) + 1/(12 M^2) - 1/(120 M^4), ... + 1/(252 M^6)]`
    S128 half_M_96 = {0ULL, 1ULL << (32u - 15u)}; // exact `2^{96 - 15} = 2^81`
    S128 num_t2    = {0ULL, 1ULL << (68u - 64u)}; // `2^{96 - 28} = 2^68`
    S128 t2_lo, t2_hi;
    u128_div_u32_fc(num_t2, 12u, t2_lo, t2_hi);

    S128 num_t4    = {1ULL << 40u, 0ULL};         // `2^{96 - 56} = 2^40`
    S128 t4_lo, t4_hi;
    u128_div_u32_fc(num_t4, 120u, t4_lo, t4_hi);

    S128 num_t6    = {1ULL << 12u, 0ULL};         // `2^{96 - 84} = 2^12 = 4096`
    S128 t6_lo, t6_hi;
    u128_div_u32_fc(num_t6, 252u, t6_lo, t6_hi);

    S128 lnM_96_lo = s128_mul_u32(ln2_96_lo, 14u);
    S128 lnM_96_hi = s128_mul_u32(ln2_96_hi, 14u);

    S128 gam_96_lo = s128_sub(H_96_lo, lnM_96_hi);
    gam_96_lo = s128_sub(gam_96_lo, half_M_96);
    gam_96_lo = s128_add(gam_96_lo, t2_lo);
    gam_96_lo = s128_sub(gam_96_lo, t4_hi);

    S128 gam_96_hi = s128_sub(H_96_hi, lnM_96_lo);
    gam_96_hi = s128_sub(gam_96_hi, half_M_96);
    gam_96_hi = s128_add(gam_96_hi, t2_hi);
    gam_96_hi = s128_sub(gam_96_hi, t4_lo);
    gam_96_hi = s128_add(gam_96_hi, t6_hi);

    out.gamma_lo = u128_shr_floor(gam_96_lo, 32u);
    out.gamma_hi = u128_shr_ceil(gam_96_hi, 32u);

    // 4. Certified `exp(gamma)` via `s128_exp_iv`
    s128_exp_iv(out.gamma_lo, out.gamma_hi, out.ln2_lo, out.ln2_hi, out.egamma_lo, out.egamma_hi);
}

struct ParamsA2Consts {
    A2ConstantsOut* out;
};

KERNEL void k_a2_constants_self_cert(ParamsA2Consts p) {
#if !defined(BB_HOST_MAIN)
    if (__builtin_amdgcn_workitem_id_x() == 0u && __builtin_amdgcn_workgroup_id_x() == 0u) {
        a2_self_cert_constants_body(p.out[0]);
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Kernel 2A & 2B: Harmonic Prefix Scan Across `4,096` Blocks (`n = 1..1,048,576`)
// ===========================================================================
struct ParamsA2HarmChunks {
    S128* chunk_lo;
    S128* chunk_hi;
};

KERNEL void k_a2_harm_chunk_sums(ParamsA2HarmChunks p) {
#if !defined(BB_HOST_MAIN)
    uint32_t gid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (gid < A2_N_BLOCKS) {
        uint32_t base = gid * A2_BLOCK_SZ;
        S128 slo = s128_zero();
        S128 shi = s128_zero();
        for (uint32_t t = 1u; t <= A2_BLOCK_SZ; ++t) {
            S128 ilo, ihi;
            inv_u32_s128_fc(base + t, ilo, ihi);
            slo = s128_add(slo, ilo);
            shi = s128_add(shi, ihi);
        }
        p.chunk_lo[gid] = slo;
        p.chunk_hi[gid] = shi;
    }
#else
    (void)p;
#endif
}

struct ParamsA2HarmPrefix {
    const S128* chunk_lo;
    const S128* chunk_hi;
    S128* prefix_lo;
    S128* prefix_hi;
};

KERNEL void k_a2_harm_prefix(ParamsA2HarmPrefix p) {
#if !defined(BB_HOST_MAIN)
    if (__builtin_amdgcn_workitem_id_x() == 0u && __builtin_amdgcn_workgroup_id_x() == 0u) {
        S128 alo = s128_zero();
        S128 ahi = s128_zero();
        p.prefix_lo[0] = alo;
        p.prefix_hi[0] = ahi;
        for (uint32_t b = 0u; b < A2_N_BLOCKS; ++b) {
            alo = s128_add(alo, p.chunk_lo[b]);
            ahi = s128_add(ahi, p.chunk_hi[b]);
            p.prefix_lo[b + 1u] = alo;
            p.prefix_hi[b + 1u] = ahi;
        }
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Kernel 3: `1,048,576`-Integer Robin & Lagarias Certifier + Mertens + Checkpoints
// ===========================================================================
DEV void factor_sigma1_mu(uint32_t n, uint64_t& sigma1, int32_t& mu, uint32_t& is_prime) {
    if (n == 1u) {
        sigma1   = 1ULL;
        mu       = 1;
        is_prime = 0u;
        return;
    }
    uint32_t rem = n;
    sigma1       = 1ULL;
    mu           = 1;
    uint32_t omega_total = 0u;

    if ((rem & 1u) == 0u) {
        uint32_t e = 0u;
        uint64_t p_sum = 1ULL;
        uint64_t p_pow = 1ULL;
        while ((rem & 1u) == 0u) {
            rem >>= 1u;
            ++e;
            p_pow <<= 1u;
            p_sum += p_pow;
        }
        sigma1 *= p_sum;
        omega_total += e;
        if (e > 1u) mu = 0;
        else mu = -mu;
    }
    for (uint32_t d = 3u; d * d <= rem; d += 2u) {
        if (rem % d == 0u) {
            uint32_t e = 0u;
            uint64_t p_sum = 1ULL;
            uint64_t p_pow = 1ULL;
            uint64_t d64   = static_cast<uint64_t>(d);
            while (rem % d == 0u) {
                rem /= d;
                ++e;
                p_pow *= d64;
                p_sum += p_pow;
            }
            sigma1 *= p_sum;
            omega_total += e;
            if (e > 1u) mu = 0;
            else mu = -mu;
        }
    }
    if (rem > 1u) {
        sigma1 *= (1ULL + static_cast<uint64_t>(rem));
        omega_total += 1u;
        mu = -mu;
    }
    is_prime = (omega_total == 1u) ? 1u : 0u;
}

DEV void eval_robin_lagarias_single(
    uint32_t n,
    const S128& H_lo,
    const S128& H_hi,
    const A2ConstantsOut& c,
    uint64_t& sigma1,
    int32_t& mu,
    uint32_t& is_prime,
    S128& lag_rhs_lo,
    S128& lag_rhs_hi,
    S128& rob_rhs_lo,
    S128& rob_rhs_hi,
    uint32_t& lag_status, // 1 = pass (`sigma1 <= lag_lo`), 2 = fail (`sigma1 > lag_hi`), 3 = undecided
    uint32_t& rob_status  // 0 = n==1, 1 = pass (`sigma1 < rob_lo`), 2 = exc (`sigma1 > rob_hi`), 3 = undecided
) {
    factor_sigma1_mu(n, sigma1, mu, is_prime);
    S128 sig_s128 = s128_from_u64_int(sigma1);

    // 1. Lagarias RHS: `H_n + exp(H_n) * ln(H_n)` (note `H_n >= 1`, so `ln(H_n) >= 0`)
    if (n == 1u) {
        lag_rhs_lo = s128_from_u64_int(1ULL);
        lag_rhs_hi = lag_rhs_lo;
    } else {
        S128 lnH_lo, lnH_hi, expH_lo, expH_hi;
        s128_ln_iv(H_lo, H_hi, c.ln2_lo, c.ln2_hi, lnH_lo, lnH_hi);
        s128_exp_iv(H_lo, H_hi, c.ln2_lo, c.ln2_hi, expH_lo, expH_hi);
        S128 prod_lo = s128_mul_pos_lo(expH_lo, lnH_lo);
        S128 prod_hi = s128_mul_pos_hi(expH_hi, lnH_hi);
        lag_rhs_lo = s128_add(H_lo, prod_lo);
        lag_rhs_hi = s128_add(H_hi, prod_hi);
    }

    if (s128_cmp(sig_s128, lag_rhs_lo) <= 0) lag_status = 1u;
    else if (s128_cmp(sig_s128, lag_rhs_hi) > 0) lag_status = 2u;
    else lag_status = 3u;

    // 2. Robin RHS for `n >= 2`: `exp(gamma) * n * ln(ln(n))`
    if (n == 1u) {
        rob_rhs_lo = s128_zero();
        rob_rhs_hi = s128_zero();
        rob_status = 0u;
    } else {
        S128 n_s128 = s128_from_u64_int(static_cast<uint64_t>(n));
        S128 lnn_lo, lnn_hi, lnln_lo, lnln_hi;
        s128_ln_iv(n_s128, n_s128, c.ln2_lo, c.ln2_hi, lnn_lo, lnn_hi);
        s128_ln_iv(lnn_lo, lnn_hi, c.ln2_lo, c.ln2_hi, lnln_lo, lnln_hi);
        S128 egn_lo = s128_mul_pos_lo(c.egamma_lo, n_s128);
        S128 egn_hi = s128_mul_pos_hi(c.egamma_hi, n_s128);
        s128_mul_iv(egn_lo, egn_hi, lnln_lo, lnln_hi, rob_rhs_lo, rob_rhs_hi);
        if (s128_cmp(sig_s128, rob_rhs_lo) < 0) rob_status = 1u;
        else if (s128_cmp(sig_s128, rob_rhs_hi) > 0) rob_status = 2u;
        else rob_status = 3u;
    }
}

struct ParamsA2Certifier {
    const A2ConstantsOut* consts;
    const S128* prefix_lo;
    const S128* prefix_hi;
    const uint32_t* checkpt_ns;
    A2BlockSummary* block_out;
    A2RobinExcRecord* exc_slots;
    A2CheckpointRecord* checkpt_out;
};

KERNEL void k_a2a_robin_lagarias_1m_certifier(ParamsA2Certifier p) {
#if !defined(BB_HOST_MAIN)
    __shared__ S128 sh_lo[A2_BLOCK_SZ];
    __shared__ S128 sh_hi[A2_BLOCK_SZ];
    __shared__ uint32_t sh_lag_pass[A2_BLOCK_SZ];
    __shared__ uint32_t sh_lag_fail[A2_BLOCK_SZ];
    __shared__ uint32_t sh_lag_undec[A2_BLOCK_SZ];
    __shared__ uint32_t sh_rob_pass[A2_BLOCK_SZ];
    __shared__ uint32_t sh_rob_exc[A2_BLOCK_SZ];
    __shared__ uint32_t sh_rob_undec[A2_BLOCK_SZ];
    __shared__ int32_t  sh_mu[A2_BLOCK_SZ];
    __shared__ uint32_t sh_prime[A2_BLOCK_SZ];
    __shared__ uint64_t sh_sig[A2_BLOCK_SZ];

    uint32_t bid = __builtin_amdgcn_workgroup_id_x();
    uint32_t tid = __builtin_amdgcn_workitem_id_x();
    if (bid >= A2_N_BLOCKS) return;

    uint32_t n = bid * A2_BLOCK_SZ + tid + 1u;
    S128 ilo, ihi;
    inv_u32_s128_fc(n, ilo, ihi);
    sh_lo[tid] = ilo;
    sh_hi[tid] = ihi;
    BB_SYNC();

    // Exact inclusive block scan on thread 0 (`256` register adds) + `prefix[bid]`
    if (tid == 0u) {
        S128 alo = p.prefix_lo[bid];
        S128 ahi = p.prefix_hi[bid];
        for (uint32_t i = 0u; i < A2_BLOCK_SZ; ++i) {
            alo = s128_add(alo, sh_lo[i]);
            ahi = s128_add(ahi, sh_hi[i]);
            sh_lo[i] = alo;
            sh_hi[i] = ahi;
        }
    }
    BB_SYNC();

    S128 H_lo = sh_lo[tid];
    S128 H_hi = sh_hi[tid];
    A2ConstantsOut c = p.consts[0];

    uint64_t sigma1 = 0ULL;
    int32_t  mu     = 0;
    uint32_t is_p   = 0u;
    S128 lag_lo, lag_hi, rob_lo, rob_hi;
    uint32_t lag_st = 0u, rob_st = 0u;
    eval_robin_lagarias_single(
        n, H_lo, H_hi, c, sigma1, mu, is_p, lag_lo, lag_hi, rob_lo, rob_hi, lag_st, rob_st
    );

    sh_lag_pass[tid]  = (lag_st == 1u) ? 1u : 0u;
    sh_lag_fail[tid]  = (lag_st == 2u) ? 1u : 0u;
    sh_lag_undec[tid] = (lag_st == 3u) ? 1u : 0u;
    sh_rob_pass[tid]  = (rob_st == 1u) ? 1u : 0u;
    sh_rob_exc[tid]   = (rob_st == 2u) ? 1u : 0u;
    sh_rob_undec[tid] = (rob_st == 3u) ? 1u : 0u;
    sh_mu[tid]        = mu;
    sh_prime[tid]     = is_p;
    sh_sig[tid]       = sigma1;

    if (n <= 5120u) {
        A2RobinExcRecord rec;
        rec.n        = (rob_st == 2u) ? n : 0u;
        rec.pad      = rob_st;
        rec.sigma1   = sigma1;
        rec.robin_lo = rob_lo;
        rec.robin_hi = rob_hi;
        p.exc_slots[n - 1u] = rec;
    }

    for (uint32_t k = 0u; k < A2_N_CHECKPTS; ++k) {
        if (p.checkpt_ns[k] == n) {
            A2CheckpointRecord cp;
            cp.n          = n;
            cp.mu         = mu;
            cp.sigma1     = sigma1;
            cp.H_lo       = H_lo;
            cp.H_hi       = H_hi;
            cp.lag_rhs_lo = lag_lo;
            cp.lag_rhs_hi = lag_hi;
            cp.rob_rhs_lo = rob_lo;
            cp.rob_rhs_hi = rob_hi;
            cp.lag_status = lag_st;
            cp.rob_status = rob_st;
            cp.pad        = 0ULL;
            p.checkpt_out[k] = cp;
        }
    }
    BB_SYNC();

    if (tid == 0u) {
        A2BlockSummary bs;
        bs.lag_pass        = 0u;
        bs.lag_fail        = 0u;
        bs.lag_undecided   = 0u;
        bs.rob_pass        = 0u;
        bs.rob_exc         = 0u;
        bs.rob_undecided   = 0u;
        bs.mu_sum          = 0;
        bs.prime_count     = 0u;
        bs.max_sigma1      = 0ULL;
        bs.argmax_sigma1_n = 0u;
        bs.first_rob_exc_n = 0u;
        bs.last_rob_exc_n  = 0u;
        bs.pad[0] = 0u; bs.pad[1] = 0u; bs.pad[2] = 0u;
        for (uint32_t i = 0u; i < A2_BLOCK_SZ; ++i) {
            uint32_t ni = bid * A2_BLOCK_SZ + i + 1u;
            bs.lag_pass      += sh_lag_pass[i];
            bs.lag_fail      += sh_lag_fail[i];
            bs.lag_undecided += sh_lag_undec[i];
            bs.rob_pass      += sh_rob_pass[i];
            bs.rob_exc       += sh_rob_exc[i];
            bs.rob_undecided += sh_rob_undec[i];
            bs.mu_sum        += sh_mu[i];
            bs.prime_count   += sh_prime[i];
            if (sh_sig[i] > bs.max_sigma1) {
                bs.max_sigma1      = sh_sig[i];
                bs.argmax_sigma1_n = ni;
            }
            if (sh_rob_exc[i] != 0u) {
                if (bs.first_rob_exc_n == 0u) bs.first_rob_exc_n = ni;
                bs.last_rob_exc_n = ni;
            }
        }
        p.block_out[bid] = bs;
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Kernel 4: `65,536`-Pair Exact Dedekind Reciprocity & Kubert Invariance
//           + `Q = 1..256` Haros Farey Traversal & Franel Discrepancy
// ===========================================================================
DEV uint32_t gcd_u32_a2(uint32_t a, uint32_t b) {
    while (b != 0u) {
        uint32_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

// Raw sawtooth sum `4 * b^2 * s(a, b) = sum_{m=1}^{b-1} saw2b(m, b) * saw2b((m*a)%b, b)`
DEV int64_t dedekind_raw_sum_4b2(uint32_t a, uint32_t b) {
    int64_t acc = 0LL;
    int64_t b64 = static_cast<int64_t>(b);
    for (uint32_t m = 1u; m < b; ++m) {
        uint32_t r = (m * a) % b;
        if (r != 0u) {
            int64_t s1 = 2LL * static_cast<int64_t>(m) - b64;
            int64_t s2 = 2LL * static_cast<int64_t>(r) - b64;
            acc += s1 * s2;
        }
    }
    return acc;
}

// For coprime `(a, b)`, computes `S_12(a, b) = 12 * b * s(a, b) = (3 * raw) / b` and `rem_zero`
DEV int64_t dedekind_s12_coprime(uint32_t a, uint32_t b, bool& rem_zero) {
    int64_t num = 3LL * dedekind_raw_sum_4b2(a, b);
    int64_t b64 = static_cast<int64_t>(b);
    rem_zero = ((num % b64) == 0LL);
    return num / b64;
}

DEV void eval_dedekind_pair(
    uint32_t a, uint32_t b,
    uint32_t& is_coprime,
    uint32_t& recip_ok,
    uint32_t& rem_ok,
    uint32_t& kubert_ok,
    int64_t&  s12_val)
{
    uint32_t g  = gcd_u32_a2(a, b);
    uint32_t ap = a / g;
    uint32_t bp = b / g;
    bool rz_ab = false, rz_ba = false;
    int64_t s12_ap_bp = dedekind_s12_coprime(ap, bp, rz_ab);
    int64_t s12_bp_ap = dedekind_s12_coprime(bp, ap, rz_ba);

    // Kubert distribution law: `3 * raw_4b2(a, b) == g * b * S_12(a/g, b/g)`
    int64_t raw_ab = dedekind_raw_sum_4b2(a, b);
    kubert_ok = (3LL * raw_ab == static_cast<int64_t>(g) * static_cast<int64_t>(b) * s12_ap_bp) ? 1u : 0u;

    if (g == 1u) {
        is_coprime = 1u;
        s12_val    = s12_ap_bp;
        rem_ok     = (rz_ab && rz_ba) ? 1u : 0u;
        int64_t a64 = static_cast<int64_t>(a);
        int64_t b64 = static_cast<int64_t>(b);
        int64_t lhs = a64 * s12_ap_bp + b64 * s12_bp_ap;
        int64_t rhs = a64 * a64 + b64 * b64 - 3LL * a64 * b64 + 1LL;
        recip_ok    = (lhs == rhs) ? 1u : 0u;
    } else {
        is_coprime = 0u;
        s12_val    = 0LL;
        rem_ok     = 0u;
        recip_ok   = 0u;
    }
}

DEV A2FranelRecord eval_franel_order_Q(uint32_t Q) {
    A2FranelRecord rec;
    rec.Q              = Q;
    rec.farey_len      = 0u;
    rec.unimodular_ok  = 1u;
    rec.endpoint_ok    = 0u;
    rec.raw_sq_num_sum = 0ULL;
    rec.pad            = 0ULL;
    rec.franel_lo      = s128_zero();
    rec.franel_hi      = s128_zero();

    if (Q == 1u) {
        rec.farey_len     = 1u;
        rec.endpoint_ok   = 1u;
        return rec;
    }

    // Pass 1: Haros traversal to count `Phi(Q)` and verify `p_i * q_{i-1} - p_{i-1} * q_i == 1`
    uint32_t p0 = 0u, q0 = 1u;
    uint32_t p1 = 1u, q1 = Q;
    uint32_t steps = 0u;
    while (true) {
        ++steps;
        int64_t det = static_cast<int64_t>(p1) * static_cast<int64_t>(q0)
                    - static_cast<int64_t>(p0) * static_cast<int64_t>(q1);
        if (det != 1LL) rec.unimodular_ok = 0u;
        if (p1 == 1u && q1 == 1u) {
            rec.endpoint_ok = 1u;
            break;
        }
        uint32_t k  = (Q + q0) / q1;
        uint32_t p2 = k * p1 - p0;
        uint32_t q2 = k * q1 - q0;
        p0 = p1; q0 = q1;
        p1 = p2; q1 = q2;
    }
    rec.farey_len = steps;

    // Pass 2: Accumulate exact `raw_sq_num_sum` and `S128` enclosure of `J(Q)`
    uint64_t Phi = static_cast<uint64_t>(steps);
    p0 = 0u; q0 = 1u;
    p1 = 1u; q1 = Q;
    for (uint32_t i = 1u; i <= steps; ++i) {
        int64_t diff = static_cast<int64_t>(Phi) * static_cast<int64_t>(p1)
                     - static_cast<int64_t>(i) * static_cast<int64_t>(q1);
        uint64_t udiff = (diff < 0LL) ? static_cast<uint64_t>(-diff) : static_cast<uint64_t>(diff);
        uint64_t sq_num = udiff * udiff;
        rec.raw_sq_num_sum += sq_num;

        // Term `sq_num / (Phi * q1)^2` in `S128` (`sq_num <= (Phi * q1)^2 < 2^46`)
        uint64_t den1 = Phi * static_cast<uint64_t>(q1);
        uint64_t den2 = den1 * den1;
        S128 s_num = {sq_num, 0ULL};
        S128 s_den = {den2, 0ULL};
        S128 t_lo, t_hi;
        if (sq_num == 0ULL) {
            t_lo = s128_zero();
            t_hi = s128_zero();
        } else {
            u128_div_2p64_frac_fc(s_num, s_den, t_lo, t_hi);
        }
        rec.franel_lo = s128_add(rec.franel_lo, t_lo);
        rec.franel_hi = s128_add(rec.franel_hi, t_hi);

        if (p1 == 1u && q1 == 1u) break;
        uint32_t k  = (Q + q0) / q1;
        uint32_t p2 = k * p1 - p0;
        uint32_t q2 = k * q1 - q0;
        p0 = p1; q0 = q1;
        p1 = p2; q1 = q2;
    }
    return rec;
}

struct ParamsA2DedekindFranel {
    A2DedekindRowSummary* dedekind_rows;
    A2FranelRecord* franel_out;
};

KERNEL void k_a2b_dedekind_and_franel(ParamsA2DedekindFranel p) {
#if !defined(BB_HOST_MAIN)
    __shared__ uint32_t sh_cop[256];
    __shared__ uint32_t sh_rec[256];
    __shared__ uint32_t sh_rem[256];
    __shared__ uint32_t sh_kub[256];
    __shared__ int64_t  sh_s12[256];

    uint32_t bid = __builtin_amdgcn_workgroup_id_x();
    uint32_t tid = __builtin_amdgcn_workitem_id_x();
    if (bid < A2_DEDEKIND_M) {
        uint32_t a = bid + 1u;
        uint32_t b = tid + 1u;
        uint32_t cop = 0u, rec = 0u, rem = 0u, kub = 0u;
        int64_t s12 = 0LL;
        eval_dedekind_pair(a, b, cop, rec, rem, kub, s12);
        sh_cop[tid] = cop;
        sh_rec[tid] = rec;
        sh_rem[tid] = rem;
        sh_kub[tid] = kub;
        sh_s12[tid] = s12;
        BB_SYNC();
        if (tid == 0u) {
            A2DedekindRowSummary rs = {0u, 0u, 0u, 0u, 0LL, 0LL};
            for (uint32_t i = 0u; i < 256u; ++i) {
                rs.coprime_pairs += sh_cop[i];
                rs.recip_pass    += sh_rec[i];
                rs.zero_rem_pass += sh_rem[i];
                rs.kubert_pass   += sh_kub[i];
                rs.sum_s12_coprime += sh_s12[i];
                int64_t av = (sh_s12[i] < 0LL) ? (-sh_s12[i]) : sh_s12[i];
                if (av > rs.max_abs_s12) rs.max_abs_s12 = av;
            }
            p.dedekind_rows[bid] = rs;
        }
    } else if (bid == A2_DEDEKIND_M) {
        uint32_t Q = tid + 1u;
        if (Q <= A2_FRANEL_QMAX) {
            p.franel_out[tid] = eval_franel_order_Q(Q);
        }
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Host Multi-Threaded Exact Differential CPU Replay (`BB_HOST_MAIN`)
// ===========================================================================
#if defined(BB_HOST_MAIN)
int main(int argc, char** argv) {
    if (argc < 3) {
        std::fprintf(stderr, "Usage: %s <checkpt_in.bin> <out_bundle.bin>\n", argv[0]);
        return 1;
    }
    uint32_t checkpt_ns[A2_N_CHECKPTS] = {0u};
    {
        FILE* f = std::fopen(argv[1], "rb");
        if (!f) { std::fprintf(stderr, "Cannot open %s\n", argv[1]); return 2; }
        if (std::fread(checkpt_ns, sizeof(uint32_t), A2_N_CHECKPTS, f) != A2_N_CHECKPTS) {
            std::fclose(f);
            return 3;
        }
        std::fclose(f);
    }

    A2ConstantsOut consts;
    std::memset(&consts, 0, sizeof(consts));
    a2_self_cert_constants_body(consts);

    std::vector<S128> chunk_lo(A2_N_BLOCKS), chunk_hi(A2_N_BLOCKS);
    std::vector<S128> prefix_lo(A2_N_BLOCKS + 1u), prefix_hi(A2_N_BLOCKS + 1u);
    for (uint32_t b = 0u; b < A2_N_BLOCKS; ++b) {
        uint32_t base = b * A2_BLOCK_SZ;
        S128 slo = s128_zero(), shi = s128_zero();
        for (uint32_t t = 1u; t <= A2_BLOCK_SZ; ++t) {
            S128 ilo, ihi;
            inv_u32_s128_fc(base + t, ilo, ihi);
            slo = s128_add(slo, ilo);
            shi = s128_add(shi, ihi);
        }
        chunk_lo[b] = slo;
        chunk_hi[b] = shi;
    }
    prefix_lo[0] = s128_zero();
    prefix_hi[0] = s128_zero();
    for (uint32_t b = 0u; b < A2_N_BLOCKS; ++b) {
        prefix_lo[b + 1u] = s128_add(prefix_lo[b], chunk_lo[b]);
        prefix_hi[b + 1u] = s128_add(prefix_hi[b], chunk_hi[b]);
    }

    std::vector<A2BlockSummary> block_out(A2_N_BLOCKS);
    std::vector<A2RobinExcRecord> exc_slots(5120u);
    std::memset(exc_slots.data(), 0, exc_slots.size() * sizeof(A2RobinExcRecord));
    std::vector<A2CheckpointRecord> checkpt_out(A2_N_CHECKPTS);
    std::memset(checkpt_out.data(), 0, checkpt_out.size() * sizeof(A2CheckpointRecord));

    uint32_t n_threads = 16u;
    std::vector<std::thread> pool;
    for (uint32_t th = 0u; th < n_threads; ++th) {
        pool.emplace_back([&, th]() {
            for (uint32_t bid = th; bid < A2_N_BLOCKS; bid += n_threads) {
                S128 alo = prefix_lo[bid];
                S128 ahi = prefix_hi[bid];
                A2BlockSummary bs = {0u, 0u, 0u, 0u, 0u, 0u, 0, 0u, 0ULL, 0u, 0u, 0u, {0u, 0u, 0u}};
                for (uint32_t i = 0u; i < A2_BLOCK_SZ; ++i) {
                    uint32_t n = bid * A2_BLOCK_SZ + i + 1u;
                    S128 ilo, ihi;
                    inv_u32_s128_fc(n, ilo, ihi);
                    alo = s128_add(alo, ilo);
                    ahi = s128_add(ahi, ihi);

                    uint64_t sigma1 = 0ULL;
                    int32_t mu = 0;
                    uint32_t is_p = 0u, lag_st = 0u, rob_st = 0u;
                    S128 lag_lo, lag_hi, rob_lo, rob_hi;
                    eval_robin_lagarias_single(
                        n, alo, ahi, consts, sigma1, mu, is_p, lag_lo, lag_hi, rob_lo, rob_hi, lag_st, rob_st
                    );
                    if (lag_st == 1u) bs.lag_pass += 1u;
                    else if (lag_st == 2u) bs.lag_fail += 1u;
                    else bs.lag_undecided += 1u;

                    if (rob_st == 1u) bs.rob_pass += 1u;
                    else if (rob_st == 2u) {
                        bs.rob_exc += 1u;
                        if (bs.first_rob_exc_n == 0u) bs.first_rob_exc_n = n;
                        bs.last_rob_exc_n = n;
                    } else if (rob_st == 3u) bs.rob_undecided += 1u;

                    bs.mu_sum += mu;
                    bs.prime_count += is_p;
                    if (sigma1 > bs.max_sigma1) {
                        bs.max_sigma1 = sigma1;
                        bs.argmax_sigma1_n = n;
                    }
                    if (n <= 5120u) {
                        A2RobinExcRecord rec;
                        rec.n = (rob_st == 2u) ? n : 0u;
                        rec.pad = rob_st;
                        rec.sigma1 = sigma1;
                        rec.robin_lo = rob_lo;
                        rec.robin_hi = rob_hi;
                        exc_slots[n - 1u] = rec;
                    }
                    for (uint32_t k = 0u; k < A2_N_CHECKPTS; ++k) {
                        if (checkpt_ns[k] == n) {
                            A2CheckpointRecord cp;
                            cp.n = n;
                            cp.mu = mu;
                            cp.sigma1 = sigma1;
                            cp.H_lo = alo;
                            cp.H_hi = ahi;
                            cp.lag_rhs_lo = lag_lo;
                            cp.lag_rhs_hi = lag_hi;
                            cp.rob_rhs_lo = rob_lo;
                            cp.rob_rhs_hi = rob_hi;
                            cp.lag_status = lag_st;
                            cp.rob_status = rob_st;
                            cp.pad = 0ULL;
                            checkpt_out[k] = cp;
                        }
                    }
                }
                block_out[bid] = bs;
            }
        });
    }
    for (auto& t : pool) t.join();

    std::vector<A2DedekindRowSummary> dedekind_rows(A2_DEDEKIND_M);
    std::vector<A2FranelRecord> franel_out(A2_FRANEL_QMAX);
    pool.clear();
    for (uint32_t th = 0u; th < n_threads; ++th) {
        pool.emplace_back([&, th]() {
            for (uint32_t a_idx = th; a_idx < A2_DEDEKIND_M; a_idx += n_threads) {
                uint32_t a = a_idx + 1u;
                A2DedekindRowSummary rs = {0u, 0u, 0u, 0u, 0LL, 0LL};
                for (uint32_t b = 1u; b <= 256u; ++b) {
                    uint32_t cop = 0u, rec = 0u, rem = 0u, kub = 0u;
                    int64_t s12 = 0LL;
                    eval_dedekind_pair(a, b, cop, rec, rem, kub, s12);
                    rs.coprime_pairs += cop;
                    rs.recip_pass += rec;
                    rs.zero_rem_pass += rem;
                    rs.kubert_pass += kub;
                    rs.sum_s12_coprime += s12;
                    int64_t av = (s12 < 0LL) ? (-s12) : s12;
                    if (av > rs.max_abs_s12) rs.max_abs_s12 = av;
                }
                dedekind_rows[a_idx] = rs;
            }
            for (uint32_t q_idx = th; q_idx < A2_FRANEL_QMAX; q_idx += n_threads) {
                franel_out[q_idx] = eval_franel_order_Q(q_idx + 1u);
            }
        });
    }
    for (auto& t : pool) t.join();

    FILE* fout = std::fopen(argv[2], "wb");
    if (!fout) { std::fprintf(stderr, "Cannot open %s\n", argv[2]); return 4; }
    std::fwrite(&consts, sizeof(A2ConstantsOut), 1u, fout);
    std::fwrite(block_out.data(), sizeof(A2BlockSummary), A2_N_BLOCKS, fout);
    std::fwrite(exc_slots.data(), sizeof(A2RobinExcRecord), 5120u, fout);
    std::fwrite(checkpt_out.data(), sizeof(A2CheckpointRecord), A2_N_CHECKPTS, fout);
    std::fwrite(dedekind_rows.data(), sizeof(A2DedekindRowSummary), A2_DEDEKIND_M, fout);
    std::fwrite(franel_out.data(), sizeof(A2FranelRecord), A2_FRANEL_QMAX, fout);
    std::fclose(fout);
    return 0;
}
#endif
