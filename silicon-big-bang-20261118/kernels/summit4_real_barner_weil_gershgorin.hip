// Pure-Silicon Mathematical "Big Bang" -- Summit 4 Kernel Suite
// (`kernels/summit4_real_barner_weil_gershgorin.hip`: Freestanding 1024-Bit `S1024` (`2^-384`) interval
// Toeplitz assembly from TRUE (unapproximated) Barner-Weil explicit-formula lag intervals, pole-annihilated
// cusp Gram transform (second-difference basis psi_j = phi_{j+1} + t0 phi_j + phi_{j-1}, t0 = -2 cosh(h/2)
// supplied as an interval), `A^T == A` symmetry check, Gershgorin INTERVAL-RADIUS shift
// `W_cert = W_mid - diag(rho)`, `rho_i = sum_j ceil((Hi_ij - Lo_ij)/2)` (exact L^1 row sum of interval radii),
// and TWO cooperative-workgroup interval `LDL^T` certifiers: (1) directly on `[Lo, Hi]`, (2) on the Gershgorin-shifted
// point matrix `W_cert`.  Sticky overflow flag on every limb operation.
//
// Zero non-integer types or instructions exist anywhere in this file.
// Mandatory Scope Note: fixed-width / bounded-prime-power Weil or Dirichlet positivity certificates say nothing
// about the zeros of zeta(s) or L(s, chi) over Q; no route to RH or GRH is claimed.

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

static constexpr uint32_t S4_MAX_DIM  = 128u;
static constexpr uint32_t S4_MAT_ELEM = S4_MAX_DIM * S4_MAX_DIM; // 16,384
static constexpr uint32_t S4_LAG_STRIDE = 136u;

struct S1024 {
    uint64_t w[16]; // little-endian 64-bit limbs; bit 63 of `w[15]` is the sign bit; unit 1 == 2^384
};
static_assert(sizeof(S1024) == 128, "S1024 must be 128 bytes");

struct U2048 {
    uint64_t w[32];
};

DEV S1024 s1024_zero() {
    S1024 z;
    for (uint32_t i = 0u; i < 16u; ++i) z.w[i] = 0ULL;
    return z;
}
DEV S1024 s1024_one_ulp() {
    S1024 z = s1024_zero();
    z.w[0] = 1ULL;
    return z;
}
DEV bool s1024_is_neg(const S1024& a) { return (a.w[15] >> 63u) != 0ULL; }
DEV bool s1024_is_zero(const S1024& a) {
    uint64_t acc = 0ULL;
    for (uint32_t i = 0u; i < 16u; ++i) acc |= a.w[i];
    return acc == 0ULL;
}
DEV bool s1024_is_pos(const S1024& a) { return !s1024_is_neg(a) && !s1024_is_zero(a); }

DEV S1024 s1024_add_raw(const S1024& a, const S1024& b) {
    S1024 r;
    uint64_t c = 0ULL;
    for (uint32_t i = 0u; i < 16u; ++i) {
        uint64_t s1 = a.w[i] + b.w[i];
        uint64_t c1 = (s1 < a.w[i]) ? 1ULL : 0ULL;
        uint64_t s2 = s1 + c;
        uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
        r.w[i] = s2;
        c = c1 | c2;
    }
    return r;
}

// checked add: sticky signed-overflow flag
DEV S1024 s1024_add(const S1024& a, const S1024& b, uint32_t& ov) {
    S1024 r = s1024_add_raw(a, b);
    bool na = s1024_is_neg(a), nb = s1024_is_neg(b), nr = s1024_is_neg(r);
    if (na == nb && nr != na) ov |= 1u;
    return r;
}

DEV S1024 s1024_neg(const S1024& a, uint32_t& ov) {
    S1024 inv;
    for (uint32_t i = 0u; i < 16u; ++i) inv.w[i] = ~a.w[i];
    S1024 r = s1024_add_raw(inv, s1024_one_ulp());
    if (s1024_is_neg(a) && s1024_is_neg(r)) ov |= 1u; // negating the most negative value
    return r;
}

DEV S1024 s1024_sub(const S1024& a, const S1024& b, uint32_t& ov) {
    return s1024_add(a, s1024_neg(b, ov), ov);
}

DEV int s1024_cmp(const S1024& a, const S1024& b) {
    bool na = s1024_is_neg(a);
    bool nb = s1024_is_neg(b);
    if (na != nb) return na ? -1 : 1;
    for (int i = 15; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

DEV bool s1024_eq(const S1024& a, const S1024& b) { return s1024_cmp(a, b) == 0; }

DEV S1024 s1024_abs_u(const S1024& a, uint32_t& ov) {
    return s1024_is_neg(a) ? s1024_neg(a, ov) : a;
}

// arithmetic shift right by one bit (floor division by 2)
DEV S1024 s1024_sar1(const S1024& a) {
    S1024 r;
    uint64_t sign = a.w[15] >> 63u;
    for (uint32_t i = 0u; i < 15u; ++i) r.w[i] = (a.w[i] >> 1u) | (a.w[i + 1u] << 63u);
    r.w[15] = (a.w[15] >> 1u) | (sign << 63u);
    return r;
}

DEV void mul64_u128_s4(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) {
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

// Signed `S1024 * S1024` -> exact two's-complement `U2048`
DEV void s1024_mul_s2048(const S1024& a, const S1024& b, U2048& out, uint32_t& ov) {
    bool neg_a = s1024_is_neg(a);
    bool neg_b = s1024_is_neg(b);
    S1024 ua = s1024_abs_u(a, ov);
    S1024 ub = s1024_abs_u(b, ov);
    U2048 p;
    for (uint32_t k = 0u; k < 32u; ++k) p.w[k] = 0ULL;
    for (uint32_t i = 0u; i < 16u; ++i) {
        if (ua.w[i] == 0ULL) continue;
        uint64_t carry = 0ULL;
        for (uint32_t j = 0u; j < 16u; ++j) {
            uint64_t lo, hi;
            mul64_u128_s4(ua.w[i], ub.w[j], lo, hi);
            uint64_t s1 = p.w[i + j] + lo;
            uint64_t c1 = (s1 < p.w[i + j]) ? 1ULL : 0ULL;
            uint64_t s2 = s1 + carry;
            uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
            p.w[i + j] = s2;
            carry = hi + c1 + c2;
        }
        p.w[i + 16u] += carry;
    }
    bool nonz = false;
    for (uint32_t k = 0u; k < 32u; ++k) if (p.w[k] != 0ULL) nonz = true;
    if ((neg_a != neg_b) && nonz) {
        uint64_t c = 1ULL;
        for (uint32_t k = 0u; k < 32u; ++k) {
            uint64_t inv = ~p.w[k];
            uint64_t s = inv + c;
            c = (s < inv) ? 1ULL : 0ULL;
            p.w[k] = s;
        }
    }
    out = p;
}

// exact floor / ceil of `p >> 384`; sticky overflow flag if the shifted value does not fit in a signed S1024
DEV void s2048_shr384_floor_ceil(const U2048& p, S1024& flr, S1024& cil, uint32_t& ov) {
    for (uint32_t k = 0u; k < 16u; ++k) flr.w[k] = p.w[k + 6u];
    uint64_t ext = (p.w[21] >> 63u) != 0ULL ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
    for (uint32_t k = 22u; k < 32u; ++k) if (p.w[k] != ext) ov |= 1u;
    uint64_t rem = 0ULL;
    for (uint32_t k = 0u; k < 6u; ++k) rem |= p.w[k];
    if (rem != 0ULL) cil = s1024_add(flr, s1024_one_ulp(), ov);
    else cil = flr;
}

DEV void s1024_iv_mul_shr384(
    const S1024& a0, const S1024& a1,
    const S1024& b0, const S1024& b1,
    S1024& o0, S1024& o1, uint32_t& ov
) {
    S1024 fl[4], cl[4];
    U2048 p;
    s1024_mul_s2048(a0, b0, p, ov); s2048_shr384_floor_ceil(p, fl[0], cl[0], ov);
    s1024_mul_s2048(a0, b1, p, ov); s2048_shr384_floor_ceil(p, fl[1], cl[1], ov);
    s1024_mul_s2048(a1, b0, p, ov); s2048_shr384_floor_ceil(p, fl[2], cl[2], ov);
    s1024_mul_s2048(a1, b1, p, ov); s2048_shr384_floor_ceil(p, fl[3], cl[3], ov);
    S1024 mn = fl[0], mx = cl[0];
    for (uint32_t k = 1u; k < 4u; ++k) {
        if (s1024_cmp(fl[k], mn) < 0) mn = fl[k];
        if (s1024_cmp(cl[k], mx) > 0) mx = cl[k];
    }
    o0 = mn;
    o1 = mx;
}

// Unsigned 1408-bit `(ua << 384)` divided by unsigned positive `ud`; quotient bit >= 1023 raises the overflow flag.
DEV void u1408_shl384_div_u1024(const S1024& ua, const S1024& ud, S1024& q_out, bool& rem_nz, uint32_t& ov) {
    uint64_t N[22];
    for (uint32_t k = 0u; k < 6u; ++k) N[k] = 0ULL;
    for (uint32_t k = 0u; k < 16u; ++k) N[k + 6u] = ua.w[k];

    int top_limb = 21;
    while (top_limb > 0 && N[top_limb] == 0ULL) --top_limb;
    int start_bit = top_limb * 64 + 63;

    uint64_t R[17];
    for (uint32_t k = 0u; k < 17u; ++k) R[k] = 0ULL;
    S1024 Q = s1024_zero();

    for (int bit = start_bit; bit >= 0; --bit) {
        uint64_t in_b = (N[bit >> 6] >> (bit & 63)) & 1ULL;
        for (int k = 16; k >= 1; --k) R[k] = (R[k] << 1u) | (R[k - 1] >> 63u);
        R[0] = (R[0] << 1u) | in_b;

        bool ge = false;
        if (R[16] > 0ULL) {
            ge = true;
        } else {
            ge = true;
            for (int k = 15; k >= 0; --k) {
                if (R[k] > ud.w[k]) { ge = true; break; }
                if (R[k] < ud.w[k]) { ge = false; break; }
            }
        }
        if (ge) {
            uint64_t borrow = 0ULL;
            for (uint32_t k = 0u; k < 16u; ++k) {
                uint64_t sub1 = R[k] - ud.w[k];
                uint64_t b1 = (R[k] < ud.w[k]) ? 1ULL : 0ULL;
                uint64_t sub2 = sub1 - borrow;
                uint64_t b2 = (sub1 < borrow) ? 1ULL : 0ULL;
                R[k] = sub2;
                borrow = b1 | b2;
            }
            R[16] -= borrow;
            if (bit < 1023) {
                Q.w[bit >> 6] |= (1ULL << (bit & 63));
            } else {
                ov |= 1u;
            }
        }
    }
    q_out = Q;
    uint64_t racc = 0ULL;
    for (uint32_t k = 0u; k < 17u; ++k) racc |= R[k];
    rem_nz = (racc != 0ULL);
}

DEV S1024 s1024_shl384_div_floor(const S1024& a, const S1024& d_pos, uint32_t& ov) {
    if (s1024_is_zero(a)) return s1024_zero();
    bool neg = s1024_is_neg(a);
    S1024 ua = s1024_abs_u(a, ov);
    S1024 q;
    bool rnz = false;
    u1408_shl384_div_u1024(ua, d_pos, q, rnz, ov);
    if (!neg) return q;
    S1024 nq = s1024_neg(q, ov);
    if (rnz) nq = s1024_sub(nq, s1024_one_ulp(), ov);
    return nq;
}

DEV S1024 s1024_shl384_div_ceil(const S1024& a, const S1024& d_pos, uint32_t& ov) {
    if (s1024_is_zero(a)) return s1024_zero();
    bool neg = s1024_is_neg(a);
    S1024 ua = s1024_abs_u(a, ov);
    S1024 q;
    bool rnz = false;
    u1408_shl384_div_u1024(ua, d_pos, q, rnz, ov);
    if (!neg) {
        if (rnz) q = s1024_add(q, s1024_one_ulp(), ov);
        return q;
    }
    return s1024_neg(q, ov);
}

DEV void s1024_iv_div_pos(
    const S1024& a0, const S1024& a1,
    const S1024& d0, const S1024& d1,
    S1024& o0, S1024& o1, uint32_t& ov
) {
    o0 = s1024_is_neg(a0) ? s1024_shl384_div_floor(a0, d0, ov) : s1024_shl384_div_floor(a0, d1, ov);
    o1 = s1024_is_neg(a1) ? s1024_shl384_div_ceil(a1, d1, ov)  : s1024_shl384_div_ceil(a1, d0, ov);
}

// ===========================================================================
// Output record per job (one matrix)
// ===========================================================================
struct S4JobOut {
    S1024    piv_iv[S4_MAX_DIM];     // certified lower pivots of the direct interval LDL^T on [Lo, Hi]
    S1024    piv_cert[S4_MAX_DIM];   // pivots d_k of the approximate point LDL^T of W_cert - diag(shift)
    S1024    rho[S4_MAX_DIM];        // Gershgorin interval-radius row sums
    S1024    min_piv_iv;
    S1024    min_piv_cert;
    S1024    max_diag_width_iv;
    S1024    rho_max;
    S1024    max_entry_width;        // max (Hi - Lo) over all entries
    S1024    shift;                  // diagonal shift handed to the point factorisation
    U2048    min_margin;             // min over rows of the EXACT Gershgorin margin of the residual (scale 2^-896)
    int32_t  margin_bits[S4_MAX_DIM];// sign * bit-length of every row margin
    uint32_t dim;
    uint32_t mode;
    uint32_t sym_mismatch;           // count of (i,j) with Lo or Hi entry differing from the transpose entry
    uint32_t width_neg;              // count of entries with Hi < Lo
    uint32_t pd_iv;                  // 1 iff all interval-LDL pivots lower bounds > 0
    uint32_t pd_cert;                // 1 iff factorisation pivots > 0 AND every residual row margin > 0 (W_cert strictly PD)
    uint32_t ovf;                    // sticky overflow flags (must be 0)
    uint32_t pd_point;               // 1 iff all point-LDL pivots > 0
    uint32_t res_fail_rows;          // rows with residual margin <= 0
    uint32_t pad[7];
};
static_assert(sizeof(S4JobOut) == 128u * (3u * S4_MAX_DIM + 6u) + 256u + 4u * S4_MAX_DIM + 64u, "S4JobOut layout");

struct ParamsS4 {
    const S1024*    lag_lo;     // n_jobs * S4_LAG_STRIDE
    const S1024*    lag_hi;
    const S1024*    t0_lo;      // n_jobs (cusp coefficient t0 = -2 cosh(h/2); ignored for mode 0)
    const S1024*    t0_hi;
    const uint32_t* dims;
    const uint32_t* modes;      // 0 = plain Toeplitz, 1 = pole-annihilated cusp transform
    S1024*          wlo;        // n_jobs * S4_MAT_ELEM workspaces
    S1024*          whi;
    S1024*          clo;
    S1024*          chi;
    S1024*          eff_lo;     // n_jobs * S4_MAX_DIM
    S1024*          eff_hi;
    const S1024*    shifts;     // n_jobs diagonal shifts for the point factorisation
    U2048*          marg;       // n_jobs * S4_MAX_DIM row-margin workspace
    S4JobOut*       out;
    uint32_t        n_jobs;
    uint32_t        pad;
};

// effective lag `d` of the (possibly cusp-transformed) Toeplitz matrix
DEV void s4_eff_lag(
    const S1024* lag_lo, const S1024* lag_hi, uint32_t mode, const S1024& t0lo, const S1024& t0hi,
    uint32_t d, S1024& e0, S1024& e1, uint32_t& ov
) {
    if (mode == 0u) {
        e0 = lag_lo[d];
        e1 = lag_hi[d];
        return;
    }
    // w~(d) = (2 + t0^2) W(d) + 2 t0 (W(d+1) + W(|d-1|)) + W(d+2) + W(|d-2|), W(-m) = W(m)
    uint32_t dm1 = (d >= 1u) ? d - 1u : 1u;
    uint32_t dm2 = (d >= 2u) ? d - 2u : 2u - d;
    S1024 tt0, tt1;
    s1024_iv_mul_shr384(t0lo, t0hi, t0lo, t0hi, tt0, tt1, ov);
    S1024 two = s1024_zero();
    two.w[6] = 2ULL; // 2 * 2^384
    S1024 c0 = s1024_add(two, tt0, ov), c1 = s1024_add(two, tt1, ov);
    S1024 a0, a1;
    s1024_iv_mul_shr384(c0, c1, lag_lo[d], lag_hi[d], a0, a1, ov);
    S1024 s0 = s1024_add(lag_lo[d + 1u], lag_lo[dm1], ov);
    S1024 s1 = s1024_add(lag_hi[d + 1u], lag_hi[dm1], ov);
    S1024 b0, b1;
    s1024_iv_mul_shr384(t0lo, t0hi, s0, s1, b0, b1, ov);
    S1024 r0 = s1024_add(a0, s1024_add(b0, b0, ov), ov);
    S1024 r1 = s1024_add(a1, s1024_add(b1, b1, ov), ov);
    r0 = s1024_add(r0, s1024_add(lag_lo[d + 2u], lag_lo[dm2], ov), ov);
    r1 = s1024_add(r1, s1024_add(lag_hi[d + 2u], lag_hi[dm2], ov), ov);
    e0 = r0;
    e1 = r1;
}

// ===========================================================================
// Exact 2048-bit helpers for the residual certificate
// ===========================================================================
DEV U2048 u2048_zero() {
    U2048 z;
    for (uint32_t i = 0u; i < 32u; ++i) z.w[i] = 0ULL;
    return z;
}
DEV bool u2048_is_neg(const U2048& a) { return (a.w[31] >> 63u) != 0ULL; }
DEV U2048 u2048_add(const U2048& a, const U2048& b, uint32_t& ov) {
    U2048 r;
    uint64_t c = 0ULL;
    for (uint32_t i = 0u; i < 32u; ++i) {
        uint64_t s1 = a.w[i] + b.w[i];
        uint64_t c1 = (s1 < a.w[i]) ? 1ULL : 0ULL;
        uint64_t s2 = s1 + c;
        uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
        r.w[i] = s2;
        c = c1 | c2;
    }
    bool na = u2048_is_neg(a), nb = u2048_is_neg(b), nr = u2048_is_neg(r);
    if (na == nb && nr != na) ov |= 1u;
    return r;
}
DEV U2048 u2048_neg(const U2048& a) {
    U2048 r;
    uint64_t c = 1ULL;
    for (uint32_t i = 0u; i < 32u; ++i) {
        uint64_t inv = ~a.w[i];
        uint64_t s = inv + c;
        c = (s < inv) ? 1ULL : 0ULL;
        r.w[i] = s;
    }
    return r;
}
DEV U2048 u2048_sub(const U2048& a, const U2048& b, uint32_t& ov) { return u2048_add(a, u2048_neg(b), ov); }
DEV U2048 u2048_abs(const U2048& a) { return u2048_is_neg(a) ? u2048_neg(a) : a; }
DEV int u2048_cmp(const U2048& a, const U2048& b) {
    bool na = u2048_is_neg(a), nb = u2048_is_neg(b);
    if (na != nb) return na ? -1 : 1;
    for (int i = 31; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}
DEV bool u2048_is_zero(const U2048& a) {
    uint64_t acc = 0ULL;
    for (uint32_t i = 0u; i < 32u; ++i) acc |= a.w[i];
    return acc == 0ULL;
}
// bit length of a NON-NEGATIVE value
DEV uint32_t u2048_bitlen(const U2048& a) {
    for (int i = 31; i >= 0; --i) {
        if (a.w[i] != 0ULL) {
            uint32_t b = 64u;
            uint64_t x = a.w[i];
            while (b > 0u && ((x >> (b - 1u)) & 1ULL) == 0ULL) --b;
            return (uint32_t)i * 64u + b;
        }
    }
    return 0u;
}
// exact (S1024 << 512)
DEV U2048 u2048_from_s1024_shl512(const S1024& a) {
    U2048 r = u2048_zero();
    uint64_t ext = s1024_is_neg(a) ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
    for (uint32_t k = 0u; k < 16u; ++k) r.w[k + 8u] = a.w[k];
    for (uint32_t k = 24u; k < 32u; ++k) r.w[k] = ext;
    return r;
}
// floor((a * b) / 2^384)
DEV S1024 s1024_mul_shr384_floor(const S1024& a, const S1024& b, uint32_t& ov) {
    U2048 p;
    s1024_mul_s2048(a, b, p, ov);
    S1024 flr, cil;
    s2048_shr384_floor_ceil(p, flr, cil, ov);
    return flr;
}
// arithmetic shift right by exactly 128 bits (floor division by 2^128)
DEV S1024 s1024_sar128(const S1024& a) {
    S1024 r;
    uint64_t ext = s1024_is_neg(a) ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
    for (uint32_t k = 0u; k < 14u; ++k) r.w[k] = a.w[k + 2u];
    r.w[14] = ext;
    r.w[15] = ext;
    return r;
}
// exact product that must fit a signed S1024 (flag otherwise)
DEV S1024 s1024_mul_exact_fit(const S1024& a, const S1024& b, uint32_t& ov) {
    U2048 p;
    s1024_mul_s2048(a, b, p, ov);
    uint64_t ext = (p.w[15] >> 63u) != 0ULL ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
    for (uint32_t k = 16u; k < 32u; ++k) if (p.w[k] != ext) ov |= 1u;
    S1024 z;
    for (uint32_t k = 0u; k < 16u; ++k) z.w[k] = p.w[k];
    return z;
}

// Exact Gershgorin margin of row i of  R = A * 2^512 - sum_k lh_ik d_k lh_jk  (scale 2^-896), where
// lh = floor(l / 2^128) (unit diagonal 2^256) and  l, d  come from the approximate point LDL^T.
//   margin_i = R_ii - sum_{j != i} |R_ij|     (every entry exact: no rounding anywhere)
DEV U2048 s4_residual_row(const S1024* A, const S1024* Lw, const S1024* dvec, uint32_t dim, uint32_t i, uint32_t& ov) {
    S1024 unit = s1024_zero();
    unit.w[4] = 1ULL; // 2^256
    U2048 rii = u2048_zero();
    U2048 sum_abs = u2048_zero();
    for (uint32_t j = 0u; j < dim; ++j) {
        uint32_t kmax = (i < j) ? i : j;
        U2048 acc = u2048_zero();
        for (uint32_t k = 0u; k <= kmax; ++k) {
            S1024 lik = (k == i) ? unit : s1024_sar128(Lw[i * S4_MAX_DIM + k]);
            S1024 ljk = (k == j) ? unit : s1024_sar128(Lw[j * S4_MAX_DIM + k]);
            S1024 z = s1024_mul_exact_fit(lik, dvec[k], ov);
            U2048 w;
            s1024_mul_s2048(z, ljk, w, ov);
            acc = u2048_add(acc, w, ov);
        }
        U2048 r = u2048_sub(u2048_from_s1024_shl512(A[i * S4_MAX_DIM + j]), acc, ov);
        if (j == i) rii = r;
        else sum_abs = u2048_add(sum_abs, u2048_abs(r), ov);
    }
    return u2048_sub(rii, sum_abs, ov);
}

#if !defined(BB_HOST_MAIN)

// Cooperative workgroup point LDL^T (floor rounding; the rounding is NOT trusted: the exact residual is checked afterwards)
DEV void s4_point_ldlt_wg(
    S1024* A, uint32_t dim, uint32_t tid,
    S1024* piv_out, S1024* min_out, uint32_t* pd_out, uint32_t& ov,
    S1024* sh_d, uint32_t* sh_ok
) {
    if (tid == 0u) {
        for (uint32_t k = 0u; k < S4_MAX_DIM; ++k) piv_out[k] = s1024_zero();
        *min_out = s1024_zero();
        *sh_ok = 1u;
    }
    BB_SYNC();
    for (uint32_t k = 0u; k < dim; ++k) {
        if (tid == 0u) {
            S1024 d0 = A[k * S4_MAX_DIM + k];
            if (!s1024_is_pos(d0)) {
                *sh_ok = 0u;
            } else {
                piv_out[k] = d0;
                if (k == 0u || s1024_cmp(d0, *min_out) < 0) *min_out = d0;
                *sh_d = d0;
            }
        }
        BB_SYNC();
        if (*sh_ok == 0u) break;
        uint32_t i_col = k + 1u + tid;
        if (i_col < dim) A[i_col * S4_MAX_DIM + k] = s1024_shl384_div_floor(A[i_col * S4_MAX_DIM + k], *sh_d, ov);
        BB_SYNC();
        uint32_t rem = dim - 1u - k;
        uint32_t n_pairs = (rem * (rem + 1u)) >> 1u;
        for (uint32_t pidx = tid; pidx < n_pairs; pidx += 256u) {
            uint32_t r = 0u;
            while (((r + 1u) * (r + 2u)) <= (pidx << 1u)) ++r;
            uint32_t c = pidx - ((r * (r + 1u)) >> 1u);
            uint32_t i = k + 1u + r;
            uint32_t j = k + 1u + c;
            S1024 t1 = s1024_mul_shr384_floor(A[i * S4_MAX_DIM + k], A[j * S4_MAX_DIM + k], ov);
            S1024 t2 = s1024_mul_shr384_floor(t1, *sh_d, ov);
            A[i * S4_MAX_DIM + j] = s1024_sub(A[i * S4_MAX_DIM + j], t2, ov);
        }
        BB_SYNC();
    }
    if (tid == 0u) *pd_out = *sh_ok;
    BB_SYNC();
}

// Cooperative workgroup interval LDL^T (all 256 threads call uniformly).
DEV void s4_ldlt_wg(
    S1024* Lo, S1024* Hi, uint32_t dim, uint32_t tid,
    S1024* piv_out, S1024* min_out, S1024* maxw_out, uint32_t* pd_out, uint32_t& ov,
    S1024* sh_d0, S1024* sh_d1, uint32_t* sh_ok
) {
    if (tid == 0u) {
        for (uint32_t k = 0u; k < S4_MAX_DIM; ++k) piv_out[k] = s1024_zero();
        *min_out = s1024_zero();
        *maxw_out = s1024_zero();
        *sh_ok = 1u;
    }
    BB_SYNC();
    for (uint32_t k = 0u; k < dim; ++k) {
        if (tid == 0u) {
            S1024 d0 = Lo[k * S4_MAX_DIM + k];
            S1024 d1 = Hi[k * S4_MAX_DIM + k];
            if (!s1024_is_pos(d0)) {
                *sh_ok = 0u;
            } else {
                piv_out[k] = d0;
                if (k == 0u || s1024_cmp(d0, *min_out) < 0) *min_out = d0;
                S1024 wd = s1024_sub(d1, d0, ov);
                if (s1024_cmp(wd, *maxw_out) > 0) *maxw_out = wd;
                *sh_d0 = d0;
                *sh_d1 = d1;
            }
        }
        BB_SYNC();
        if (*sh_ok == 0u) break;

        uint32_t i_col = k + 1u + tid;
        if (i_col < dim) {
            S1024 l0, l1;
            s1024_iv_div_pos(Lo[i_col * S4_MAX_DIM + k], Hi[i_col * S4_MAX_DIM + k], *sh_d0, *sh_d1, l0, l1, ov);
            Lo[i_col * S4_MAX_DIM + k] = l0;
            Hi[i_col * S4_MAX_DIM + k] = l1;
        }
        BB_SYNC();

        uint32_t rem = dim - 1u - k;
        uint32_t n_pairs = (rem * (rem + 1u)) >> 1u;
        for (uint32_t pidx = tid; pidx < n_pairs; pidx += 256u) {
            uint32_t r = 0u;
            while (((r + 1u) * (r + 2u)) <= (pidx << 1u)) ++r;
            uint32_t c = pidx - ((r * (r + 1u)) >> 1u);
            uint32_t i = k + 1u + r;
            uint32_t j = k + 1u + c;

            S1024 li0 = Lo[i * S4_MAX_DIM + k], li1 = Hi[i * S4_MAX_DIM + k];
            S1024 lj0 = Lo[j * S4_MAX_DIM + k], lj1 = Hi[j * S4_MAX_DIM + k];
            S1024 m0, m1, s0, s1;
            s1024_iv_mul_shr384(li0, li1, lj0, lj1, m0, m1, ov);
            s1024_iv_mul_shr384(m0, m1, *sh_d0, *sh_d1, s0, s1, ov);
            Lo[i * S4_MAX_DIM + j] = s1024_sub(Lo[i * S4_MAX_DIM + j], s1, ov);
            Hi[i * S4_MAX_DIM + j] = s1024_sub(Hi[i * S4_MAX_DIM + j], s0, ov);
        }
        BB_SYNC();
    }
    if (tid == 0u) *pd_out = *sh_ok;
    BB_SYNC();
}

KERNEL void k_s4_real_barner_weil_gershgorin(ParamsS4 p) {
    uint32_t job = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    uint32_t tid = (uint32_t)__builtin_amdgcn_workitem_id_x();
    if (job >= p.n_jobs) return;

    __shared__ S1024    sh_d0;
    __shared__ S1024    sh_d1;
    __shared__ uint32_t sh_ok;
    __shared__ uint32_t sh_flags[256];
    __shared__ uint32_t sh_sym[256];
    __shared__ uint32_t sh_neg[256];

    uint32_t ov = 0u;
    uint32_t dim = p.dims[job];
    uint32_t mode = p.modes[job];
    const S1024* lag_lo = p.lag_lo + (uint64_t)job * S4_LAG_STRIDE;
    const S1024* lag_hi = p.lag_hi + (uint64_t)job * S4_LAG_STRIDE;
    S1024* WLo = p.wlo + (uint64_t)job * S4_MAT_ELEM;
    S1024* WHi = p.whi + (uint64_t)job * S4_MAT_ELEM;
    S1024* CLo = p.clo + (uint64_t)job * S4_MAT_ELEM;
    S1024* CHi = p.chi + (uint64_t)job * S4_MAT_ELEM;
    S1024* EffLo = p.eff_lo + (uint64_t)job * S4_MAX_DIM;
    S1024* EffHi = p.eff_hi + (uint64_t)job * S4_MAX_DIM;
    S4JobOut* out = p.out + job;

    if (tid == 0u) {
        out->min_piv_iv = s1024_zero();
        out->min_piv_cert = s1024_zero();
        out->max_diag_width_iv = s1024_zero();
        out->rho_max = s1024_zero();
        out->max_entry_width = s1024_zero();
        out->shift = p.shifts[job];
        out->min_margin = u2048_zero();
        for (uint32_t k = 0u; k < S4_MAX_DIM; ++k) out->margin_bits[k] = 0;
        out->dim = dim;
        out->mode = mode;
        out->pd_cert = 0u;
        out->pd_point = 0u;
        out->res_fail_rows = 0u;
        for (uint32_t z = 0u; z < 7u; ++z) out->pad[z] = 0u;
        for (uint32_t k = 0u; k < S4_MAX_DIM; ++k) out->rho[k] = s1024_zero();
    }

    // Phase 1: effective lags
    if (tid < dim) {
        S1024 e0, e1;
        s4_eff_lag(lag_lo, lag_hi, mode, p.t0_lo[job], p.t0_hi[job], tid, e0, e1, ov);
        EffLo[tid] = e0;
        EffHi[tid] = e1;
    }
    BB_SYNC();

    // Phase 2: dense symmetric interval matrix from the Toeplitz lags (both triangles)
    for (uint32_t idx = tid; idx < dim * dim; idx += 256u) {
        uint32_t i = idx / dim, j = idx - i * dim;
        uint32_t d = (i >= j) ? (i - j) : (j - i);
        WLo[i * S4_MAX_DIM + j] = EffLo[d];
        WHi[i * S4_MAX_DIM + j] = EffHi[d];
    }
    BB_SYNC();

    // Phase 3: explicit A^T == A and Hi >= Lo checks
    uint32_t my_sym = 0u, my_neg = 0u;
    for (uint32_t idx = tid; idx < dim * dim; idx += 256u) {
        uint32_t i = idx / dim, j = idx - i * dim;
        if (!s1024_eq(WLo[i * S4_MAX_DIM + j], WLo[j * S4_MAX_DIM + i]) ||
            !s1024_eq(WHi[i * S4_MAX_DIM + j], WHi[j * S4_MAX_DIM + i])) ++my_sym;
        if (s1024_cmp(WHi[i * S4_MAX_DIM + j], WLo[i * S4_MAX_DIM + j]) < 0) ++my_neg;
    }
    sh_sym[tid] = my_sym;
    sh_neg[tid] = my_neg;
    BB_SYNC();

    // Phase 4: Gershgorin interval-radius shift W_cert = W_mid - diag(rho)
    if (tid < dim) {
        uint32_t i = tid;
        S1024 rho = s1024_zero();
        for (uint32_t j = 0u; j < dim; ++j) {
            S1024 w = s1024_sub(WHi[i * S4_MAX_DIM + j], WLo[i * S4_MAX_DIM + j], ov);
            S1024 e = s1024_sar1(s1024_add(w, s1024_one_ulp(), ov)); // ceil(w / 2) for w >= 0
            rho = s1024_add(rho, e, ov);
            S1024 mid = s1024_add(WLo[i * S4_MAX_DIM + j], s1024_sar1(w), ov); // Lo + floor(w/2)
            CLo[i * S4_MAX_DIM + j] = mid;
            CHi[i * S4_MAX_DIM + j] = mid;
        }
        out->rho[i] = rho;
        S1024 shifted = s1024_sub(CLo[i * S4_MAX_DIM + i], rho, ov);
        CHi[i * S4_MAX_DIM + i] = shifted;                                  // W_cert (kept for the exact residual)
        CLo[i * S4_MAX_DIM + i] = s1024_sub(shifted, p.shifts[job], ov);    // W_cert - diag(shift): factorised below
    }
    BB_SYNC();
    if (tid == 0u) {
        uint32_t ts = 0u, tn = 0u;
        for (uint32_t t = 0u; t < 256u; ++t) { ts += sh_sym[t]; tn += sh_neg[t]; }
        out->sym_mismatch = ts;
        out->width_neg = tn;
        S1024 rmax = s1024_zero();
        for (uint32_t i = 0u; i < dim; ++i) if (s1024_cmp(out->rho[i], rmax) > 0) rmax = out->rho[i];
        out->rho_max = rmax;
        S1024 mw = s1024_zero();
        for (uint32_t i = 0u; i < dim; ++i)
            for (uint32_t j = 0u; j < dim; ++j) {
                S1024 w = s1024_sub(WHi[i * S4_MAX_DIM + j], WLo[i * S4_MAX_DIM + j], ov);
                if (s1024_cmp(w, mw) > 0) mw = w;
            }
        out->max_entry_width = mw;
    }
    BB_SYNC();

    // Phase 5: approximate point LDL^T of W_cert - diag(shift), then the EXACT Gershgorin residual certificate:
    //   W_cert * 2^512 = P + R  with  P = sum_k lh_k d_k lh_k^T  (PSD, d_k > 0),  and  R_ii - sum_{j != i} |R_ij| > 0  for all i
    //   =>  x^T W_cert x > 0 for every real x != 0.
    s4_point_ldlt_wg(CLo, dim, tid, out->piv_cert, &out->min_piv_cert, &out->pd_point, ov, &sh_d0, &sh_ok);
    if (out->pd_point != 0u) {
        if (tid < dim) {
            U2048 m = s4_residual_row(CHi, CLo, out->piv_cert, dim, tid, ov);
            p.marg[(uint64_t)job * S4_MAX_DIM + tid] = m;
            uint32_t bl = u2048_bitlen(u2048_abs(m));
            out->margin_bits[tid] = u2048_is_neg(m) ? -(int32_t)bl : (int32_t)bl;
        }
    }
    BB_SYNC();
    if (tid == 0u) {
        if (out->pd_point != 0u) {
            uint32_t fails = 0u;
            U2048 mn = p.marg[(uint64_t)job * S4_MAX_DIM];
            for (uint32_t i = 0u; i < dim; ++i) {
                U2048 m = p.marg[(uint64_t)job * S4_MAX_DIM + i];
                if (u2048_cmp(m, mn) < 0) mn = m;
                if (u2048_is_neg(m) || u2048_is_zero(m)) ++fails;
            }
            out->min_margin = mn;
            out->res_fail_rows = fails;
            out->pd_cert = (fails == 0u && ov == 0u && out->sym_mismatch == 0u && out->width_neg == 0u) ? 1u : 0u;
        }
    }
    BB_SYNC();
    // Phase 6: direct interval LDL^T on [Lo, Hi]
    s4_ldlt_wg(WLo, WHi, dim, tid, out->piv_iv, &out->min_piv_iv, &out->max_diag_width_iv, &out->pd_iv, ov, &sh_d0, &sh_d1, &sh_ok);

    sh_flags[tid] = ov;
    BB_SYNC();
    if (tid == 0u) {
        uint32_t f = 0u;
        for (uint32_t t = 0u; t < 256u; ++t) f |= sh_flags[t];
        out->ovf = f;
    }
}
#endif

#if defined(BB_HOST_MAIN)
static void s4_ldlt_single(
    S1024* Lo, S1024* Hi, uint32_t dim,
    S1024* piv_out, S1024& min_out, S1024& maxw_out, uint32_t& pd_out, uint32_t& ov
) {
    for (uint32_t k = 0u; k < S4_MAX_DIM; ++k) piv_out[k] = s1024_zero();
    min_out = s1024_zero();
    maxw_out = s1024_zero();
    uint32_t ok = 1u;
    for (uint32_t k = 0u; k < dim; ++k) {
        S1024 d0 = Lo[k * S4_MAX_DIM + k];
        S1024 d1 = Hi[k * S4_MAX_DIM + k];
        if (!s1024_is_pos(d0)) { ok = 0u; break; }
        piv_out[k] = d0;
        if (k == 0u || s1024_cmp(d0, min_out) < 0) min_out = d0;
        S1024 wd = s1024_sub(d1, d0, ov);
        if (s1024_cmp(wd, maxw_out) > 0) maxw_out = wd;
        for (uint32_t i = k + 1u; i < dim; ++i) {
            S1024 l0, l1;
            s1024_iv_div_pos(Lo[i * S4_MAX_DIM + k], Hi[i * S4_MAX_DIM + k], d0, d1, l0, l1, ov);
            Lo[i * S4_MAX_DIM + k] = l0;
            Hi[i * S4_MAX_DIM + k] = l1;
        }
        for (uint32_t i = k + 1u; i < dim; ++i) {
            S1024 li0 = Lo[i * S4_MAX_DIM + k], li1 = Hi[i * S4_MAX_DIM + k];
            for (uint32_t j = k + 1u; j <= i; ++j) {
                S1024 lj0 = Lo[j * S4_MAX_DIM + k], lj1 = Hi[j * S4_MAX_DIM + k];
                S1024 m0, m1, s0, s1;
                s1024_iv_mul_shr384(li0, li1, lj0, lj1, m0, m1, ov);
                s1024_iv_mul_shr384(m0, m1, d0, d1, s0, s1, ov);
                Lo[i * S4_MAX_DIM + j] = s1024_sub(Lo[i * S4_MAX_DIM + j], s1, ov);
                Hi[i * S4_MAX_DIM + j] = s1024_sub(Hi[i * S4_MAX_DIM + j], s0, ov);
            }
        }
    }
    pd_out = ok;
}

static void s4_point_ldlt_single(
    S1024* A, uint32_t dim, S1024* piv_out, S1024& min_out, uint32_t& pd_out, uint32_t& ov
) {
    for (uint32_t k = 0u; k < S4_MAX_DIM; ++k) piv_out[k] = s1024_zero();
    min_out = s1024_zero();
    uint32_t ok = 1u;
    for (uint32_t k = 0u; k < dim; ++k) {
        S1024 d0 = A[k * S4_MAX_DIM + k];
        if (!s1024_is_pos(d0)) { ok = 0u; break; }
        piv_out[k] = d0;
        if (k == 0u || s1024_cmp(d0, min_out) < 0) min_out = d0;
        for (uint32_t i = k + 1u; i < dim; ++i) A[i * S4_MAX_DIM + k] = s1024_shl384_div_floor(A[i * S4_MAX_DIM + k], d0, ov);
        for (uint32_t i = k + 1u; i < dim; ++i) {
            for (uint32_t j = k + 1u; j <= i; ++j) {
                S1024 t1 = s1024_mul_shr384_floor(A[i * S4_MAX_DIM + k], A[j * S4_MAX_DIM + k], ov);
                S1024 t2 = s1024_mul_shr384_floor(t1, d0, ov);
                A[i * S4_MAX_DIM + j] = s1024_sub(A[i * S4_MAX_DIM + j], t2, ov);
            }
        }
    }
    pd_out = ok;
}

static void s4_job_single(
    const S1024* lag_lo, const S1024* lag_hi, const S1024& t0lo, const S1024& t0hi, const S1024& shift,
    uint32_t dim, uint32_t mode, S4JobOut& out
) {
    std::vector<S1024> WLo(S4_MAT_ELEM), WHi(S4_MAT_ELEM), CLo(S4_MAT_ELEM), CHi(S4_MAT_ELEM);
    std::vector<S1024> EffLo(S4_MAX_DIM), EffHi(S4_MAX_DIM);
    uint32_t ov = 0u;
    std::memset(&out, 0, sizeof(S4JobOut));
    out.dim = dim;
    out.mode = mode;
    for (uint32_t d = 0u; d < dim; ++d) {
        s4_eff_lag(lag_lo, lag_hi, mode, t0lo, t0hi, d, EffLo[d], EffHi[d], ov);
    }
    for (uint32_t i = 0u; i < dim; ++i)
        for (uint32_t j = 0u; j < dim; ++j) {
            uint32_t d = (i >= j) ? (i - j) : (j - i);
            WLo[i * S4_MAX_DIM + j] = EffLo[d];
            WHi[i * S4_MAX_DIM + j] = EffHi[d];
        }
    uint32_t ts = 0u, tn = 0u;
    for (uint32_t i = 0u; i < dim; ++i)
        for (uint32_t j = 0u; j < dim; ++j) {
            if (!s1024_eq(WLo[i * S4_MAX_DIM + j], WLo[j * S4_MAX_DIM + i]) ||
                !s1024_eq(WHi[i * S4_MAX_DIM + j], WHi[j * S4_MAX_DIM + i])) ++ts;
            if (s1024_cmp(WHi[i * S4_MAX_DIM + j], WLo[i * S4_MAX_DIM + j]) < 0) ++tn;
        }
    for (uint32_t i = 0u; i < dim; ++i) {
        S1024 rho = s1024_zero();
        for (uint32_t j = 0u; j < dim; ++j) {
            S1024 w = s1024_sub(WHi[i * S4_MAX_DIM + j], WLo[i * S4_MAX_DIM + j], ov);
            S1024 e = s1024_sar1(s1024_add(w, s1024_one_ulp(), ov));
            rho = s1024_add(rho, e, ov);
            S1024 mid = s1024_add(WLo[i * S4_MAX_DIM + j], s1024_sar1(w), ov);
            CLo[i * S4_MAX_DIM + j] = mid;
            CHi[i * S4_MAX_DIM + j] = mid;
        }
        out.rho[i] = rho;
        S1024 shifted = s1024_sub(CLo[i * S4_MAX_DIM + i], rho, ov);
        CHi[i * S4_MAX_DIM + i] = shifted;
        CLo[i * S4_MAX_DIM + i] = s1024_sub(shifted, shift, ov);
    }
    out.sym_mismatch = ts;
    out.width_neg = tn;
    S1024 rmax = s1024_zero();
    for (uint32_t i = 0u; i < dim; ++i) if (s1024_cmp(out.rho[i], rmax) > 0) rmax = out.rho[i];
    out.rho_max = rmax;
    S1024 mw = s1024_zero();
    for (uint32_t i = 0u; i < dim; ++i)
        for (uint32_t j = 0u; j < dim; ++j) {
            S1024 w = s1024_sub(WHi[i * S4_MAX_DIM + j], WLo[i * S4_MAX_DIM + j], ov);
            if (s1024_cmp(w, mw) > 0) mw = w;
        }
    out.max_entry_width = mw;
    out.shift = shift;
    s4_point_ldlt_single(CLo.data(), dim, out.piv_cert, out.min_piv_cert, out.pd_point, ov);
    if (out.pd_point != 0u) {
        uint32_t fails = 0u;
        U2048 mn = u2048_zero();
        for (uint32_t i = 0u; i < dim; ++i) {
            U2048 m = s4_residual_row(CHi.data(), CLo.data(), out.piv_cert, dim, i, ov);
            uint32_t bl = u2048_bitlen(u2048_abs(m));
            out.margin_bits[i] = u2048_is_neg(m) ? -(int32_t)bl : (int32_t)bl;
            if (i == 0u || u2048_cmp(m, mn) < 0) mn = m;
            if (u2048_is_neg(m) || u2048_is_zero(m)) ++fails;
        }
        out.min_margin = mn;
        out.res_fail_rows = fails;
        out.pd_cert = (fails == 0u && ov == 0u && out.sym_mismatch == 0u && out.width_neg == 0u) ? 1u : 0u;
    }
    s4_ldlt_single(WLo.data(), WHi.data(), dim, out.piv_iv, out.min_piv_iv, out.max_diag_width_iv, out.pd_iv, ov);
    out.ovf = ov;
}

static void read_exact(const char* path, void* dst, size_t nbytes) {
    FILE* f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "Cannot open %s\n", path); exit(2); }
    size_t got = fread(dst, 1, nbytes, f);
    fclose(f);
    if (got != nbytes) { fprintf(stderr, "Short read %s\n", path); exit(2); }
}

static void write_exact(const char* path, const void* src, size_t nbytes) {
    FILE* f = fopen(path, "wb");
    if (!f) { fprintf(stderr, "Cannot write %s\n", path); exit(2); }
    size_t put = fwrite(src, 1, nbytes, f);
    fclose(f);
    if (put != nbytes) { fprintf(stderr, "Short write %s\n", path); exit(2); }
}

int main(int argc, char** argv) {
    if (argc != 10) {
        fprintf(stderr, "Usage: summit4_cpu <n_jobs> <lag_lo> <lag_hi> <t0_lo> <t0_hi> <dims> <modes> <shifts> <out>\n");
        return 2;
    }
    uint32_t n_jobs = (uint32_t)atoi(argv[1]);
    std::vector<S1024> lag_lo((size_t)n_jobs * S4_LAG_STRIDE), lag_hi((size_t)n_jobs * S4_LAG_STRIDE);
    std::vector<S1024> t0_lo(n_jobs), t0_hi(n_jobs), shifts(n_jobs);
    std::vector<uint32_t> dims(n_jobs), modes(n_jobs);
    read_exact(argv[2], lag_lo.data(), lag_lo.size() * sizeof(S1024));
    read_exact(argv[3], lag_hi.data(), lag_hi.size() * sizeof(S1024));
    read_exact(argv[4], t0_lo.data(), t0_lo.size() * sizeof(S1024));
    read_exact(argv[5], t0_hi.data(), t0_hi.size() * sizeof(S1024));
    read_exact(argv[6], dims.data(), dims.size() * sizeof(uint32_t));
    read_exact(argv[7], modes.data(), modes.size() * sizeof(uint32_t));
    read_exact(argv[8], shifts.data(), shifts.size() * sizeof(S1024));

    std::vector<S4JobOut> outs(n_jobs);
    std::vector<std::thread> ths;
    for (uint32_t m = 0u; m < n_jobs; ++m) {
        ths.emplace_back([&, m]() {
            s4_job_single(&lag_lo[(size_t)m * S4_LAG_STRIDE], &lag_hi[(size_t)m * S4_LAG_STRIDE],
                          t0_lo[m], t0_hi[m], shifts[m], dims[m], modes[m], outs[m]);
        });
    }
    for (auto& t : ths) t.join();
    write_exact(argv[9], outs.data(), outs.size() * sizeof(S4JobOut));
    return 0;
}
#endif
