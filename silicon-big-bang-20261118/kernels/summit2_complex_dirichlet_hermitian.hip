// Pure-Silicon Mathematical "Big Bang" — Summit 2A (Epochs 97..100) Kernel Suite
// (`kernels/summit2_complex_dirichlet_hermitian.hip`:
//   1. Exact On-Chip Cyclotomic Polynomial `\Phi_L(X)` Constructor & Algebraic Ring
//      `\Z[\zeta_L] = \Z[X]/(\Phi_L(X))` Evaluator across All `66` Primitive Non-Real
//      Complex Dirichlet Characters Modulo `q in {5, 7, 9, 11, 13, 15, 16, 17, 19, 20}`,
//      Certifying `|\tau(\chi)|^2 = \tau(\chi)\overline{\tau(\chi)} == q`, Shifted
//      Gauss-Sum Primitivity `\tau(\chi, b) == \overline{\chi(b)}\tau(\chi)`, and
//      Ramanujan's Sum Identity `c_q(n) == \mu(q/(q,n)) \phi(q)/\phi(q/(q,n))`;
//   2. Freestanding `1024`-Bit `S1024` (`2^-384`) Cooperative `2N x 2N` Real
//      Block-Symmetric `LDL^T` Certifier for `8` Genuine Non-Real Complex Hermitian
//      Barner-Weil Explicit-Formula Operators `H_\chi = A_\chi + i B_\chi`
//      (`B_\chi^T = -B_\chi != 0`, `N in {32, 64}` Complex -> `64 x 64` & `128 x 128`
//      Real Block) across `q in {5, 7, 11, 13}` Reaching All `5,281` Prime Powers
//      `p^m <= 50,683`!).
//
// Zero non-integer types or instructions exist anywhere in this file.
// Mandatory Scope Note: Finite-width / bounded-prime-power complex Dirichlet explicit-
// formula positivity certificates say nothing about the zeros of L(s, chi) over Q;
// literature equivalences remain on paper_inputs and no route to RH or GRH is claimed.

#if defined(BB_HOST_MAIN)
#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif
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
typedef short int16_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#endif

static constexpr uint32_t S2_NUM_CHARS = 66u;
static constexpr uint32_t S2_MAX_Q     = 20u;
static constexpr uint32_t S2_MAX_L     = 342u;
static constexpr uint32_t S2_POLY_CAP  = 384u;

static constexpr uint32_t S2_MAX_CDIM  = 64u;   // complex dimension `N <= 64`
static constexpr uint32_t S2_CELEM     = S2_MAX_CDIM * S2_MAX_CDIM; // 4,096
static constexpr uint32_t S2_MAX_RDIM  = 64u;   // `2N = 64` explicit real-block cross-check on `N = 32`
static constexpr uint32_t S2_RELEM     = S2_MAX_RDIM * S2_MAX_RDIM; // 4,096
static constexpr uint32_t S2_N_RBLK    = 4u;    // 4 `N = 32` (`64x64` real block `[[A, -B], [B, A]]`)
static constexpr uint32_t S2_N_HERM    = 8u;    // 8 native Complex Hermitian `LDL*` (`4x 32x32` + `4x 64x64`)

// ===========================================================================
// Part 1: Freestanding `1024`-Bit `S1024` (`2^-384`) Arithmetic
// ===========================================================================
struct S1024 {
    uint64_t w[16];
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

DEV bool s1024_is_neg(const S1024& a) { return (a.w[15] >> 63u) != 0ULL; }

DEV bool s1024_is_zero(const S1024& a) {
    uint64_t acc = 0ULL;
    for (uint32_t i = 0u; i < 16u; ++i) acc |= a.w[i];
    return acc == 0ULL;
}

DEV bool s1024_is_pos(const S1024& a) { return !s1024_is_neg(a) && !s1024_is_zero(a); }

DEV void s1024_flag_ovf(uint32_t* ovf) {
    if (ovf != nullptr) __atomic_store_n(ovf, 1u, __ATOMIC_RELAXED);
}

// Signed 1024-bit add; sets the sticky flag `*ovf = 1` on two's-complement wraparound.
DEV S1024 s1024_add(uint32_t* ovf, const S1024& a, const S1024& b) {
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
    bool na = (a.w[15] >> 63u) != 0ULL, nb = (b.w[15] >> 63u) != 0ULL, nr = (r.w[15] >> 63u) != 0ULL;
    if (na == nb && nr != na) s1024_flag_ovf(ovf);
    return r;
}

// Raw two's-complement negation (no flag): only for unsigned-magnitude use in `s1024_abs_u`.
DEV S1024 s1024_neg_raw(const S1024& a) {
    uint64_t c = 1ULL;
    S1024 r;
    for (uint32_t i = 0u; i < 16u; ++i) {
        uint64_t inv = ~a.w[i];
        uint64_t s = inv + c;
        c = (s < inv) ? 1ULL : 0ULL;
        r.w[i] = s;
    }
    return r;
}

// Signed negation: flags `-MIN` (the only overflowing input).
DEV S1024 s1024_neg(uint32_t* ovf, const S1024& a) {
    S1024 r = s1024_neg_raw(a);
    if (((a.w[15] >> 63u) != 0ULL) && ((r.w[15] >> 63u) != 0ULL)) s1024_flag_ovf(ovf);
    return r;
}

DEV S1024 s1024_sub(uint32_t* ovf, const S1024& a, const S1024& b) {
    return s1024_add(ovf, a, s1024_neg(ovf, b));
}

DEV int s1024_cmp(const S1024& a, const S1024& b) {
    bool na = s1024_is_neg(a), nb = s1024_is_neg(b);
    if (na != nb) return na ? -1 : 1;
    for (int i = 15; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

DEV S1024 s1024_abs_u(const S1024& a) { return s1024_is_neg(a) ? s1024_neg_raw(a) : a; }

DEV void mul64_u128_s2(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) {
    uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32u;
    uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32u;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    lo = (p00 & 0xFFFFFFFFULL) | (mid << 32u);
    hi = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
}

DEV void s1024_mul_s2048(const S1024& a, const S1024& b, U2048& out) {
    bool neg_a = s1024_is_neg(a), neg_b = s1024_is_neg(b);
    S1024 ua = s1024_abs_u(a), ub = s1024_abs_u(b);
    U2048 p;
    for (uint32_t k = 0u; k < 32u; ++k) p.w[k] = 0ULL;
    for (uint32_t i = 0u; i < 16u; ++i) {
        if (ua.w[i] == 0ULL) continue;
        uint64_t carry = 0ULL;
        for (uint32_t j = 0u; j < 16u; ++j) {
            uint64_t lo, hi;
            mul64_u128_s2(ua.w[i], ub.w[j], lo, hi);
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

// `p` is a two's-complement 2048-bit product; the floor of `p >> 384` must fit signed 1024 bits,
// i.e. bits 1407..2047 of `p` must all equal the sign bit; otherwise `*ovf` is set.
DEV void s2048_shr384_floor_ceil(uint32_t* ovf, const U2048& p, S1024& flr, S1024& cil) {
    for (uint32_t k = 0u; k < 16u; ++k) flr.w[k] = p.w[k + 6u];
    uint64_t top = p.w[21] >> 63u;
    uint64_t ext = (top != 0ULL) ? ~0ULL : 0ULL;
    for (uint32_t k = 22u; k < 32u; ++k) {
        if (p.w[k] != ext) { s1024_flag_ovf(ovf); break; }
    }
    uint64_t rem = 0ULL;
    for (uint32_t k = 0u; k < 6u; ++k) rem |= p.w[k];
    if (rem != 0ULL) {
        S1024 one = s1024_zero();
        one.w[0] = 1ULL;
        cil = s1024_add(ovf, flr, one);
    } else {
        cil = flr;
    }
}

DEV void s1024_iv_mul_shr384(
    uint32_t* ovf,
    const S1024& a0, const S1024& a1,
    const S1024& b0, const S1024& b1,
    S1024& o0, S1024& o1
) {
    S1024 fl[4], cl[4];
    U2048 p;
    s1024_mul_s2048(a0, b0, p); s2048_shr384_floor_ceil(ovf, p, fl[0], cl[0]);
    s1024_mul_s2048(a0, b1, p); s2048_shr384_floor_ceil(ovf, p, fl[1], cl[1]);
    s1024_mul_s2048(a1, b0, p); s2048_shr384_floor_ceil(ovf, p, fl[2], cl[2]);
    s1024_mul_s2048(a1, b1, p); s2048_shr384_floor_ceil(ovf, p, fl[3], cl[3]);
    S1024 mn = fl[0], mx = cl[0];
    for (uint32_t k = 1u; k < 4u; ++k) {
        if (s1024_cmp(fl[k], mn) < 0) mn = fl[k];
        if (s1024_cmp(cl[k], mx) > 0) mx = cl[k];
    }
    o0 = mn;
    o1 = mx;
}

// Certified interval square `[a0, a1]^2 >> 384` (always `>= 0` even when `a0 <= 0 <= a1`!)
DEV void s1024_iv_sq_shr384(uint32_t* ovf, const S1024& a0, const S1024& a1, S1024& o0, S1024& o1) {
    bool n0 = s1024_is_neg(a0);
    bool n1 = s1024_is_neg(a1);
    if (n0 && !n1) {
        S1024 ua0 = s1024_neg(ovf, a0);
        S1024 mx = (s1024_cmp(ua0, a1) > 0) ? ua0 : a1;
        U2048 p;
        s1024_mul_s2048(mx, mx, p);
        S1024 fl, cl;
        s2048_shr384_floor_ceil(ovf, p, fl, cl);
        o0 = s1024_zero();
        o1 = cl;
    } else {
        U2048 p0, p1;
        S1024 fl0, cl0, fl1, cl1;
        s1024_mul_s2048(a0, a0, p0); s2048_shr384_floor_ceil(ovf, p0, fl0, cl0);
        s1024_mul_s2048(a1, a1, p1); s2048_shr384_floor_ceil(ovf, p1, fl1, cl1);
        o0 = (s1024_cmp(fl0, fl1) < 0) ? fl0 : fl1;
        o1 = (s1024_cmp(cl0, cl1) > 0) ? cl0 : cl1;
    }
}

DEV void u1408_shl384_div_u1024_s2(uint32_t* ovf, const S1024& ua, const S1024& ud, S1024& q_out, bool& rem_nz) {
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
            if (bit < 1024) Q.w[bit >> 6] |= (1ULL << (bit & 63));
            else s1024_flag_ovf(ovf);
        }
    }
    if (s1024_is_neg(Q)) s1024_flag_ovf(ovf);  // quotient magnitude must fit signed 1024 bits
    q_out = Q;
    uint64_t racc = 0ULL;
    for (uint32_t k = 0u; k < 17u; ++k) racc |= R[k];
    rem_nz = (racc != 0ULL);
}

DEV S1024 s1024_shl384_div_floor(uint32_t* ovf, const S1024& a, const S1024& d_pos) {
    if (s1024_is_zero(a)) return s1024_zero();
    bool neg = s1024_is_neg(a);
    S1024 ua = s1024_abs_u(a), q;
    bool rnz = false;
    u1408_shl384_div_u1024_s2(ovf, ua, d_pos, q, rnz);
    if (!neg) return q;
    S1024 nq = s1024_neg(ovf, q);
    if (rnz) {
        S1024 one = s1024_zero();
        one.w[0] = 1ULL;
        nq = s1024_sub(ovf, nq, one);
    }
    return nq;
}

DEV S1024 s1024_shl384_div_ceil(uint32_t* ovf, const S1024& a, const S1024& d_pos) {
    if (s1024_is_zero(a)) return s1024_zero();
    bool neg = s1024_is_neg(a);
    S1024 ua = s1024_abs_u(a), q;
    bool rnz = false;
    u1408_shl384_div_u1024_s2(ovf, ua, d_pos, q, rnz);
    if (!neg) {
        if (rnz) {
            S1024 one = s1024_zero();
            one.w[0] = 1ULL;
            q = s1024_add(ovf, q, one);
        }
        return q;
    }
    return s1024_neg(ovf, q);
}

DEV void s1024_iv_div_pos(
    uint32_t* ovf,
    const S1024& a0, const S1024& a1,
    const S1024& d0, const S1024& d1,
    S1024& o0, S1024& o1
) {
    o0 = s1024_is_neg(a0) ? s1024_shl384_div_floor(ovf, a0, d0) : s1024_shl384_div_floor(ovf, a0, d1);
    o1 = s1024_is_neg(a1) ? s1024_shl384_div_ceil(ovf, a1, d1)  : s1024_shl384_div_ceil(ovf, a1, d0);
}

// ===========================================================================
// Part 2: Kernel 1 — On-Chip Cyclotomic Polynomial `\Phi_L(X)` Constructor,
// Exact Gauss-Sum Norm `|\tau(\chi)|^2 == q`, Primitivity & Ramanujan Sums
// ===========================================================================
struct S2CharSpec {
    uint16_t q;
    uint16_t order_m;
    uint16_t lcm_L;
    uint16_t phi_L;
    uint16_t parity_a;       // 0 for even (`\chi(-1)=+1`), 1 for odd (`\chi(-1)=-1`)
    uint16_t pad0;
    uint16_t exp_m[S2_MAX_Q]; // `0xFFFF` if `gcd(a, q) > 1`, else `e in 0..m-1` (`\chi(a) = \zeta_m^e`)
};
static_assert(sizeof(S2CharSpec) == 52, "S2CharSpec must be 52 bytes");

struct S2CycloOut {
    uint32_t q;
    uint32_t order_m;
    uint32_t lcm_L;
    uint32_t phi_L_built;
    uint32_t mult_hom_ok;     // 1 iff `\chi(a)\chi(b) == \chi(ab mod q)` for all `a, b`
    uint32_t orthog_zero_ok;  // 1 iff `\sum_a \chi(a) == 0 (mod \Phi_L(X))`
    uint32_t gauss_norm_q_ok; // 1 iff `\tau(\chi)\overline{\tau(\chi)} == q * X^0 (mod \Phi_L(X))`
    uint32_t shift_prim_ok;   // 1 iff `\tau(\chi, b) == \overline{\chi(b)}\tau(\chi) (mod \Phi_L)` for all `b`
    uint32_t ramanujan_ok;    // 1 iff `c_q(n) == \mu(q/(q,n))\phi(q)/\phi(q/(q,n))` for `n=1..q`
    int32_t  norm_const_term; // must equal `q`
    int32_t  max_abs_phi_coeff;
    uint32_t pad;
};
static_assert(sizeof(S2CycloOut) == 48, "S2CycloOut must be 48 bytes");

struct ParamsS2Cyclo {
    const S2CharSpec* specs;
    S2CycloOut*       out;
};

DEV uint32_t s2_gcd(uint32_t a, uint32_t b) {
    while (b != 0u) {
        uint32_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

DEV int32_t s2_mobius_and_phi(uint32_t n, uint32_t& phi_out) {
    uint32_t rem = n;
    uint32_t phi = n;
    int32_t  mu  = 1;
    for (uint32_t p = 2u; p * p <= rem; ++p) {
        if (rem % p == 0u) {
            phi -= phi / p;
            uint32_t cnt = 0u;
            while (rem % p == 0u) { rem /= p; ++cnt; }
            if (cnt >= 2u) mu = 0;
            else mu = -mu;
        }
    }
    if (rem > 1u) {
        phi -= phi / rem;
        mu = -mu;
    }
    phi_out = phi;
    return mu;
}

// Build monic cyclotomic polynomial `\Phi_N(X)` in `poly[0..deg_out]` (`N <= 342`) from scratch!
// Uses `\Phi_1(X) = X - 1`, `\Phi_{pM}(X) = \Phi_M(X^p) / \Phi_M(X)` for distinct primes `p | N`,
// and `\Phi_N(X) = \Phi_{rad(N)}(X^{N / rad(N)})`.
DEV bool s2_build_cyclotomic_poly(uint32_t N, int64_t* poly, uint32_t& deg_out, int64_t* scratch_a, int64_t* scratch_q) {
    if (N == 0u || N > S2_MAX_L) return false;
    uint32_t primes[8];
    uint32_t n_primes = 0u;
    uint32_t rad = 1u;
    uint32_t rem = N;
    for (uint32_t p = 2u; p <= rem; ++p) {
        if (rem % p == 0u) {
            primes[n_primes++] = p;
            rad *= p;
            while (rem % p == 0u) rem /= p;
        }
    }

    for (uint32_t i = 0u; i < S2_POLY_CAP; ++i) poly[i] = 0LL;
    poly[0] = -1LL;
    poly[1] = 1LL;
    uint32_t deg = 1u;

    for (uint32_t pi = 0u; pi < n_primes; ++pi) {
        uint32_t p = primes[pi];
        uint32_t num_deg = deg * p;
        if (num_deg >= S2_POLY_CAP) return false;
        for (uint32_t i = 0u; i <= num_deg; ++i) scratch_a[i] = 0LL;
        for (uint32_t i = 0u; i <= deg; ++i) scratch_a[i * p] = poly[i];

        // Exact monic polynomial division `scratch_a / poly` (`poly[deg] == 1`)!
        uint32_t q_deg = num_deg - deg;
        for (uint32_t i = 0u; i <= q_deg; ++i) scratch_q[i] = 0LL;
        for (int k = (int)num_deg; k >= (int)deg; --k) {
            int64_t lead = scratch_a[k];
            scratch_q[k - (int)deg] = lead;
            if (lead != 0LL) {
                for (uint32_t j = 0u; j <= deg; ++j) {
                    scratch_a[k - (int)deg + (int)j] -= lead * poly[j];
                }
            }
        }
        // Verify zero remainder!
        for (uint32_t r = 0u; r < deg; ++r) {
            if (scratch_a[r] != 0LL) return false;
        }
        for (uint32_t i = 0u; i <= deg; ++i) poly[i] = 0LL;
        for (uint32_t i = 0u; i <= q_deg; ++i) poly[i] = scratch_q[i];
        deg = q_deg;
    }

    uint32_t scale = N / rad;
    if (scale > 1u) {
        uint32_t final_deg = deg * scale;
        if (final_deg >= S2_POLY_CAP) return false;
        for (uint32_t i = 0u; i <= final_deg; ++i) scratch_a[i] = 0LL;
        for (uint32_t i = 0u; i <= deg; ++i) scratch_a[i * scale] = poly[i];
        for (uint32_t i = 0u; i <= final_deg; ++i) poly[i] = scratch_a[i];
        deg = final_deg;
    }
    deg_out = deg;
    return true;
}

// In-place reduction of `p[0..p_deg]` modulo monic `phi[0..phi_deg]` (`phi[phi_deg] == 1`)!
DEV void s2_mod_monic_poly(int64_t* p, uint32_t p_deg, const int64_t* phi, uint32_t phi_deg) {
    for (int k = (int)p_deg; k >= (int)phi_deg; --k) {
        int64_t lead = p[k];
        if (lead != 0LL) {
            for (uint32_t j = 0u; j <= phi_deg; ++j) {
                p[k - (int)phi_deg + (int)j] -= lead * phi[j];
            }
        }
    }
}

DEV void s2_eval_one_char(
    const S2CharSpec& sp,
    S2CycloOut& res,
    int64_t* phi,
    int64_t* sc_a,
    int64_t* sc_b,
    int64_t* sc_c
) {
    uint32_t q = sp.q;
    uint32_t m = sp.order_m;
    uint32_t L = sp.lcm_L;
    uint32_t step_m = L / m;
    uint32_t step_q = L / q;

    uint32_t phi_deg = 0u;
    bool built = s2_build_cyclotomic_poly(L, phi, phi_deg, sc_a, sc_b);
    int64_t max_abs_c = 0LL;
    for (uint32_t i = 0u; i <= phi_deg; ++i) {
        int64_t v = (phi[i] < 0LL) ? -phi[i] : phi[i];
        if (v > max_abs_c) max_abs_c = v;
    }

    // 1. Multiplicative homomorphism `\chi(a)\chi(b) == \chi(ab mod q)` + parity check `\chi(q-1) == (-1)^parity`
    bool mult_ok = built && (phi_deg == sp.phi_L);
    uint16_t e_minus1 = sp.exp_m[q - 1u];
    if (sp.parity_a == 0u) {
        if (e_minus1 != 0u) mult_ok = false;
    } else {
        if (2u * (uint32_t)e_minus1 != m) mult_ok = false;
    }
    for (uint32_t a = 0u; a < q; ++a) {
        for (uint32_t b = 0u; b < q; ++b) {
            uint32_t ab = (a * b) % q;
            uint16_t ea = sp.exp_m[a], eb = sp.exp_m[b], eab = sp.exp_m[ab];
            if (ea == 0xFFFFu || eb == 0xFFFFu) {
                if (eab != 0xFFFFu) mult_ok = false;
            } else {
                if (eab != ((uint32_t)ea + (uint32_t)eb) % m) mult_ok = false;
            }
        }
    }

    // 2. Character orthogonality `\sum_{a=1}^{q-1} \chi(a) == 0 (mod \Phi_L(X))`
    for (uint32_t i = 0u; i < L; ++i) sc_a[i] = 0LL;
    for (uint32_t a = 1u; a < q; ++a) {
        if (sp.exp_m[a] != 0xFFFFu) {
            sc_a[(uint32_t)sp.exp_m[a] * step_m] += 1LL;
        }
    }
    s2_mod_monic_poly(sc_a, L - 1u, phi, phi_deg);
    bool orth_ok = built;
    for (uint32_t i = 0u; i < phi_deg; ++i) if (sc_a[i] != 0LL) orth_ok = false;

    // 3. Gauss sum `\tau(\chi)` in `\Z[C_L]` -> `\tau(\chi) * \overline{\tau(\chi)} (mod \Phi_L(X)) == q`!
    // Store unreduced `\tau(\chi)` in `sc_a[0..L-1]`
    for (uint32_t i = 0u; i < L; ++i) sc_a[i] = 0LL;
    for (uint32_t a = 1u; a < q; ++a) {
        if (sp.exp_m[a] != 0xFFFFu) {
            uint32_t ex = ((uint32_t)sp.exp_m[a] * step_m + a * step_q) % L;
            sc_a[ex] += 1LL;
        }
    }
    // Group-ring norm `sc_b[u] = \sum_{r=0}^{L-1} sc_a[r] * sc_a[(r + L - u) % L]` (`r - s == u mod L`)
    for (uint32_t u = 0u; u < L; ++u) {
        int64_t acc = 0LL;
        for (uint32_t r = 0u; r < L; ++r) {
            uint32_t s = (r + L - u) % L;
            acc += sc_a[r] * sc_a[s];
        }
        sc_b[u] = acc;
    }
    s2_mod_monic_poly(sc_b, L - 1u, phi, phi_deg);
    bool norm_ok = built && (sc_b[0] == (int64_t)q);
    for (uint32_t i = 1u; i < phi_deg; ++i) if (sc_b[i] != 0LL) norm_ok = false;
    int32_t norm_c0 = (int32_t)sc_b[0];

    // 4. Shifted Gauss sums `\tau(\chi, b) == \overline{\chi(b)} \tau(\chi, 1) (mod \Phi_L(X))` for all `b = 0..q-1`!
    bool shift_ok = built;
    for (uint32_t b = 0u; b < q; ++b) {
        for (uint32_t i = 0u; i < L; ++i) sc_b[i] = 0LL;
        for (uint32_t a = 1u; a < q; ++a) {
            if (sp.exp_m[a] != 0xFFFFu) {
                uint32_t ex = ((uint32_t)sp.exp_m[a] * step_m + ((a * b) % q) * step_q) % L;
                sc_b[ex] += 1LL;
            }
        }
        if (sp.exp_m[b] != 0xFFFFu) {
            // Subtract `\overline{\chi(b)} \tau(\chi, 1)` where `\overline{\chi(b)} = \zeta_m^{(m - e_b) % m}`
            uint32_t neg_eb = (m - (uint32_t)sp.exp_m[b]) % m;
            uint32_t rot = (neg_eb * step_m) % L;
            for (uint32_t u = 0u; u < L; ++u) {
                sc_b[(u + rot) % L] -= sc_a[u];
            }
        }
        s2_mod_monic_poly(sc_b, L - 1u, phi, phi_deg);
        for (uint32_t i = 0u; i < phi_deg; ++i) if (sc_b[i] != 0LL) shift_ok = false;
    }

    // 5. Ramanujan sums `c_q(n) = \sum_{(a,q)=1} \zeta_q^{a n} == \mu(q/g) * \phi(q) / \phi(q/g)` in `\Z[\zeta_q]`!
    uint32_t phi_q_deg = 0u;
    bool built_q = s2_build_cyclotomic_poly(q, sc_c, phi_q_deg, sc_a, sc_b);
    uint32_t phi_q_val = 0u;
    (void)s2_mobius_and_phi(q, phi_q_val);
    bool ram_ok = built_q && (phi_q_deg == phi_q_val);
    for (uint32_t n = 1u; n <= q; ++n) {
        for (uint32_t i = 0u; i < q; ++i) sc_a[i] = 0LL;
        for (uint32_t a = 1u; a < q; ++a) {
            if (s2_gcd(a, q) == 1u) {
                sc_a[(a * n) % q] += 1LL;
            }
        }
        s2_mod_monic_poly(sc_a, q - 1u, sc_c, phi_q_deg);
        uint32_t g = s2_gcd(q, n);
        uint32_t d = q / g;
        uint32_t phi_d = 0u;
        int32_t mu_d = s2_mobius_and_phi(d, phi_d);
        int64_t expected = (int64_t)mu_d * (int64_t)(phi_q_val / phi_d);
        if (sc_a[0] != expected) ram_ok = false;
        for (uint32_t i = 1u; i < phi_q_deg; ++i) if (sc_a[i] != 0LL) ram_ok = false;
    }

    res.q               = q;
    res.order_m         = m;
    res.lcm_L           = L;
    res.phi_L_built     = phi_deg;
    res.mult_hom_ok     = mult_ok ? 1u : 0u;
    res.orthog_zero_ok  = orth_ok ? 1u : 0u;
    res.gauss_norm_q_ok = norm_ok ? 1u : 0u;
    res.shift_prim_ok   = shift_ok ? 1u : 0u;
    res.ramanujan_ok    = ram_ok ? 1u : 0u;
    res.norm_const_term = norm_c0;
    res.max_abs_phi_coeff = (int32_t)max_abs_c;
    res.pad             = 0u;
}

#if !defined(BB_HOST_MAIN)
KERNEL void k_s2a_cyclotomic_gauss_ramanujan(ParamsS2Cyclo p) {
    uint32_t c_idx = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    uint32_t tid   = (uint32_t)__builtin_amdgcn_workitem_id_x();
    if (c_idx >= S2_NUM_CHARS) return;

    __shared__ int64_t sh_phi[S2_POLY_CAP];
    __shared__ int64_t sh_a[S2_POLY_CAP];
    __shared__ int64_t sh_b[S2_POLY_CAP];
    __shared__ int64_t sh_c[S2_POLY_CAP];

    if (tid == 0u) {
        S2CycloOut res;
        s2_eval_one_char(p.specs[c_idx], res, sh_phi, sh_a, sh_b, sh_c);
        p.out[c_idx] = res;
    }
}
#endif

// ===========================================================================
// Part 3A: Kernel 2 — Cooperative `S1024` (`2^-384`) `2N x 2N` (`64 x 64`)
// Real Block-Symmetric `LDL^T` Cross-Certifier (`M = [[A, -B], [B, A]]`, `N = 32`)!
// ===========================================================================
struct S2RBlkOut {
    S1024    pivots_lo[S2_MAX_RDIM];
    S1024    min_pivot_lo;
    S1024    max_diag_width;
    S1024    max_abs_imag_lo;
    uint32_t complex_dim_N;
    uint32_t real_block_dim;   // `64`
    uint32_t modulus_q;
    uint32_t skew_sym_ok;
    uint32_t nonzero_imag_ok;
    uint32_t certified_pd;
    uint32_t pad[26];
};
static_assert(sizeof(S2RBlkOut) == 8704, "S2RBlkOut must be 8704 bytes");

struct ParamsS2RBlk {
    const S1024*    A_lo;     // first `4` (`N=32`) matrices
    const S1024*    A_hi;
    const S1024*    B_lo;
    const S1024*    B_hi;
    S1024*          work_lo;  // `4 * 4096`
    S1024*          work_hi;  // `4 * 4096`
    const uint32_t* cdims;
    const uint32_t* moduli;
    S2RBlkOut*      out;
};

#if !defined(BB_HOST_MAIN)
KERNEL void k_s2a_s1024_hermitian_block_ldlt(ParamsS2RBlk p) {
    uint32_t m_idx = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    uint32_t tid   = (uint32_t)__builtin_amdgcn_workitem_id_x();
    if (m_idx >= S2_N_RBLK) return;

    __shared__ S1024    sh_d0;
    __shared__ S1024    sh_d1;
    __shared__ uint32_t sh_ok;
    __shared__ uint32_t sh_skew_bad;
    __shared__ uint32_t sh_ovf;
    uint32_t* ovf = &sh_ovf;

    uint32_t N    = p.cdims[m_idx];
    uint32_t rdim = 2u * N;
    const S1024* Alo = p.A_lo + (uint64_t)m_idx * S2_CELEM;
    const S1024* Ahi = p.A_hi + (uint64_t)m_idx * S2_CELEM;
    const S1024* Blo = p.B_lo + (uint64_t)m_idx * S2_CELEM;
    const S1024* Bhi = p.B_hi + (uint64_t)m_idx * S2_CELEM;
    S1024* Lo = p.work_lo + (uint64_t)m_idx * S2_RELEM;
    S1024* Hi = p.work_hi + (uint64_t)m_idx * S2_RELEM;

    if (tid == 0u) {
        sh_ok = 1u;
        sh_skew_bad = 0u;
        sh_ovf = 0u;
        for (uint32_t k = 0u; k < S2_MAX_RDIM; ++k) p.out[m_idx].pivots_lo[k] = s1024_zero();
        p.out[m_idx].min_pivot_lo    = s1024_zero();
        p.out[m_idx].max_diag_width  = s1024_zero();
        p.out[m_idx].max_abs_imag_lo = s1024_zero();
        p.out[m_idx].complex_dim_N   = N;
        p.out[m_idx].real_block_dim  = rdim;
        p.out[m_idx].modulus_q       = p.moduli[m_idx];
        for (uint32_t z = 0u; z < 26u; ++z) p.out[m_idx].pad[z] = 0u;
    }
    for (uint32_t idx = tid; idx < S2_RELEM; idx += 256u) {
        Lo[idx] = s1024_zero();
        Hi[idx] = s1024_zero();
    }
    BB_SYNC();

    for (uint32_t idx = tid; idx < N * N; idx += 256u) {
        uint32_t i = idx / N;
        uint32_t j = idx % N;
        uint32_t cij = i * S2_MAX_CDIM + j;
        uint32_t cji = j * S2_MAX_CDIM + i;

        S1024 a0 = Alo[cij], a1 = Ahi[cij];
        S1024 b0 = Blo[cij], b1 = Bhi[cij];
        S1024 nb0 = s1024_neg(ovf, b1), nb1 = s1024_neg(ovf, b0);

        if (s1024_cmp(Blo[cji], nb0) != 0 || s1024_cmp(Bhi[cji], nb1) != 0) {
            __atomic_store_n(&sh_skew_bad, 1u, __ATOMIC_RELAXED);
        }
        if (s1024_cmp(Alo[cji], a0) != 0 || s1024_cmp(Ahi[cji], a1) != 0) {
            __atomic_store_n(&sh_skew_bad, 1u, __ATOMIC_RELAXED);  // A^T == A fails
        }
        if (i == j && (!s1024_is_zero(b0) || !s1024_is_zero(b1))) {
            __atomic_store_n(&sh_skew_bad, 1u, __ATOMIC_RELAXED);
        }

        Lo[i * S2_MAX_RDIM + j] = a0;               Hi[i * S2_MAX_RDIM + j] = a1;
        Lo[i * S2_MAX_RDIM + (N + j)] = nb0;        Hi[i * S2_MAX_RDIM + (N + j)] = nb1;
        Lo[(N + i) * S2_MAX_RDIM + j] = b0;         Hi[(N + i) * S2_MAX_RDIM + j] = b1;
        Lo[(N + i) * S2_MAX_RDIM + (N + j)] = a0;   Hi[(N + i) * S2_MAX_RDIM + (N + j)] = a1;
    }
    BB_SYNC();

    if (tid == 0u) {
        S1024 max_im = s1024_zero();
        for (uint32_t i = 0u; i < N; ++i) {
            for (uint32_t j = 0u; j < N; ++j) {
                S1024 b0 = Blo[i * S2_MAX_CDIM + j];
                S1024 b1 = Bhi[i * S2_MAX_CDIM + j];
                S1024 abs_lo = s1024_zero();
                if (s1024_is_pos(b0)) abs_lo = b0;
                else if (s1024_is_neg(b1)) abs_lo = s1024_neg(ovf, b1);
                if (s1024_cmp(abs_lo, max_im) > 0) max_im = abs_lo;
            }
        }
        p.out[m_idx].max_abs_imag_lo = max_im;
        p.out[m_idx].skew_sym_ok     = (sh_skew_bad == 0u) ? 1u : 0u;
        p.out[m_idx].nonzero_imag_ok = s1024_is_pos(max_im) ? 1u : 0u;
        if (sh_skew_bad != 0u || !s1024_is_pos(max_im)) sh_ok = 0u;
    }
    BB_SYNC();

    for (uint32_t k = 0u; k < rdim; ++k) {
        if (tid == 0u && sh_ok != 0u && __atomic_load_n(ovf, __ATOMIC_RELAXED) != 0u) sh_ok = 0u;
        if (tid == 0u && sh_ok != 0u) {
            S1024 d0 = Lo[k * S2_MAX_RDIM + k];
            S1024 d1 = Hi[k * S2_MAX_RDIM + k];
            if (!s1024_is_pos(d0) || s1024_cmp(d0, d1) > 0) {
                sh_ok = 0u;
            } else {
                sh_d0 = d0;
                sh_d1 = d1;
                p.out[m_idx].pivots_lo[k] = d0;
                if (k == 0u || s1024_cmp(d0, p.out[m_idx].min_pivot_lo) < 0) {
                    p.out[m_idx].min_pivot_lo = d0;
                }
                S1024 w = s1024_sub(ovf, d1, d0);
                if (s1024_cmp(w, p.out[m_idx].max_diag_width) > 0) {
                    p.out[m_idx].max_diag_width = w;
                }
            }
        }
        BB_SYNC();
        if (sh_ok == 0u) break;

        S1024 d0 = sh_d0, d1 = sh_d1;
        for (uint32_t i = k + 1u + tid; i < rdim; i += 256u) {
            S1024 l0, l1;
            s1024_iv_div_pos(ovf, Lo[i * S2_MAX_RDIM + k], Hi[i * S2_MAX_RDIM + k], d0, d1, l0, l1);
            Lo[i * S2_MAX_RDIM + k] = l0;
            Hi[i * S2_MAX_RDIM + k] = l1;
        }
        BB_SYNC();

        uint32_t rem = rdim - (k + 1u);
        uint32_t n_pairs = (rem * (rem + 1u)) / 2u;
        for (uint32_t p_idx = tid; p_idx < n_pairs; p_idx += 256u) {
            uint32_t r_loc = 0u;
            while (((r_loc + 1u) * (r_loc + 2u)) / 2u <= p_idx) ++r_loc;
            uint32_t c_loc = p_idx - (r_loc * (r_loc + 1u)) / 2u;
            uint32_t i = k + 1u + r_loc;
            uint32_t j = k + 1u + c_loc;

            S1024 li0 = Lo[i * S2_MAX_RDIM + k], li1 = Hi[i * S2_MAX_RDIM + k];
            S1024 lj0 = Lo[j * S2_MAX_RDIM + k], lj1 = Hi[j * S2_MAX_RDIM + k];
            S1024 m0, m1, s0, s1;
            s1024_iv_mul_shr384(ovf, li0, li1, lj0, lj1, m0, m1);
            s1024_iv_mul_shr384(ovf, m0, m1, d0, d1, s0, s1);

            Lo[i * S2_MAX_RDIM + j] = s1024_sub(ovf, Lo[i * S2_MAX_RDIM + j], s1);
            Hi[i * S2_MAX_RDIM + j] = s1024_sub(ovf, Hi[i * S2_MAX_RDIM + j], s0);
        }
        BB_SYNC();
    }

    if (tid == 0u) {
        uint32_t o = __atomic_load_n(ovf, __ATOMIC_RELAXED);
        p.out[m_idx].pad[0] = o;  // sticky signed-1024 overflow flag (host requires 0)
        p.out[m_idx].certified_pd = (sh_ok != 0u && o == 0u) ? 1u : 0u;
    }
}
#endif

// ===========================================================================
// Part 3B: Kernel 3 — Cooperative `S1024` (`2^-384`) Native Complex Hermitian
// `H = L D L^*` Positivity Certifier (`32 x 32` & `64 x 64` Complex = `64D` &
// `128D` Real State Space across All `5,280` Prime Powers `p^m <= 50,671`!)
// ===========================================================================
struct S2HermOut {
    S1024    pivots_lo[S2_MAX_CDIM]; // real Hermitian `LDL*` pivots `d_0 .. d_{N-1} > 0`
    S1024    min_pivot_lo;
    S1024    max_diag_width;
    S1024    max_abs_imag_lo;
    uint32_t complex_dim_N;          // `32` or `64`
    uint32_t real_state_dim;         // `2 * N` (`64` or `128`)
    uint32_t modulus_q;
    uint32_t skew_sym_ok;            // 1 iff `A^T == A`, `B^T == -B`, and `diag(B) == 0`
    uint32_t nonzero_imag_ok;        // 1 iff `max_abs_imag_lo > 0`
    uint32_t certified_pd;           // 1 iff all `N` real pivots `d_k > 0` (`z^* H z = \sum d_k |(L^* z)_k|^2 > 0`)
    uint32_t pad[26];
};
static_assert(sizeof(S2HermOut) == 8704, "S2HermOut must be 8704 bytes");

struct ParamsS2Herm {
    const S1024*    A_lo;     // `8 * 4096`
    const S1024*    A_hi;     // `8 * 4096`
    const S1024*    B_lo;     // `8 * 4096`
    const S1024*    B_hi;     // `8 * 4096`
    S1024*          wAr_lo;   // `8 * 4096`
    S1024*          wAr_hi;   // `8 * 4096`
    S1024*          wBi_lo;   // `8 * 4096`
    S1024*          wBi_hi;   // `8 * 4096`
    const uint32_t* cdims;
    const uint32_t* moduli;
    S2HermOut*      out;
};

#if !defined(BB_HOST_MAIN)
KERNEL void k_s2a_s1024_complex_hermitian_ldls(ParamsS2Herm p) {
    uint32_t m_idx = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    uint32_t tid   = (uint32_t)__builtin_amdgcn_workitem_id_x();
    if (m_idx >= S2_N_HERM) return;

    __shared__ S1024    sh_d0;
    __shared__ S1024    sh_d1;
    __shared__ uint32_t sh_ok;
    __shared__ uint32_t sh_herm_bad;
    __shared__ uint32_t sh_ovf;
    uint32_t* ovf = &sh_ovf;

    uint32_t N = p.cdims[m_idx];
    const S1024* sAr0 = p.A_lo   + (uint64_t)m_idx * S2_CELEM;
    const S1024* sAr1 = p.A_hi   + (uint64_t)m_idx * S2_CELEM;
    const S1024* sBi0 = p.B_lo   + (uint64_t)m_idx * S2_CELEM;
    const S1024* sBi1 = p.B_hi   + (uint64_t)m_idx * S2_CELEM;
    S1024* Ar0 = p.wAr_lo + (uint64_t)m_idx * S2_CELEM;
    S1024* Ar1 = p.wAr_hi + (uint64_t)m_idx * S2_CELEM;
    S1024* Bi0 = p.wBi_lo + (uint64_t)m_idx * S2_CELEM;
    S1024* Bi1 = p.wBi_hi + (uint64_t)m_idx * S2_CELEM;

    if (tid == 0u) {
        sh_ok = 1u;
        sh_herm_bad = 0u;
        sh_ovf = 0u;
        for (uint32_t k = 0u; k < S2_MAX_CDIM; ++k) p.out[m_idx].pivots_lo[k] = s1024_zero();
        p.out[m_idx].min_pivot_lo    = s1024_zero();
        p.out[m_idx].max_diag_width  = s1024_zero();
        p.out[m_idx].max_abs_imag_lo = s1024_zero();
        p.out[m_idx].complex_dim_N   = N;
        p.out[m_idx].real_state_dim  = 2u * N;
        p.out[m_idx].modulus_q       = p.moduli[m_idx];
        for (uint32_t z = 0u; z < 26u; ++z) p.out[m_idx].pad[z] = 0u;
    }
    for (uint32_t idx = tid; idx < S2_CELEM; idx += 256u) {
        Ar0[idx] = sAr0[idx]; Ar1[idx] = sAr1[idx];
        Bi0[idx] = sBi0[idx]; Bi1[idx] = sBi1[idx];
    }
    BB_SYNC();

    // Verify `A^T == A`, `B^T == -B`, and `diag(B) == 0` across all `(i, j)`!
    for (uint32_t idx = tid; idx < N * N; idx += 256u) {
        uint32_t i = idx / N;
        uint32_t j = idx % N;
        uint32_t cij = i * S2_MAX_CDIM + j;
        uint32_t cji = j * S2_MAX_CDIM + i;
        if (s1024_cmp(Ar0[cij], Ar0[cji]) != 0 || s1024_cmp(Ar1[cij], Ar1[cji]) != 0) {
            __atomic_store_n(&sh_herm_bad, 1u, __ATOMIC_RELAXED);
        }
        S1024 nb0 = s1024_neg(ovf, Bi1[cij]), nb1 = s1024_neg(ovf, Bi0[cij]);
        if (s1024_cmp(Bi0[cji], nb0) != 0 || s1024_cmp(Bi1[cji], nb1) != 0) {
            __atomic_store_n(&sh_herm_bad, 1u, __ATOMIC_RELAXED);
        }
        if (i == j && (!s1024_is_zero(Bi0[cij]) || !s1024_is_zero(Bi1[cij]))) {
            __atomic_store_n(&sh_herm_bad, 1u, __ATOMIC_RELAXED);
        }
    }
    BB_SYNC();

    if (tid == 0u) {
        S1024 max_im = s1024_zero();
        for (uint32_t i = 0u; i < N; ++i) {
            for (uint32_t j = 0u; j < N; ++j) {
                S1024 b0 = Bi0[i * S2_MAX_CDIM + j];
                S1024 b1 = Bi1[i * S2_MAX_CDIM + j];
                S1024 abs_lo = s1024_zero();
                if (s1024_is_pos(b0)) abs_lo = b0;
                else if (s1024_is_neg(b1)) abs_lo = s1024_neg(ovf, b1);
                if (s1024_cmp(abs_lo, max_im) > 0) max_im = abs_lo;
            }
        }
        p.out[m_idx].max_abs_imag_lo = max_im;
        p.out[m_idx].skew_sym_ok     = (sh_herm_bad == 0u) ? 1u : 0u;
        p.out[m_idx].nonzero_imag_ok = s1024_is_pos(max_im) ? 1u : 0u;
        if (sh_herm_bad != 0u || !s1024_is_pos(max_im)) sh_ok = 0u;
    }
    BB_SYNC();

    for (uint32_t k = 0u; k < N; ++k) {
        if (tid == 0u && sh_ok != 0u && __atomic_load_n(ovf, __ATOMIC_RELAXED) != 0u) sh_ok = 0u;
        if (tid == 0u && sh_ok != 0u) {
            S1024 d0 = Ar0[k * S2_MAX_CDIM + k];
            S1024 d1 = Ar1[k * S2_MAX_CDIM + k];
            if (!s1024_is_pos(d0) || s1024_cmp(d0, d1) > 0) {
                sh_ok = 0u;
            } else {
                sh_d0 = d0;
                sh_d1 = d1;
                p.out[m_idx].pivots_lo[k] = d0;
                if (k == 0u || s1024_cmp(d0, p.out[m_idx].min_pivot_lo) < 0) {
                    p.out[m_idx].min_pivot_lo = d0;
                }
                S1024 w = s1024_sub(ovf, d1, d0);
                if (s1024_cmp(w, p.out[m_idx].max_diag_width) > 0) {
                    p.out[m_idx].max_diag_width = w;
                }
            }
        }
        BB_SYNC();
        if (sh_ok == 0u) break;

        S1024 d0 = sh_d0, d1 = sh_d1;
        for (uint32_t i = k + 1u + tid; i < N; i += 256u) {
            S1024 lr0, lr1, li0, li1;
            s1024_iv_div_pos(ovf, Ar0[i * S2_MAX_CDIM + k], Ar1[i * S2_MAX_CDIM + k], d0, d1, lr0, lr1);
            s1024_iv_div_pos(ovf, Bi0[i * S2_MAX_CDIM + k], Bi1[i * S2_MAX_CDIM + k], d0, d1, li0, li1);
            Ar0[i * S2_MAX_CDIM + k] = lr0; Ar1[i * S2_MAX_CDIM + k] = lr1;
            Bi0[i * S2_MAX_CDIM + k] = li0; Bi1[i * S2_MAX_CDIM + k] = li1;
        }
        BB_SYNC();

        uint32_t rem = N - (k + 1u);
        uint32_t n_pairs = (rem * (rem + 1u)) / 2u;
        for (uint32_t p_idx = tid; p_idx < n_pairs; p_idx += 256u) {
            uint32_t r_loc = 0u;
            while (((r_loc + 1u) * (r_loc + 2u)) / 2u <= p_idx) ++r_loc;
            uint32_t c_loc = p_idx - (r_loc * (r_loc + 1u)) / 2u;
            uint32_t i = k + 1u + r_loc;
            uint32_t j = k + 1u + c_loc;

            S1024 lr0 = Ar0[i * S2_MAX_CDIM + k], lr1 = Ar1[i * S2_MAX_CDIM + k];
            S1024 li0 = Bi0[i * S2_MAX_CDIM + k], li1 = Bi1[i * S2_MAX_CDIM + k];

            if (i == j) {
                // Exact real Hermitian diagonal update `A_{i,i} -= d_k * (|L_{i,k}^{re}|^2 + |L_{i,k}^{im}|^2)`!
                S1024 sr0, sr1, si0, si1, u0, u1;
                s1024_iv_sq_shr384(ovf, lr0, lr1, sr0, sr1);
                s1024_iv_sq_shr384(ovf, li0, li1, si0, si1);
                s1024_iv_mul_shr384(ovf, s1024_add(ovf, sr0, si0), s1024_add(ovf, sr1, si1), d0, d1, u0, u1);
                Ar0[i * S2_MAX_CDIM + i] = s1024_sub(ovf, Ar0[i * S2_MAX_CDIM + i], u1);
                Ar1[i * S2_MAX_CDIM + i] = s1024_sub(ovf, Ar1[i * S2_MAX_CDIM + i], u0);
            } else {
                // `L_{i,k} * conj(L_{j,k}) = (lr*jr + li*ji) + i * (li*jr - lr*ji)`!
                S1024 jr0 = Ar0[j * S2_MAX_CDIM + k], jr1 = Ar1[j * S2_MAX_CDIM + k];
                S1024 ji0 = Bi0[j * S2_MAX_CDIM + k], ji1 = Bi1[j * S2_MAX_CDIM + k];

                S1024 rr0, rr1, ii0, ii1, mr0, mr1;
                s1024_iv_mul_shr384(ovf, lr0, lr1, jr0, jr1, rr0, rr1);
                s1024_iv_mul_shr384(ovf, li0, li1, ji0, ji1, ii0, ii1);
                s1024_iv_mul_shr384(ovf, s1024_add(ovf, rr0, ii0), s1024_add(ovf, rr1, ii1), d0, d1, mr0, mr1);
                Ar0[i * S2_MAX_CDIM + j] = s1024_sub(ovf, Ar0[i * S2_MAX_CDIM + j], mr1);
                Ar1[i * S2_MAX_CDIM + j] = s1024_sub(ovf, Ar1[i * S2_MAX_CDIM + j], mr0);

                S1024 ij0, ij1, ri0, ri1, mi0, mi1;
                s1024_iv_mul_shr384(ovf, li0, li1, jr0, jr1, ij0, ij1);
                s1024_iv_mul_shr384(ovf, lr0, lr1, ji0, ji1, ri0, ri1);
                s1024_iv_mul_shr384(ovf, s1024_sub(ovf, ij0, ri1), s1024_sub(ovf, ij1, ri0), d0, d1, mi0, mi1);
                Bi0[i * S2_MAX_CDIM + j] = s1024_sub(ovf, Bi0[i * S2_MAX_CDIM + j], mi1);
                Bi1[i * S2_MAX_CDIM + j] = s1024_sub(ovf, Bi1[i * S2_MAX_CDIM + j], mi0);
            }
        }
        BB_SYNC();
    }

    if (tid == 0u) {
        uint32_t o = __atomic_load_n(ovf, __ATOMIC_RELAXED);
        p.out[m_idx].pad[0] = o;  // sticky signed-1024 overflow flag (host requires 0)
        p.out[m_idx].certified_pd = (sh_ok != 0u && o == 0u) ? 1u : 0u;
    }
}
#endif

// ===========================================================================
// Host Standalone CPU Differential Replay (`summit2_cpu.exe`)
// ===========================================================================
#if defined(BB_HOST_MAIN)
static void cpu_rblk_one(
    uint32_t N, uint32_t q_mod,
    const S1024* Alo, const S1024* Ahi,
    const S1024* Blo, const S1024* Bhi,
    S2RBlkOut& out
) {
    uint32_t ovf_v = 0u;
    uint32_t* ovf = &ovf_v;
    uint32_t rdim = 2u * N;
    std::vector<S1024> Lo(S2_RELEM, s1024_zero());
    std::vector<S1024> Hi(S2_RELEM, s1024_zero());

    for (uint32_t k = 0u; k < S2_MAX_RDIM; ++k) out.pivots_lo[k] = s1024_zero();
    out.min_pivot_lo    = s1024_zero();
    out.max_diag_width  = s1024_zero();
    out.max_abs_imag_lo = s1024_zero();
    out.complex_dim_N   = N;
    out.real_block_dim  = rdim;
    out.modulus_q       = q_mod;
    for (uint32_t z = 0u; z < 26u; ++z) out.pad[z] = 0u;

    bool skew_bad = false;
    S1024 max_im = s1024_zero();
    for (uint32_t i = 0u; i < N; ++i) {
        for (uint32_t j = 0u; j < N; ++j) {
            uint32_t cij = i * S2_MAX_CDIM + j;
            uint32_t cji = j * S2_MAX_CDIM + i;
            S1024 a0 = Alo[cij], a1 = Ahi[cij];
            S1024 b0 = Blo[cij], b1 = Bhi[cij];
            S1024 nb0 = s1024_neg(ovf, b1), nb1 = s1024_neg(ovf, b0);
            if (s1024_cmp(Blo[cji], nb0) != 0 || s1024_cmp(Bhi[cji], nb1) != 0) skew_bad = true;
            if (s1024_cmp(Alo[cji], a0) != 0 || s1024_cmp(Ahi[cji], a1) != 0) skew_bad = true;  // A^T == A
            if (i == j && (!s1024_is_zero(b0) || !s1024_is_zero(b1))) skew_bad = true;

            S1024 abs_lo = s1024_zero();
            if (s1024_is_pos(b0)) abs_lo = b0;
            else if (s1024_is_neg(b1)) abs_lo = s1024_neg(ovf, b1);
            if (s1024_cmp(abs_lo, max_im) > 0) max_im = abs_lo;

            Lo[i * S2_MAX_RDIM + j] = a0;               Hi[i * S2_MAX_RDIM + j] = a1;
            Lo[i * S2_MAX_RDIM + (N + j)] = nb0;        Hi[i * S2_MAX_RDIM + (N + j)] = nb1;
            Lo[(N + i) * S2_MAX_RDIM + j] = b0;         Hi[(N + i) * S2_MAX_RDIM + j] = b1;
            Lo[(N + i) * S2_MAX_RDIM + (N + j)] = a0;   Hi[(N + i) * S2_MAX_RDIM + (N + j)] = a1;
        }
    }
    out.max_abs_imag_lo = max_im;
    out.skew_sym_ok     = skew_bad ? 0u : 1u;
    out.nonzero_imag_ok = s1024_is_pos(max_im) ? 1u : 0u;

    uint32_t ok = (!skew_bad && s1024_is_pos(max_im)) ? 1u : 0u;
    for (uint32_t k = 0u; k < rdim && ok != 0u; ++k) {
        if (ovf_v != 0u) { ok = 0u; break; }
        S1024 d0 = Lo[k * S2_MAX_RDIM + k];
        S1024 d1 = Hi[k * S2_MAX_RDIM + k];
        if (!s1024_is_pos(d0) || s1024_cmp(d0, d1) > 0) {
            ok = 0u;
            break;
        }
        out.pivots_lo[k] = d0;
        if (k == 0u || s1024_cmp(d0, out.min_pivot_lo) < 0) out.min_pivot_lo = d0;
        S1024 w = s1024_sub(ovf, d1, d0);
        if (s1024_cmp(w, out.max_diag_width) > 0) out.max_diag_width = w;

        for (uint32_t i = k + 1u; i < rdim; ++i) {
            S1024 l0, l1;
            s1024_iv_div_pos(ovf, Lo[i * S2_MAX_RDIM + k], Hi[i * S2_MAX_RDIM + k], d0, d1, l0, l1);
            Lo[i * S2_MAX_RDIM + k] = l0;
            Hi[i * S2_MAX_RDIM + k] = l1;
        }
        for (uint32_t i = k + 1u; i < rdim; ++i) {
            S1024 li0 = Lo[i * S2_MAX_RDIM + k], li1 = Hi[i * S2_MAX_RDIM + k];
            for (uint32_t j = k + 1u; j <= i; ++j) {
                S1024 lj0 = Lo[j * S2_MAX_RDIM + k], lj1 = Hi[j * S2_MAX_RDIM + k];
                S1024 m0, m1, s0, s1;
                s1024_iv_mul_shr384(ovf, li0, li1, lj0, lj1, m0, m1);
                s1024_iv_mul_shr384(ovf, m0, m1, d0, d1, s0, s1);
                Lo[i * S2_MAX_RDIM + j] = s1024_sub(ovf, Lo[i * S2_MAX_RDIM + j], s1);
                Hi[i * S2_MAX_RDIM + j] = s1024_sub(ovf, Hi[i * S2_MAX_RDIM + j], s0);
            }
        }
    }
    out.pad[0] = ovf_v;
    out.certified_pd = (ok != 0u && ovf_v == 0u) ? 1u : 0u;
}

static void cpu_herm_ldls_one(
    uint32_t N, uint32_t q_mod,
    const S1024* sAr0, const S1024* sAr1,
    const S1024* sBi0, const S1024* sBi1,
    S2HermOut& out
) {
    uint32_t ovf_v = 0u;
    uint32_t* ovf = &ovf_v;
    std::vector<S1024> Ar0(sAr0, sAr0 + S2_CELEM);
    std::vector<S1024> Ar1(sAr1, sAr1 + S2_CELEM);
    std::vector<S1024> Bi0(sBi0, sBi0 + S2_CELEM);
    std::vector<S1024> Bi1(sBi1, sBi1 + S2_CELEM);

    for (uint32_t k = 0u; k < S2_MAX_CDIM; ++k) out.pivots_lo[k] = s1024_zero();
    out.min_pivot_lo    = s1024_zero();
    out.max_diag_width  = s1024_zero();
    out.max_abs_imag_lo = s1024_zero();
    out.complex_dim_N   = N;
    out.real_state_dim  = 2u * N;
    out.modulus_q       = q_mod;
    for (uint32_t z = 0u; z < 26u; ++z) out.pad[z] = 0u;

    bool herm_bad = false;
    S1024 max_im = s1024_zero();
    for (uint32_t i = 0u; i < N; ++i) {
        for (uint32_t j = 0u; j < N; ++j) {
            uint32_t cij = i * S2_MAX_CDIM + j;
            uint32_t cji = j * S2_MAX_CDIM + i;
            if (s1024_cmp(Ar0[cij], Ar0[cji]) != 0 || s1024_cmp(Ar1[cij], Ar1[cji]) != 0) herm_bad = true;
            S1024 nb0 = s1024_neg(ovf, Bi1[cij]), nb1 = s1024_neg(ovf, Bi0[cij]);
            if (s1024_cmp(Bi0[cji], nb0) != 0 || s1024_cmp(Bi1[cji], nb1) != 0) herm_bad = true;
            if (i == j && (!s1024_is_zero(Bi0[cij]) || !s1024_is_zero(Bi1[cij]))) herm_bad = true;

            S1024 b0 = Bi0[cij], b1 = Bi1[cij];
            S1024 abs_lo = s1024_zero();
            if (s1024_is_pos(b0)) abs_lo = b0;
            else if (s1024_is_neg(b1)) abs_lo = s1024_neg(ovf, b1);
            if (s1024_cmp(abs_lo, max_im) > 0) max_im = abs_lo;
        }
    }
    out.max_abs_imag_lo = max_im;
    out.skew_sym_ok     = herm_bad ? 0u : 1u;
    out.nonzero_imag_ok = s1024_is_pos(max_im) ? 1u : 0u;

    uint32_t ok = (!herm_bad && s1024_is_pos(max_im)) ? 1u : 0u;
    for (uint32_t k = 0u; k < N && ok != 0u; ++k) {
        if (ovf_v != 0u) { ok = 0u; break; }
        S1024 d0 = Ar0[k * S2_MAX_CDIM + k];
        S1024 d1 = Ar1[k * S2_MAX_CDIM + k];
        if (!s1024_is_pos(d0) || s1024_cmp(d0, d1) > 0) {
            ok = 0u;
            break;
        }
        out.pivots_lo[k] = d0;
        if (k == 0u || s1024_cmp(d0, out.min_pivot_lo) < 0) out.min_pivot_lo = d0;
        S1024 w = s1024_sub(ovf, d1, d0);
        if (s1024_cmp(w, out.max_diag_width) > 0) out.max_diag_width = w;

        for (uint32_t i = k + 1u; i < N; ++i) {
            S1024 lr0, lr1, li0, li1;
            s1024_iv_div_pos(ovf, Ar0[i * S2_MAX_CDIM + k], Ar1[i * S2_MAX_CDIM + k], d0, d1, lr0, lr1);
            s1024_iv_div_pos(ovf, Bi0[i * S2_MAX_CDIM + k], Bi1[i * S2_MAX_CDIM + k], d0, d1, li0, li1);
            Ar0[i * S2_MAX_CDIM + k] = lr0; Ar1[i * S2_MAX_CDIM + k] = lr1;
            Bi0[i * S2_MAX_CDIM + k] = li0; Bi1[i * S2_MAX_CDIM + k] = li1;
        }
        for (uint32_t i = k + 1u; i < N; ++i) {
            S1024 lr0 = Ar0[i * S2_MAX_CDIM + k], lr1 = Ar1[i * S2_MAX_CDIM + k];
            S1024 li0 = Bi0[i * S2_MAX_CDIM + k], li1 = Bi1[i * S2_MAX_CDIM + k];

            S1024 sr0, sr1, si0, si1, u0, u1;
            s1024_iv_sq_shr384(ovf, lr0, lr1, sr0, sr1);
            s1024_iv_sq_shr384(ovf, li0, li1, si0, si1);
            s1024_iv_mul_shr384(ovf, s1024_add(ovf, sr0, si0), s1024_add(ovf, sr1, si1), d0, d1, u0, u1);
            Ar0[i * S2_MAX_CDIM + i] = s1024_sub(ovf, Ar0[i * S2_MAX_CDIM + i], u1);
            Ar1[i * S2_MAX_CDIM + i] = s1024_sub(ovf, Ar1[i * S2_MAX_CDIM + i], u0);

            for (uint32_t j = k + 1u; j < i; ++j) {
                S1024 jr0 = Ar0[j * S2_MAX_CDIM + k], jr1 = Ar1[j * S2_MAX_CDIM + k];
                S1024 ji0 = Bi0[j * S2_MAX_CDIM + k], ji1 = Bi1[j * S2_MAX_CDIM + k];

                S1024 rr0, rr1, ii0, ii1, mr0, mr1;
                s1024_iv_mul_shr384(ovf, lr0, lr1, jr0, jr1, rr0, rr1);
                s1024_iv_mul_shr384(ovf, li0, li1, ji0, ji1, ii0, ii1);
                s1024_iv_mul_shr384(ovf, s1024_add(ovf, rr0, ii0), s1024_add(ovf, rr1, ii1), d0, d1, mr0, mr1);
                Ar0[i * S2_MAX_CDIM + j] = s1024_sub(ovf, Ar0[i * S2_MAX_CDIM + j], mr1);
                Ar1[i * S2_MAX_CDIM + j] = s1024_sub(ovf, Ar1[i * S2_MAX_CDIM + j], mr0);

                S1024 ij0, ij1, ri0, ri1, mi0, mi1;
                s1024_iv_mul_shr384(ovf, li0, li1, jr0, jr1, ij0, ij1);
                s1024_iv_mul_shr384(ovf, lr0, lr1, ji0, ji1, ri0, ri1);
                s1024_iv_mul_shr384(ovf, s1024_sub(ovf, ij0, ri1), s1024_sub(ovf, ij1, ri0), d0, d1, mi0, mi1);
                Bi0[i * S2_MAX_CDIM + j] = s1024_sub(ovf, Bi0[i * S2_MAX_CDIM + j], mi1);
                Bi1[i * S2_MAX_CDIM + j] = s1024_sub(ovf, Bi1[i * S2_MAX_CDIM + j], mi0);
            }
        }
    }
    out.pad[0] = ovf_v;
    out.certified_pd = (ok != 0u && ovf_v == 0u) ? 1u : 0u;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::fprintf(stderr, "Usage: %s <in_bundle.bin> <out_bundle.bin>\n", argv[0]);
        return 2;
    }
    FILE* fi = std::fopen(argv[1], "rb");
    if (!fi) return 3;

    std::vector<S2CharSpec> specs(S2_NUM_CHARS);
    std::vector<S1024> Alo(S2_N_HERM * S2_CELEM), Ahi(S2_N_HERM * S2_CELEM);
    std::vector<S1024> Blo(S2_N_HERM * S2_CELEM), Bhi(S2_N_HERM * S2_CELEM);
    std::vector<uint32_t> cdims(S2_N_HERM), mods(S2_N_HERM);

    bool r_ok = true;
    r_ok = r_ok && (std::fread(specs.data(), sizeof(S2CharSpec), specs.size(), fi) == specs.size());
    r_ok = r_ok && (std::fread(Alo.data(), sizeof(S1024), Alo.size(), fi) == Alo.size());
    r_ok = r_ok && (std::fread(Ahi.data(), sizeof(S1024), Ahi.size(), fi) == Ahi.size());
    r_ok = r_ok && (std::fread(Blo.data(), sizeof(S1024), Blo.size(), fi) == Blo.size());
    r_ok = r_ok && (std::fread(Bhi.data(), sizeof(S1024), Bhi.size(), fi) == Bhi.size());
    r_ok = r_ok && (std::fread(cdims.data(), sizeof(uint32_t), cdims.size(), fi) == cdims.size());
    r_ok = r_ok && (std::fread(mods.data(), sizeof(uint32_t), mods.size(), fi) == mods.size());
    std::fclose(fi);
    if (!r_ok) return 4;

    std::vector<S2CycloOut> cyc_out(S2_NUM_CHARS);
    for (uint32_t c = 0u; c < S2_NUM_CHARS; ++c) {
        int64_t phi[S2_POLY_CAP], sa[S2_POLY_CAP], sb[S2_POLY_CAP], sc[S2_POLY_CAP];
        s2_eval_one_char(specs[c], cyc_out[c], phi, sa, sb, sc);
    }

    std::vector<S2RBlkOut> rblk_out(S2_N_RBLK);
    std::vector<S2HermOut> herm_out(S2_N_HERM);
    std::vector<std::thread> workers;
    for (uint32_t m = 0u; m < S2_N_RBLK; ++m) {
        workers.emplace_back([&, m]() {
            cpu_rblk_one(
                cdims[m], mods[m],
                Alo.data() + (size_t)m * S2_CELEM,
                Ahi.data() + (size_t)m * S2_CELEM,
                Blo.data() + (size_t)m * S2_CELEM,
                Bhi.data() + (size_t)m * S2_CELEM,
                rblk_out[m]
            );
        });
    }
    for (uint32_t m = 0u; m < S2_N_HERM; ++m) {
        workers.emplace_back([&, m]() {
            cpu_herm_ldls_one(
                cdims[m], mods[m],
                Alo.data() + (size_t)m * S2_CELEM,
                Ahi.data() + (size_t)m * S2_CELEM,
                Blo.data() + (size_t)m * S2_CELEM,
                Bhi.data() + (size_t)m * S2_CELEM,
                herm_out[m]
            );
        });
    }
    for (auto& th : workers) th.join();

    FILE* fo = std::fopen(argv[2], "wb");
    if (!fo) return 5;
    std::fwrite(cyc_out.data(), sizeof(S2CycloOut), cyc_out.size(), fo);
    std::fwrite(rblk_out.data(), sizeof(S2RBlkOut), rblk_out.size(), fo);
    std::fwrite(herm_out.data(), sizeof(S2HermOut), herm_out.size(), fo);
    std::fclose(fo);
    return 0;
}
#endif
