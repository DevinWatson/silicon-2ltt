// Pure-Silicon Mathematical "Big Bang" -- Summit 5 Kernel Suite
// (`kernels/summit5_complex_hermitian_gershgorin256.hip`):
//   Kernel A  `k_s5_cyclotomic_gauss`: exact cyclotomic-ring (`Z[X]/(Phi_L(X))`) Gauss-sum norm
//             `tau(chi) conj(tau(chi)) == q`, primitivity shift law, orthogonality and Ramanujan sums for the
//             8 primitive non-real Dirichlet characters used below (one per modulus q in {5,7,9,11,13,16,17,19}).
//   Kernel B  `k_s5_complex_hermitian_gershgorin`: freestanding 1024-bit `S1024` (`2^-384`) assembly of the
//             COMPLEX HERMITIAN Barner-Weil interval boxes `H_chi = A_chi + i B_chi` from exact lag intervals
//             (`A^T == A`, `B^T == -B`, `B_ii == 0`, `A_lo <= A_hi`, `B_lo <= B_hi` all re-checked on device),
//             Gershgorin box radii `E_re = ceil((A_hi-A_lo)/2)`, `E_im = ceil((B_hi-B_lo)/2)`,
//             `rho_i = sum_j (E_re_ij + E_im_ij)`, shifted Hermitian center `H_cert = (A_mid - diag rho) + i B_mid`,
//             approximate point complex `LDL*` of `H_cert - 2^-192 I` (factors `2^-256`, real pivots `2^-384`),
//             and the EXACT signed 2048-bit residual `R = (H_cert << 512) - sum_k d_k lh_k lh_k^*` (scale `2^-896`)
//             with the per-row Gershgorin margin `Re R_ii - sum_{j != i} (|Re R_ij| + |Im R_ij|) > 0`.
//             `pd_cert` folds EVERY on-device safety flag (residual rows, sticky overflow, symmetry, box order,
//             `Im R_ii == 0`) into one bit.  The factorisation rounding is NOT trusted; only the exact residual is.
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

// ===========================================================================
// Exact cyclotomic Gauss-sum / primitivity / Ramanujan checks (8 characters)
// ===========================================================================
static constexpr uint32_t S5_NUM_CHARS = 8u;
static constexpr uint32_t S5_MAX_Q     = 20u;
static constexpr uint32_t S5_MAX_L     = 342u;
static constexpr uint32_t S5_POLY_CAP  = 384u;

struct S5CharSpec {
    uint16_t q;
    uint16_t order_m;
    uint16_t lcm_L;
    uint16_t phi_L;
    uint16_t parity_a;       // 0 for even (`\chi(-1)=+1`), 1 for odd (`\chi(-1)=-1`)
    uint16_t pad0;
    uint16_t exp_m[S5_MAX_Q]; // `0xFFFF` if `gcd(a, q) > 1`, else `e in 0..m-1` (`\chi(a) = \zeta_m^e`)
};
static_assert(sizeof(S5CharSpec) == 52, "S5CharSpec must be 52 bytes");

struct S5CycloOut {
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
static_assert(sizeof(S5CycloOut) == 48, "S5CycloOut must be 48 bytes");

struct ParamsS5Cyclo {
    const S5CharSpec* specs;
    S5CycloOut*       out;
};

DEV uint32_t s5c_gcd(uint32_t a, uint32_t b) {
    while (b != 0u) {
        uint32_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

DEV int32_t s5c_mobius_and_phi(uint32_t n, uint32_t& phi_out) {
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
DEV bool s5c_build_cyclotomic_poly(uint32_t N, int64_t* poly, uint32_t& deg_out, int64_t* scratch_a, int64_t* scratch_q) {
    if (N == 0u || N > S5_MAX_L) return false;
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

    for (uint32_t i = 0u; i < S5_POLY_CAP; ++i) poly[i] = 0LL;
    poly[0] = -1LL;
    poly[1] = 1LL;
    uint32_t deg = 1u;

    for (uint32_t pi = 0u; pi < n_primes; ++pi) {
        uint32_t p = primes[pi];
        uint32_t num_deg = deg * p;
        if (num_deg >= S5_POLY_CAP) return false;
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
        if (final_deg >= S5_POLY_CAP) return false;
        for (uint32_t i = 0u; i <= final_deg; ++i) scratch_a[i] = 0LL;
        for (uint32_t i = 0u; i <= deg; ++i) scratch_a[i * scale] = poly[i];
        for (uint32_t i = 0u; i <= final_deg; ++i) poly[i] = scratch_a[i];
        deg = final_deg;
    }
    deg_out = deg;
    return true;
}

// In-place reduction of `p[0..p_deg]` modulo monic `phi[0..phi_deg]` (`phi[phi_deg] == 1`)!
DEV void s5c_mod_monic_poly(int64_t* p, uint32_t p_deg, const int64_t* phi, uint32_t phi_deg) {
    for (int k = (int)p_deg; k >= (int)phi_deg; --k) {
        int64_t lead = p[k];
        if (lead != 0LL) {
            for (uint32_t j = 0u; j <= phi_deg; ++j) {
                p[k - (int)phi_deg + (int)j] -= lead * phi[j];
            }
        }
    }
}

DEV void s5c_eval_one_char(
    const S5CharSpec& sp,
    S5CycloOut& res,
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
    bool built = s5c_build_cyclotomic_poly(L, phi, phi_deg, sc_a, sc_b);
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
    s5c_mod_monic_poly(sc_a, L - 1u, phi, phi_deg);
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
    s5c_mod_monic_poly(sc_b, L - 1u, phi, phi_deg);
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
        s5c_mod_monic_poly(sc_b, L - 1u, phi, phi_deg);
        for (uint32_t i = 0u; i < phi_deg; ++i) if (sc_b[i] != 0LL) shift_ok = false;
    }

    // 5. Ramanujan sums `c_q(n) = \sum_{(a,q)=1} \zeta_q^{a n} == \mu(q/g) * \phi(q) / \phi(q/g)` in `\Z[\zeta_q]`!
    uint32_t phi_q_deg = 0u;
    bool built_q = s5c_build_cyclotomic_poly(q, sc_c, phi_q_deg, sc_a, sc_b);
    uint32_t phi_q_val = 0u;
    (void)s5c_mobius_and_phi(q, phi_q_val);
    bool ram_ok = built_q && (phi_q_deg == phi_q_val);
    for (uint32_t n = 1u; n <= q; ++n) {
        for (uint32_t i = 0u; i < q; ++i) sc_a[i] = 0LL;
        for (uint32_t a = 1u; a < q; ++a) {
            if (s5c_gcd(a, q) == 1u) {
                sc_a[(a * n) % q] += 1LL;
            }
        }
        s5c_mod_monic_poly(sc_a, q - 1u, sc_c, phi_q_deg);
        uint32_t g = s5c_gcd(q, n);
        uint32_t d = q / g;
        uint32_t phi_d = 0u;
        int32_t mu_d = s5c_mobius_and_phi(d, phi_d);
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

// ===========================================================================
// Summit 5 constants / layouts
// ===========================================================================
static constexpr uint32_t S5_MAX_DIM    = 128u;
static constexpr uint32_t S5_MAT_ELEM   = S5_MAX_DIM * S5_MAX_DIM; // 16,384
static constexpr uint32_t S5_LAG_STRIDE = 136u;

struct S5JobOut {
    S1024    piv[S5_MAX_DIM];        // real pivots d_k of the approximate point complex LDL* (2^-384)
    S1024    rho[S5_MAX_DIM];        // Gershgorin box-radius row sums rho_i = sum_j (E_re_ij + E_im_ij)
    S1024    min_piv;
    S1024    rho_max;
    S1024    max_width_re;           // max (A_hi - A_lo)
    S1024    max_width_im;           // max (B_hi - B_lo)
    S1024    max_abs_b_mid;          // max |B_mid| (the skew part is genuinely nonzero)
    S1024    shift;                  // diagonal shift handed to the point factorisation
    U2048    min_margin;             // min over rows of the exact residual Gershgorin margin (scale 2^-896)
    int32_t  margin_bits[S5_MAX_DIM];// sign * bit-length of every row margin
    uint32_t dim;
    uint32_t sym_err;                // A^T != A, B^T != -B, or B_ii != 0 (entry counts)
    uint32_t box_err;                // entries with A_hi < A_lo or B_hi < B_lo
    uint32_t imdiag_err;             // rows with Im R_ii != 0
    uint32_t b_nonzero;              // entries with B_mid != 0
    uint32_t pd_point;               // 1 iff all point pivots > 0
    uint32_t pd_cert;                // 1 iff (fails == 0 && ovf == 0 && sym_err == 0 && box_err == 0 && imdiag_err == 0 && pd_point)
    uint32_t ovf;                    // sticky overflow flags (must be 0)
    uint32_t res_fail_rows;          // rows with residual margin <= 0
    uint32_t pad[3];
};
static_assert(sizeof(S5JobOut) == 128u * (2u * S5_MAX_DIM + 6u) + 256u + 4u * S5_MAX_DIM + 48u, "S5JobOut layout");

struct ParamsS5 {
    const S1024*    alo_lag;    // n_jobs * S5_LAG_STRIDE : A_lo[d], d = |j - k|
    const S1024*    ahi_lag;
    const S1024*    blo_lag;    // B_pos lags: B_{j,k} for d = j - k > 0
    const S1024*    bhi_lag;
    const uint32_t* dims;
    S1024*          alo;        // n_jobs * S5_MAT_ELEM workspaces
    S1024*          ahi;
    S1024*          blo;
    S1024*          bhi;
    S1024*          cre;        // H_cert (real part) -- kept for the exact residual
    S1024*          cim;        // H_cert (imaginary part)
    S1024*          fre;        // factorisation workspace (real part -> u factors)
    S1024*          fim;        // factorisation workspace (imaginary part -> v factors)
    const S1024*    shifts;     // n_jobs diagonal shifts
    U2048*          marg;       // n_jobs * S5_MAX_DIM row-margin workspace
    S5JobOut*       out;
    uint32_t        n_jobs;
    uint32_t        pad;
};

// box entry (i, j) from the lag tables
DEV void s5_fill_entry(
    const S1024* al, const S1024* ah, const S1024* bl, const S1024* bh,
    uint32_t i, uint32_t j, S1024& alo, S1024& ahi, S1024& blo, S1024& bhi, uint32_t& ov
) {
    uint32_t d = (i >= j) ? (i - j) : (j - i);
    alo = al[d];
    ahi = ah[d];
    if (i == j) {
        blo = s1024_zero();
        bhi = s1024_zero();
    } else if (i > j) {
        blo = bl[d];
        bhi = bh[d];
    } else {
        blo = s1024_neg(bh[d], ov);
        bhi = s1024_neg(bl[d], ov);
    }
}

// midpoint / radius of a real interval [lo, hi] with hi >= lo : mid = lo + floor(w/2), E = ceil(w/2)
DEV void s5_mid_rad(const S1024& lo, const S1024& hi, S1024& mid, S1024& rad, uint32_t& ov) {
    S1024 w = s1024_sub(hi, lo, ov);
    rad = s1024_sar1(s1024_add(w, s1024_one_ulp(), ov));
    mid = s1024_add(lo, s1024_sar1(w), ov);
}

// One row of the shifted Hermitian center:  C = (A_mid - diag(rho)) + i B_mid  (B_mid skew by construction: the
// strict upper triangle is the negated mirror of the strict lower triangle).
DEV S1024 s5_center_row(
    const S1024* ALo, const S1024* AHi, const S1024* BLo, const S1024* BHi,
    S1024* CRe, S1024* CIm, uint32_t dim, uint32_t i, uint32_t& ov
) {
    S1024 rho = s1024_zero();
    for (uint32_t j = 0u; j < dim; ++j) {
        S1024 amid, ere, bmid, eim, tmp;
        s5_mid_rad(ALo[i * S5_MAX_DIM + j], AHi[i * S5_MAX_DIM + j], amid, ere, ov);
        s5_mid_rad(BLo[i * S5_MAX_DIM + j], BHi[i * S5_MAX_DIM + j], tmp, eim, ov);
        if (j < i) {
            bmid = tmp;
        } else if (j > i) {
            S1024 lm, lr;
            s5_mid_rad(BLo[j * S5_MAX_DIM + i], BHi[j * S5_MAX_DIM + i], lm, lr, ov);
            bmid = s1024_neg(lm, ov);
        } else {
            bmid = s1024_zero();
        }
        rho = s1024_add(rho, s1024_add(ere, eim, ov), ov);
        CRe[i * S5_MAX_DIM + j] = amid;
        CIm[i * S5_MAX_DIM + j] = bmid;
    }
    CRe[i * S5_MAX_DIM + i] = s1024_sub(CRe[i * S5_MAX_DIM + i], rho, ov);
    return rho;
}

// Exact 2048-bit complex Gershgorin margin of row i of
//    R = (H_cert << 512) - sum_k d_k lh_k lh_k^*          (scale 2^-896),
// lh = floor(l / 2^128) (unit diagonal 2^256), l = (u + i v) from the approximate point LDL*.
//    Re P_ij = sum_k d_k (u_ik u_jk + v_ik v_jk),   Im P_ij = sum_k d_k (v_ik u_jk - u_ik v_jk).
//    margin_i = Re R_ii - sum_{j != i} (|Re R_ij| + |Im R_ij|);  Im R_ii must be 0 (counted in `imdiag_bad`).
DEV U2048 s5_residual_row(
    const S1024* CRe, const S1024* CIm, const S1024* Fre, const S1024* Fim, const S1024* dvec,
    uint32_t dim, uint32_t i, uint32_t& ov, uint32_t& imdiag_bad
) {
    S1024 unit = s1024_zero();
    unit.w[4] = 1ULL; // 2^256
    U2048 rii = u2048_zero();
    U2048 sum_abs = u2048_zero();
    for (uint32_t j = 0u; j < dim; ++j) {
        uint32_t kmax = (i < j) ? i : j;
        U2048 accr = u2048_zero();
        U2048 acci = u2048_zero();
        for (uint32_t k = 0u; k <= kmax; ++k) {
            S1024 uik = (k == i) ? unit : s1024_sar128(Fre[i * S5_MAX_DIM + k]);
            S1024 vik = (k == i) ? s1024_zero() : s1024_sar128(Fim[i * S5_MAX_DIM + k]);
            S1024 ujk = (k == j) ? unit : s1024_sar128(Fre[j * S5_MAX_DIM + k]);
            S1024 vjk = (k == j) ? s1024_zero() : s1024_sar128(Fim[j * S5_MAX_DIM + k]);
            S1024 zu = s1024_mul_exact_fit(uik, dvec[k], ov);
            S1024 zv = s1024_mul_exact_fit(vik, dvec[k], ov);
            U2048 w1, w2, w3, w4;
            s1024_mul_s2048(zu, ujk, w1, ov);
            s1024_mul_s2048(zv, vjk, w2, ov);
            s1024_mul_s2048(zv, ujk, w3, ov);
            s1024_mul_s2048(zu, vjk, w4, ov);
            accr = u2048_add(accr, u2048_add(w1, w2, ov), ov);
            acci = u2048_add(acci, u2048_sub(w3, w4, ov), ov);
        }
        U2048 rr = u2048_sub(u2048_from_s1024_shl512(CRe[i * S5_MAX_DIM + j]), accr, ov);
        U2048 ri = u2048_sub(u2048_from_s1024_shl512(CIm[i * S5_MAX_DIM + j]), acci, ov);
        if (j == i) {
            rii = rr;
            if (!u2048_is_zero(ri)) ++imdiag_bad;
        } else {
            sum_abs = u2048_add(sum_abs, u2048_add(u2048_abs(rr), u2048_abs(ri), ov), ov);
        }
    }
    return u2048_sub(rii, sum_abs, ov);
}

// column division for the point factorisation: (u, v)_{i,k} = floor((re, im)_{i,k} 2^384 / d_k)
DEV void s5_col_div(S1024* Fre, S1024* Fim, uint32_t i, uint32_t k, const S1024& d, uint32_t& ov) {
    Fre[i * S5_MAX_DIM + k] = s1024_shl384_div_floor(Fre[i * S5_MAX_DIM + k], d, ov);
    Fim[i * S5_MAX_DIM + k] = s1024_shl384_div_floor(Fim[i * S5_MAX_DIM + k], d, ov);
}

// trailing update  F_ij -= d_k (l_ik l_jk^*)  for i >= j > k  (floor roundings; NOT trusted, the residual is exact)
DEV void s5_pair_update(S1024* Fre, S1024* Fim, uint32_t i, uint32_t j, uint32_t k, const S1024& d, uint32_t& ov) {
    S1024 ui = Fre[i * S5_MAX_DIM + k], vi = Fim[i * S5_MAX_DIM + k];
    S1024 uj = Fre[j * S5_MAX_DIM + k], vj = Fim[j * S5_MAX_DIM + k];
    S1024 uu = s1024_mul_shr384_floor(ui, uj, ov);
    S1024 vv = s1024_mul_shr384_floor(vi, vj, ov);
    S1024 vu = s1024_mul_shr384_floor(vi, uj, ov);
    S1024 uv = s1024_mul_shr384_floor(ui, vj, ov);
    S1024 t1 = s1024_add(uu, vv, ov);
    S1024 t2 = s1024_sub(vu, uv, ov);
    S1024 r1 = s1024_mul_shr384_floor(t1, d, ov);
    Fre[i * S5_MAX_DIM + j] = s1024_sub(Fre[i * S5_MAX_DIM + j], r1, ov);
    if (i != j) {
        S1024 r2 = s1024_mul_shr384_floor(t2, d, ov);
        Fim[i * S5_MAX_DIM + j] = s1024_sub(Fim[i * S5_MAX_DIM + j], r2, ov);
    }
}

#if !defined(BB_HOST_MAIN)

// Cooperative workgroup point complex LDL* (all 256 threads call uniformly)
DEV void s5_point_ldls_wg(
    S1024* Fre, S1024* Fim, uint32_t dim, uint32_t tid,
    S1024* piv_out, S1024* min_out, uint32_t* pd_out, uint32_t& ov,
    S1024* sh_d, uint32_t* sh_ok
) {
    if (tid == 0u) {
        for (uint32_t k = 0u; k < S5_MAX_DIM; ++k) piv_out[k] = s1024_zero();
        *min_out = s1024_zero();
        *sh_ok = 1u;
    }
    BB_SYNC();
    for (uint32_t k = 0u; k < dim; ++k) {
        if (tid == 0u) {
            S1024 d0 = Fre[k * S5_MAX_DIM + k];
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
        if (i_col < dim) s5_col_div(Fre, Fim, i_col, k, *sh_d, ov);
        BB_SYNC();
        uint32_t rem = dim - 1u - k;
        uint32_t n_pairs = (rem * (rem + 1u)) >> 1;
        for (uint32_t pidx = tid; pidx < n_pairs; pidx += 256u) {
            uint32_t r = 0u;
            while (((r + 1u) * (r + 2u)) <= (pidx << 1)) ++r;
            uint32_t c = pidx - ((r * (r + 1u)) >> 1);
            s5_pair_update(Fre, Fim, k + 1u + r, k + 1u + c, k, *sh_d, ov);
        }
        BB_SYNC();
    }
    if (tid == 0u) *pd_out = *sh_ok;
    BB_SYNC();
}

KERNEL void k_s5_complex_hermitian_gershgorin(ParamsS5 p) {
    uint32_t job = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    uint32_t tid = (uint32_t)__builtin_amdgcn_workitem_id_x();
    if (job >= p.n_jobs) return;

    __shared__ S1024    sh_d;
    __shared__ uint32_t sh_ok;
    __shared__ uint32_t sh_flags[256];
    __shared__ uint32_t sh_sym[256];
    __shared__ uint32_t sh_box[256];
    __shared__ uint32_t sh_imd[256];

    uint32_t ov = 0u;
    uint32_t dim = p.dims[job];
    const S1024* al = p.alo_lag + (uint64_t)job * S5_LAG_STRIDE;
    const S1024* ah = p.ahi_lag + (uint64_t)job * S5_LAG_STRIDE;
    const S1024* bl = p.blo_lag + (uint64_t)job * S5_LAG_STRIDE;
    const S1024* bh = p.bhi_lag + (uint64_t)job * S5_LAG_STRIDE;
    S1024* ALo = p.alo + (uint64_t)job * S5_MAT_ELEM;
    S1024* AHi = p.ahi + (uint64_t)job * S5_MAT_ELEM;
    S1024* BLo = p.blo + (uint64_t)job * S5_MAT_ELEM;
    S1024* BHi = p.bhi + (uint64_t)job * S5_MAT_ELEM;
    S1024* CRe = p.cre + (uint64_t)job * S5_MAT_ELEM;
    S1024* CIm = p.cim + (uint64_t)job * S5_MAT_ELEM;
    S1024* FRe = p.fre + (uint64_t)job * S5_MAT_ELEM;
    S1024* FIm = p.fim + (uint64_t)job * S5_MAT_ELEM;
    S5JobOut* out = p.out + job;

    if (tid == 0u) {
        out->min_piv = s1024_zero();
        out->rho_max = s1024_zero();
        out->max_width_re = s1024_zero();
        out->max_width_im = s1024_zero();
        out->max_abs_b_mid = s1024_zero();
        out->shift = p.shifts[job];
        out->min_margin = u2048_zero();
        for (uint32_t k = 0u; k < S5_MAX_DIM; ++k) { out->margin_bits[k] = 0; out->rho[k] = s1024_zero(); }
        out->dim = dim;
        out->sym_err = 0u; out->box_err = 0u; out->imdiag_err = 0u; out->b_nonzero = 0u;
        out->pd_cert = 0u; out->pd_point = 0u; out->res_fail_rows = 0u;
        for (uint32_t z = 0u; z < 3u; ++z) out->pad[z] = 0u;
    }

    // Phase 1: dense Hermitian interval box from the lag tables (both triangles)
    for (uint32_t idx = tid; idx < dim * dim; idx += 256u) {
        uint32_t i = idx / dim, j = idx - i * dim;
        S1024 a0, a1, b0, b1;
        s5_fill_entry(al, ah, bl, bh, i, j, a0, a1, b0, b1, ov);
        ALo[i * S5_MAX_DIM + j] = a0;
        AHi[i * S5_MAX_DIM + j] = a1;
        BLo[i * S5_MAX_DIM + j] = b0;
        BHi[i * S5_MAX_DIM + j] = b1;
    }
    BB_SYNC();

    // Phase 2: explicit  A_lo <= A_hi, B_lo <= B_hi,  A^T == A,  B^T == -B  (incl. B_ii == [0, 0])
    uint32_t my_sym = 0u, my_box = 0u;
    for (uint32_t idx = tid; idx < dim * dim; idx += 256u) {
        uint32_t i = idx / dim, j = idx - i * dim;
        uint32_t ij = i * S5_MAX_DIM + j, ji = j * S5_MAX_DIM + i;
        if (s1024_cmp(AHi[ij], ALo[ij]) < 0 || s1024_cmp(BHi[ij], BLo[ij]) < 0) ++my_box;
        uint32_t bad = 0u;
        if (!s1024_eq(ALo[ij], ALo[ji]) || !s1024_eq(AHi[ij], AHi[ji])) bad = 1u;
        uint32_t ovl = 0u;
        S1024 nbh = s1024_neg(BHi[ji], ovl), nbl = s1024_neg(BLo[ji], ovl);
        ov |= ovl;
        if (!s1024_eq(BLo[ij], nbh) || !s1024_eq(BHi[ij], nbl)) bad = 1u;
        if (i == j && (!s1024_is_zero(BLo[ij]) || !s1024_is_zero(BHi[ij]))) bad = 1u;
        my_sym += bad;
    }
    sh_sym[tid] = my_sym;
    sh_box[tid] = my_box;
    BB_SYNC();

    // Phase 3: Gershgorin box radii, shifted Hermitian center, factorisation workspace
    if (tid < dim) {
        uint32_t i = tid;
        S1024 rho = s5_center_row(ALo, AHi, BLo, BHi, CRe, CIm, dim, i, ov);
        out->rho[i] = rho;
        for (uint32_t j = 0u; j < dim; ++j) {
            FRe[i * S5_MAX_DIM + j] = CRe[i * S5_MAX_DIM + j];
            FIm[i * S5_MAX_DIM + j] = CIm[i * S5_MAX_DIM + j];
        }
        FRe[i * S5_MAX_DIM + i] = s1024_sub(CRe[i * S5_MAX_DIM + i], p.shifts[job], ov);
    }
    BB_SYNC();
    if (tid == 0u) {
        uint32_t ts = 0u, tb = 0u;
        for (uint32_t t = 0u; t < 256u; ++t) { ts += sh_sym[t]; tb += sh_box[t]; }
        out->sym_err = ts;
        out->box_err = tb;
        S1024 rmax = s1024_zero();
        for (uint32_t i = 0u; i < dim; ++i) if (s1024_cmp(out->rho[i], rmax) > 0) rmax = out->rho[i];
        out->rho_max = rmax;
        S1024 mwr = s1024_zero(), mwi = s1024_zero(), mab = s1024_zero();
        uint32_t bnz = 0u;
        for (uint32_t i = 0u; i < dim; ++i) {
            for (uint32_t j = 0u; j < dim; ++j) {
                S1024 wr = s1024_sub(AHi[i * S5_MAX_DIM + j], ALo[i * S5_MAX_DIM + j], ov);
                S1024 wi = s1024_sub(BHi[i * S5_MAX_DIM + j], BLo[i * S5_MAX_DIM + j], ov);
                if (s1024_cmp(wr, mwr) > 0) mwr = wr;
                if (s1024_cmp(wi, mwi) > 0) mwi = wi;
                S1024 bm = CIm[i * S5_MAX_DIM + j];
                if (!s1024_is_zero(bm)) ++bnz;
                S1024 ab = s1024_abs_u(bm, ov);
                if (s1024_cmp(ab, mab) > 0) mab = ab;
            }
        }
        out->max_width_re = mwr;
        out->max_width_im = mwi;
        out->max_abs_b_mid = mab;
        out->b_nonzero = bnz;
    }
    BB_SYNC();

    // Phase 4: approximate point complex LDL* of H_cert - diag(shift), then the EXACT residual certificate
    s5_point_ldls_wg(FRe, FIm, dim, tid, out->piv, &out->min_piv, &out->pd_point, ov, &sh_d, &sh_ok);
    uint32_t my_imd = 0u;
    if (out->pd_point != 0u) {
        if (tid < dim) {
            U2048 m = s5_residual_row(CRe, CIm, FRe, FIm, out->piv, dim, tid, ov, my_imd);
            p.marg[(uint64_t)job * S5_MAX_DIM + tid] = m;
            uint32_t bl_ = u2048_bitlen(u2048_abs(m));
            out->margin_bits[tid] = u2048_is_neg(m) ? -(int32_t)bl_ : (int32_t)bl_;
        }
    }
    sh_imd[tid] = my_imd;
    sh_flags[tid] = ov;
    BB_SYNC();
    if (tid == 0u) {
        uint32_t f = 0u, imd = 0u;
        for (uint32_t t = 0u; t < 256u; ++t) { f |= sh_flags[t]; imd += sh_imd[t]; }
        out->ovf = f;
        out->imdiag_err = imd;
        uint32_t fails = 0u;
        if (out->pd_point != 0u) {
            U2048 mn = p.marg[(uint64_t)job * S5_MAX_DIM];
            for (uint32_t i = 0u; i < dim; ++i) {
                U2048 m = p.marg[(uint64_t)job * S5_MAX_DIM + i];
                if (u2048_cmp(m, mn) < 0) mn = m;
                if (u2048_is_neg(m) || u2048_is_zero(m)) ++fails;
            }
            out->min_margin = mn;
        } else {
            fails = dim;
        }
        out->res_fail_rows = fails;
        out->pd_cert = (fails == 0u && out->ovf == 0u && out->sym_err == 0u && out->box_err == 0u && out->imdiag_err == 0u && out->pd_point != 0u) ? 1u : 0u;
    }
}

KERNEL void k_s5_cyclotomic_gauss(ParamsS5Cyclo p) {
    uint32_t c_idx = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    uint32_t tid   = (uint32_t)__builtin_amdgcn_workitem_id_x();
    if (c_idx >= S5_NUM_CHARS) return;

    __shared__ int64_t sh_phi[S5_POLY_CAP];
    __shared__ int64_t sh_a[S5_POLY_CAP];
    __shared__ int64_t sh_b[S5_POLY_CAP];
    __shared__ int64_t sh_c[S5_POLY_CAP];

    if (tid == 0u) {
        S5CycloOut res;
        s5c_eval_one_char(p.specs[c_idx], res, sh_phi, sh_a, sh_b, sh_c);
        p.out[c_idx] = res;
    }
}
#endif

#if defined(BB_HOST_MAIN)
// ---------------------------------------------------------------------------
// CPU twin (single thread, same helper functions, same integer semantics)
// ---------------------------------------------------------------------------
static void s5_job_host(const ParamsS5& p, uint32_t job, uint32_t slot) {
    uint32_t ov = 0u;
    uint32_t dim = p.dims[job];
    const S1024* al = p.alo_lag + (uint64_t)job * S5_LAG_STRIDE;
    const S1024* ah = p.ahi_lag + (uint64_t)job * S5_LAG_STRIDE;
    const S1024* bl = p.blo_lag + (uint64_t)job * S5_LAG_STRIDE;
    const S1024* bh = p.bhi_lag + (uint64_t)job * S5_LAG_STRIDE;
    S1024* ALo = p.alo + (uint64_t)slot * S5_MAT_ELEM;
    S1024* AHi = p.ahi + (uint64_t)slot * S5_MAT_ELEM;
    S1024* BLo = p.blo + (uint64_t)slot * S5_MAT_ELEM;
    S1024* BHi = p.bhi + (uint64_t)slot * S5_MAT_ELEM;
    S1024* CRe = p.cre + (uint64_t)slot * S5_MAT_ELEM;
    S1024* CIm = p.cim + (uint64_t)slot * S5_MAT_ELEM;
    S1024* FRe = p.fre + (uint64_t)slot * S5_MAT_ELEM;
    S1024* FIm = p.fim + (uint64_t)slot * S5_MAT_ELEM;
    S5JobOut* out = p.out + job;

    out->min_piv = s1024_zero();
    out->rho_max = s1024_zero();
    out->max_width_re = s1024_zero();
    out->max_width_im = s1024_zero();
    out->max_abs_b_mid = s1024_zero();
    out->shift = p.shifts[job];
    out->min_margin = u2048_zero();
    for (uint32_t k = 0u; k < S5_MAX_DIM; ++k) { out->margin_bits[k] = 0; out->rho[k] = s1024_zero(); out->piv[k] = s1024_zero(); }
    out->dim = dim;
    out->sym_err = 0u; out->box_err = 0u; out->imdiag_err = 0u; out->b_nonzero = 0u;
    out->pd_cert = 0u; out->pd_point = 0u; out->res_fail_rows = 0u;
    for (uint32_t z = 0u; z < 3u; ++z) out->pad[z] = 0u;

    for (uint32_t i = 0u; i < dim; ++i)
        for (uint32_t j = 0u; j < dim; ++j) {
            S1024 a0, a1, b0, b1;
            s5_fill_entry(al, ah, bl, bh, i, j, a0, a1, b0, b1, ov);
            ALo[i * S5_MAX_DIM + j] = a0; AHi[i * S5_MAX_DIM + j] = a1;
            BLo[i * S5_MAX_DIM + j] = b0; BHi[i * S5_MAX_DIM + j] = b1;
        }
    uint32_t sym = 0u, box = 0u;
    for (uint32_t i = 0u; i < dim; ++i)
        for (uint32_t j = 0u; j < dim; ++j) {
            uint32_t ij = i * S5_MAX_DIM + j, ji = j * S5_MAX_DIM + i;
            if (s1024_cmp(AHi[ij], ALo[ij]) < 0 || s1024_cmp(BHi[ij], BLo[ij]) < 0) ++box;
            uint32_t bad = 0u;
            if (!s1024_eq(ALo[ij], ALo[ji]) || !s1024_eq(AHi[ij], AHi[ji])) bad = 1u;
            uint32_t ovl = 0u;
            S1024 nbh = s1024_neg(BHi[ji], ovl), nbl = s1024_neg(BLo[ji], ovl);
            ov |= ovl;
            if (!s1024_eq(BLo[ij], nbh) || !s1024_eq(BHi[ij], nbl)) bad = 1u;
            if (i == j && (!s1024_is_zero(BLo[ij]) || !s1024_is_zero(BHi[ij]))) bad = 1u;
            sym += bad;
        }
    for (uint32_t i = 0u; i < dim; ++i) {
        S1024 rho = s5_center_row(ALo, AHi, BLo, BHi, CRe, CIm, dim, i, ov);
        out->rho[i] = rho;
        for (uint32_t j = 0u; j < dim; ++j) {
            FRe[i * S5_MAX_DIM + j] = CRe[i * S5_MAX_DIM + j];
            FIm[i * S5_MAX_DIM + j] = CIm[i * S5_MAX_DIM + j];
        }
        FRe[i * S5_MAX_DIM + i] = s1024_sub(CRe[i * S5_MAX_DIM + i], p.shifts[job], ov);
    }
    out->sym_err = sym;
    out->box_err = box;
    {
        S1024 rmax = s1024_zero();
        for (uint32_t i = 0u; i < dim; ++i) if (s1024_cmp(out->rho[i], rmax) > 0) rmax = out->rho[i];
        out->rho_max = rmax;
        S1024 mwr = s1024_zero(), mwi = s1024_zero(), mab = s1024_zero();
        uint32_t bnz = 0u;
        for (uint32_t i = 0u; i < dim; ++i)
            for (uint32_t j = 0u; j < dim; ++j) {
                S1024 wr = s1024_sub(AHi[i * S5_MAX_DIM + j], ALo[i * S5_MAX_DIM + j], ov);
                S1024 wi = s1024_sub(BHi[i * S5_MAX_DIM + j], BLo[i * S5_MAX_DIM + j], ov);
                if (s1024_cmp(wr, mwr) > 0) mwr = wr;
                if (s1024_cmp(wi, mwi) > 0) mwi = wi;
                S1024 bm = CIm[i * S5_MAX_DIM + j];
                if (!s1024_is_zero(bm)) ++bnz;
                S1024 ab = s1024_abs_u(bm, ov);
                if (s1024_cmp(ab, mab) > 0) mab = ab;
            }
        out->max_width_re = mwr;
        out->max_width_im = mwi;
        out->max_abs_b_mid = mab;
        out->b_nonzero = bnz;
    }
    // point complex LDL*
    uint32_t ok = 1u;
    for (uint32_t k = 0u; k < dim; ++k) {
        S1024 d0 = FRe[k * S5_MAX_DIM + k];
        if (!s1024_is_pos(d0)) { ok = 0u; break; }
        out->piv[k] = d0;
        if (k == 0u || s1024_cmp(d0, out->min_piv) < 0) out->min_piv = d0;
        for (uint32_t i = k + 1u; i < dim; ++i) s5_col_div(FRe, FIm, i, k, d0, ov);
        for (uint32_t i = k + 1u; i < dim; ++i)
            for (uint32_t j = k + 1u; j <= i; ++j) s5_pair_update(FRe, FIm, i, j, k, d0, ov);
    }
    out->pd_point = ok;
    uint32_t imd = 0u, fails = 0u;
    if (ok != 0u) {
        U2048 mn = u2048_zero();
        for (uint32_t i = 0u; i < dim; ++i) {
            U2048 m = s5_residual_row(CRe, CIm, FRe, FIm, out->piv, dim, i, ov, imd);
            uint32_t bl_ = u2048_bitlen(u2048_abs(m));
            out->margin_bits[i] = u2048_is_neg(m) ? -(int32_t)bl_ : (int32_t)bl_;
            if (i == 0u || u2048_cmp(m, mn) < 0) mn = m;
            if (u2048_is_neg(m) || u2048_is_zero(m)) ++fails;
        }
        out->min_margin = mn;
    } else {
        fails = dim;
    }
    out->ovf = ov;
    out->imdiag_err = imd;
    out->res_fail_rows = fails;
    out->pd_cert = (fails == 0u && ov == 0u && out->sym_err == 0u && out->box_err == 0u && imd == 0u && ok != 0u) ? 1u : 0u;
}

static std::vector<uint8_t> s5_read_file(const char* path) {
    std::vector<uint8_t> buf;
    FILE* f = std::fopen(path, "rb");
    if (!f) { std::fprintf(stderr, "cannot open %s\n", path); std::exit(2); }
    std::fseek(f, 0, SEEK_END);
    long n = std::ftell(f);
    std::fseek(f, 0, SEEK_SET);
    buf.resize((size_t)n);
    if (n > 0 && std::fread(buf.data(), 1, (size_t)n, f) != (size_t)n) { std::fprintf(stderr, "short read %s\n", path); std::exit(2); }
    std::fclose(f);
    return buf;
}
static void s5_write_file(const char* path, const void* data, size_t n) {
    FILE* f = std::fopen(path, "wb");
    if (!f) { std::fprintf(stderr, "cannot write %s\n", path); std::exit(2); }
    if (n > 0 && std::fwrite(data, 1, n, f) != n) { std::fprintf(stderr, "short write %s\n", path); std::exit(2); }
    std::fclose(f);
}

// usage:  summit5_cpu cyclo <specs.bin> <out.bin>
//         summit5_cpu herm <n_jobs> <alo> <ahi> <blo> <bhi> <dims> <shifts> <out.bin>
int main(int argc, char** argv) {
    if (argc >= 4 && std::strcmp(argv[1], "cyclo") == 0) {
        std::vector<uint8_t> sp = s5_read_file(argv[2]);
        if (sp.size() != S5_NUM_CHARS * sizeof(S5CharSpec)) { std::fprintf(stderr, "bad specs size\n"); return 2; }
        std::vector<S5CycloOut> outs(S5_NUM_CHARS);
        std::vector<int64_t> phi(S5_POLY_CAP), a(S5_POLY_CAP), b(S5_POLY_CAP), c(S5_POLY_CAP);
        const S5CharSpec* specs = reinterpret_cast<const S5CharSpec*>(sp.data());
        for (uint32_t i = 0u; i < S5_NUM_CHARS; ++i) s5c_eval_one_char(specs[i], outs[i], phi.data(), a.data(), b.data(), c.data());
        s5_write_file(argv[3], outs.data(), outs.size() * sizeof(S5CycloOut));
        return 0;
    }
    if (argc >= 10 && std::strcmp(argv[1], "herm") == 0) {
        uint32_t nj = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<uint8_t> alo_l = s5_read_file(argv[3]), ahi_l = s5_read_file(argv[4]);
        std::vector<uint8_t> blo_l = s5_read_file(argv[5]), bhi_l = s5_read_file(argv[6]);
        std::vector<uint8_t> dims = s5_read_file(argv[7]), shifts = s5_read_file(argv[8]);
        std::vector<S5JobOut> outs(nj);
        std::vector<U2048> marg(S5_MAX_DIM);
        ParamsS5 p{};
        p.alo_lag = reinterpret_cast<const S1024*>(alo_l.data());
        p.ahi_lag = reinterpret_cast<const S1024*>(ahi_l.data());
        p.blo_lag = reinterpret_cast<const S1024*>(blo_l.data());
        p.bhi_lag = reinterpret_cast<const S1024*>(bhi_l.data());
        p.dims = reinterpret_cast<const uint32_t*>(dims.data());
        p.shifts = reinterpret_cast<const S1024*>(shifts.data());
        p.marg = marg.data();
        p.out = outs.data();
        p.n_jobs = nj;
        p.pad = 0u;
        // per-job private workspaces (the job index offsets inside `s5_job_host`, so give each job its own slab)
        std::vector<std::vector<S1024>> slabs(8);
        for (uint32_t job = 0u; job < nj; ++job) {
            for (uint32_t s = 0u; s < 8u; ++s) slabs[s].assign(S5_MAT_ELEM, s1024_zero());
            ParamsS5 q = p;
            q.alo = slabs[0].data(); q.ahi = slabs[1].data(); q.blo = slabs[2].data(); q.bhi = slabs[3].data();
            q.cre = slabs[4].data(); q.cim = slabs[5].data(); q.fre = slabs[6].data(); q.fim = slabs[7].data();
            s5_job_host(q, job, 0u);
        }
        s5_write_file(argv[9], outs.data(), outs.size() * sizeof(S5JobOut));
        return 0;
    }
    std::fprintf(stderr, "usage: summit5_cpu cyclo <specs> <out> | herm <n> <alo> <ahi> <blo> <bhi> <dims> <shifts> <out>\n");
    return 1;
}
#endif
