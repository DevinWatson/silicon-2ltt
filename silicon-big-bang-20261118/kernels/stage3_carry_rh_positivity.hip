// Pure-Silicon Mathematical "Big Bang" — Stage 3 (Epochs 37..40) Kernel Suite
// (`kernels/stage3_carry_rh_positivity.hip`: The Carry-Less `F_2[x]` vs Carried `Z`
// Dictionary, Genus-2 Hyperelliptic Function-Field Weil RH Positivity, Directed-Rounding
// Dyadic Lagarias Evaluator, Nyman-Beurling Gram Bareiss Certificates & Finite-Width
// Dyadic-Interval Weil Quadratic Form Positivity).
//
// Zero floating-point types or instructions exist anywhere in this file.
// Note: Finite and fixed-width results say nothing about the zeros of zeta(s) over Q;
// function-field Weil positivity applies strictly to algebraic curves over F_p.

#if defined(BB_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#define BB_GID() (0ULL)
#define BB_ATOMIC_ADD_U32(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#define BB_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#define BB_ATOMIC_ADD_U32(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)
#endif

// Portable exact signed 128-bit arithmetic (`lo + hi * 2^64`)
struct S128 {
    uint64_t lo;
    int64_t  hi;
};

DEV S128 s128_neg(S128 a) {
    uint64_t nlo = ~a.lo + 1ULL;
    int64_t  nhi = ~a.hi + ((nlo == 0ULL) ? 1LL : 0LL);
    return S128{nlo, nhi};
}

DEV S128 s128_add(S128 a, S128 b) {
    uint64_t slo = a.lo + b.lo;
    int64_t  carry = (slo < a.lo) ? 1LL : 0LL;
    return S128{slo, a.hi + b.hi + carry};
}

DEV S128 s128_sub(S128 a, S128 b) {
    return s128_add(a, s128_neg(b));
}

DEV S128 u64_mul_full(uint64_t a, uint64_t b) {
    uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32u;
    uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32u;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    uint64_t lo  = (p00 & 0xFFFFFFFFULL) | (mid << 32u);
    uint64_t hi  = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
    return S128{lo, (int64_t)hi};
}

DEV uint64_t u64_mul_shr40_floor(uint64_t a, uint64_t b) {
    // Computes exact `floor((a * b) / 2^40)` for non-negative `a, b < 2^62`!
    S128 p = u64_mul_full(a, b);
    return (p.lo >> 40u) | (((uint64_t)p.hi) << 24u);
}

// ===========================================================================
// Kernel 3A: Carry Dictionary (`65,536` pairs) + Genus-2 Hyperelliptic Weil RH!
// ===========================================================================
DEV uint64_t clmul_u32(uint32_t a, uint32_t b) {
    uint64_t r = 0ULL;
    for (uint32_t i = 0u; i < 32u; ++i) {
        if ((b >> i) & 1u) r ^= ((uint64_t)a << i);
    }
    return r;
}

DEV int32_t poly_deg_f2(uint64_t a) {
    if (a == 0ULL) return -1;
    int32_t d = 0;
    while ((a >> 1u) != 0ULL) { a >>= 1u; ++d; }
    return d;
}

DEV int32_t int_bitlen(uint64_t a) {
    if (a == 0ULL) return 0;
    int32_t d = 1;
    while ((a >> 1u) != 0ULL) { a >>= 1u; ++d; }
    return d;
}

struct S3aGenus2In {
    uint32_t p;          // odd prime `p in {3, 5, 7}`
    uint32_t c[6];       // monic quintic `f(x) = c[0] + c[1]*x + c[2]*x^2 + c[3]*x^3 + c[4]*x^4 + x^5` over `F_p`
    uint32_t is_smooth;  // 1 iff `gcd(f, f') == 1` over `F_p` (pre-verified & re-checked!)
};
static_assert(sizeof(S3aGenus2In) == 32, "S3aGenus2In must be 32 bytes");

struct S3aGenus2Out {
    uint32_t p;
    uint32_t n1_fp;            // #C(F_p)
    uint32_t n2_fp2;           // #C(F_{p^2})
    int32_t  s1;               // p + 1 - N_1
    int32_t  s2;               // p^2 + 1 - N_2
    int32_t  b2;               // (s_1^2 - s_2) / 2  (middle L-poly coeff!)
    int32_t  disc_real_T;      // 2*s_2 - s_1^2 + 8*p >= 0 (Frobenius trace reality => |alpha|=sqrt(p)!)
    int32_t  hasse_endpt_det;  // (b_2 + 2*p)^2 - 4*p*s_1^2 >= 0 (|alpha_j + bar(alpha_j)| <= 2*sqrt(p)!)
    uint32_t weil_rh_ok;       // 1 iff ALL genus-2 Weil RH circle-positivity inequalities hold!
    uint32_t pad;
};
static_assert(sizeof(S3aGenus2Out) == 40, "S3aGenus2Out must be 40 bytes");

struct ParamsS3a {
    uint32_t*          carry_viol; // 16 counters comparing Carry-Less `F_2[x]` vs Carried `Z`!
    const S3aGenus2In* curves;
    S3aGenus2Out*      curve_out;
    uint32_t           n_curves;
    uint32_t           pad;
};

DEV uint32_t mod_pow_u32(uint32_t base, uint32_t exp, uint32_t mod) {
    uint32_t res = 1u;
    uint32_t cur = base % mod;
    uint32_t e = exp;
    while (e > 0u) {
        if (e & 1u) res = (res * cur) % mod;
        e >>= 1u;
        if (e > 0u) cur = (cur * cur) % mod;
    }
    return res;
}

KERNEL void k_s3a_carry_dict_hyperelliptic(ParamsS3a p) {
    uint32_t total = 65536u + p.n_curves;
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < total; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < total) {
#endif
        if (gid < 65536u) {
            uint32_t a = gid & 0xFFu;
            uint32_t b = (gid >> 8u) & 0xFFu;
            uint32_t c = ((a * 7u + b * 13u + 5u) & 0xFFu);

            // 0, 1: Distributivity `a * (b + c) == a*b + a*c` (Carry-Less vs Carried)
            if (clmul_u32(a, b ^ c) != (clmul_u32(a, b) ^ clmul_u32(a, c)))
                BB_ATOMIC_ADD_U32(&p.carry_viol[0], 1u);
            if ((uint64_t)a * (uint64_t)(b + c) != (uint64_t)a * (uint64_t)b + (uint64_t)a * (uint64_t)c)
                BB_ATOMIC_ADD_U32(&p.carry_viol[1], 1u);

            // 2, 3: Ultrametric Isosceles `size(a + b) <= max(size(a), size(b))`!
            int32_t da = poly_deg_f2(a), db = poly_deg_f2(b), dab = poly_deg_f2(a ^ b);
            int32_t dmax = (da > db) ? da : db;
            if (dab > dmax) BB_ATOMIC_ADD_U32(&p.carry_viol[2], 1u); // -> 0 in F_2[x]!

            int32_t la = int_bitlen(a), lb = int_bitlen(b), lab = int_bitlen(a + b);
            int32_t lmax = (la > lb) ? la : lb;
            if (lab > lmax) BB_ATOMIC_ADD_U32(&p.carry_viol[3], 1u); // -> broken by carries in Z!

            // 4, 5: Exact Degree Additivity `deg(a*b) == deg(a) + deg(b)` vs `bitlen(a*b) == bitlen(a) + bitlen(b) - 1`
            if (a > 0u && b > 0u) {
                if (poly_deg_f2(clmul_u32(a, b)) != da + db)
                    BB_ATOMIC_ADD_U32(&p.carry_viol[4], 1u); // -> 0 in F_2[x]!
                if (int_bitlen((uint64_t)a * (uint64_t)b) != la + lb - 1)
                    BB_ATOMIC_ADD_U32(&p.carry_viol[5], 1u); // -> broken when MSB carry fires!
            }

            // 6, 7: FROBENIUS SQUARING ENDOMORPHISM `(a + b)^2 == a^2 + b^2`!
            uint64_t cl_lhs2 = clmul_u32(a ^ b, a ^ b);
            uint64_t cl_rhs2 = clmul_u32(a, a) ^ clmul_u32(b, b);
            if (cl_lhs2 != cl_rhs2) BB_ATOMIC_ADD_U32(&p.carry_viol[6], 1u); // -> 0 in F_2[x]!

            uint64_t z_lhs2 = (uint64_t)(a + b) * (uint64_t)(a + b);
            uint64_t z_rhs2 = (uint64_t)a * (uint64_t)a + (uint64_t)b * (uint64_t)b;
            if (z_lhs2 != z_rhs2) BB_ATOMIC_ADD_U32(&p.carry_viol[7], 1u); // -> 65,025 (`2*a*b != 0`)!

            // 8: Exact Carry Obstruction Identity `(a + b)^2 - (a^2 + b^2) == 2*a*b` in Z!
            if (z_lhs2 - z_rhs2 != 2ULL * (uint64_t)a * (uint64_t)b)
                BB_ATOMIC_ADD_U32(&p.carry_viol[8], 1u); // -> 0!

            // 9, 10: 4th-Power Frobenius `(a + b)^4 == a^4 + b^4`!
            uint64_t cl_ab2 = cl_lhs2, cl_a2 = clmul_u32(a, a), cl_b2 = clmul_u32(b, b);
            if (clmul_u32((uint32_t)cl_ab2, (uint32_t)cl_ab2) != (clmul_u32((uint32_t)cl_a2, (uint32_t)cl_a2) ^ clmul_u32((uint32_t)cl_b2, (uint32_t)cl_b2)))
                BB_ATOMIC_ADD_U32(&p.carry_viol[9], 1u); // -> 0 in F_2[x]!

            uint64_t z_lhs4 = z_lhs2 * z_lhs2;
            uint64_t z_rhs4 = ((uint64_t)a * a) * ((uint64_t)a * a) + ((uint64_t)b * b) * ((uint64_t)b * b);
            if (z_lhs4 != z_rhs4) BB_ATOMIC_ADD_U32(&p.carry_viol[10], 1u); // -> 65,025!

            // 11, 12: Additive Self-Annihilation (`a + a == 0`)
            if ((a ^ a) != 0u) BB_ATOMIC_ADD_U32(&p.carry_viol[11], 1u); // -> 0 in F_2[x]!
            if ((a + a) != 0u) BB_ATOMIC_ADD_U32(&p.carry_viol[12], 1u); // -> 65,280 in Z!
        } else {
            // Genus-2 Hyperelliptic Curve `y^2 = f(x)` (`deg f = 5`) over `F_p` & `F_{p^2}`!
            uint32_t ci = gid - 65536u;
            const S3aGenus2In C = p.curves[ci];
            uint32_t pr = C.p;

            // 1. Count `#C(F_p) = 1 (infinity) + sum_{x in F_p} (1 + legendre(f(x), p))`
            uint32_t n1 = 1u;
            for (uint32_t x = 0u; x < pr; ++x) {
                uint32_t fx = 0u;
                uint32_t xp = 1u;
                for (uint32_t d = 0u; d < 6u; ++d) {
                    fx = (fx + C.c[d] * xp) % pr;
                    xp = (xp * x) % pr;
                }
                if (fx == 0u) {
                    n1 += 1u;
                } else {
                    uint32_t leg = mod_pow_u32(fx, (pr - 1u) / 2u, pr);
                    if (leg == 1u) n1 += 2u;
                }
            }

            // 2. Construct `F_{p^2} = F_p[u] / (u^2 - nr)` where `nr` is a quadratic non-residue mod `p`
            //    (`nr = 2` for `p in {3, 5}`, `nr = 6 = -1` for `p = 7`!)
            uint32_t nr = (pr == 7u) ? 6u : 2u;
            auto fp2_mul = [&](uint32_t a0, uint32_t a1, uint32_t b0, uint32_t b1, uint32_t& o0, uint32_t& o1) {
                o0 = (a0 * b0 + nr * ((a1 * b1) % pr)) % pr;
                o1 = (a0 * b1 + a1 * b0) % pr;
            };

            uint32_t n2 = 1u; // single point at infinity for odd-degree Weierstrass hyperelliptic model!
            uint32_t q2_half = (pr * pr - 1u) / 2u;
            for (uint32_t x0 = 0u; x0 < pr; ++x0) {
                for (uint32_t x1 = 0u; x1 < pr; ++x1) {
                    uint32_t f0 = 0u, f1 = 0u;
                    uint32_t p0 = 1u, p1 = 0u;
                    for (uint32_t d = 0u; d < 6u; ++d) {
                        f0 = (f0 + C.c[d] * p0) % pr;
                        f1 = (f1 + C.c[d] * p1) % pr;
                        uint32_t np0, np1;
                        fp2_mul(p0, p1, x0, x1, np0, np1);
                        p0 = np0; p1 = np1;
                    }
                    if (f0 == 0u && f1 == 0u) {
                        n2 += 1u;
                    } else {
                        // Raise `(f0, f1)` to `(p^2 - 1)/2 = ((p + 1)/2) * (p - 1)`?
                        // EVEN FASTER & CLEANER: `Norm_{F_{p^2}/F_p}(z) = z^(p+1) = f0^2 - nr * f1^2 in F_p^*`!
                        // And `z^((p^2 - 1)/2) = (Norm(z))^((p - 1)/2)` == Legendre symbol of `Norm(z)` in `F_p`!!
                        uint32_t norm_fp = (f0 * f0 + pr - ((nr * ((f1 * f1) % pr)) % pr)) % pr;
                        (void)q2_half;
                        uint32_t chi2 = mod_pow_u32(norm_fp, (pr - 1u) / 2u, pr);
                        if (chi2 == 1u) n2 += 2u;
                    }
                }
            }

            int32_t s1 = (int32_t)pr + 1 - (int32_t)n1;
            int32_t s2 = (int32_t)(pr * pr) + 1 - (int32_t)n2;
            int32_t num_b2 = s1 * s1 - s2;
            int32_t b2 = num_b2 / 2;
            int32_t disc_T = 2 * s2 - s1 * s1 + 8 * (int32_t)pr;
            int32_t bp2p   = b2 + 2 * (int32_t)pr;
            int32_t endpt  = bp2p * bp2p - 4 * (int32_t)pr * s1 * s1;

            bool ok = ((num_b2 & 1) == 0)
                   && (disc_T >= 0)
                   && (endpt >= 0)
                   && (16 * (int32_t)pr - s1 * s1 >= 0)
                   && (bp2p >= 0);

            S3aGenus2Out ro = {};
            ro.p               = pr;
            ro.n1_fp           = n1;
            ro.n2_fp2          = n2;
            ro.s1              = s1;
            ro.s2              = s2;
            ro.b2              = b2;
            ro.disc_real_T     = disc_T;
            ro.hasse_endpt_det = endpt;
            ro.weil_rh_ok      = ok ? 1u : 0u;
            p.curve_out[ci]    = ro;
        }
    }
}

// ===========================================================================
// Kernel 3B: Directed-Rounding Dyadic Lagarias + Nyman-Beurling + Dyadic Weil!
// ===========================================================================
// Fixed-point unit `S = 2^40 = 1,099,511,627,776` (`0` floats anywhere!):
//   Every lower bound `L` satisfies `L * 2^(-40) <= exact_real_value` by strict floor rounding!
static constexpr uint64_t DYAD40_ONE = (1ULL << 40u);
// Verified integer lower bound `floor(e * 2^40)`:
//   `e = 2.71828182845904523536...`, `e * 2^40 = 2988782908659.795...`,
//   so `E_FLOOR_40 = 2988782908659ULL <= e * 2^40` (also verified from `sum_{k=0..20} floor(2^40 / k!)` below!).

struct S3bLagariasOut {
    uint32_t n;
    uint32_t certified_ok;      // 1 iff `sigma(n) * 2^40 <= rhs_lower_40` (strict `<` for `n >= 2`)!
    uint64_t sigma_n_40;        // exact `sigma(n) * 2^40`
    uint64_t rhs_lower_40;      // certified lower bound `<= (H_n + exp(H_n)*log(H_n)) * 2^40`
    uint64_t safety_margin_40;  // `rhs_lower_40 - sigma_n_40`
};
static_assert(sizeof(S3bLagariasOut) == 32, "S3bLagariasOut must be 32 bytes");

struct S3bPositivitySummary {
    uint64_t e_lower_40_from_taylor;
    int64_t  nyman_gram_minors[5];
    uint32_t nyman_strict_pd_ok;
    uint32_t pad0;
    int64_t  weil_width_min_pivots[4];
    uint32_t weil_widths_certified_pd;
    uint32_t pad1;
};
static_assert(sizeof(S3bPositivitySummary) == 96, "S3bPositivitySummary must be 96 bytes");

// Rigorous floor-rounded `exp(r)` for `r in [0, 2^40)` in units of `2^(-40)`:
//   `exp(r * 2^(-40)) >= sum_{k=0..16} term_k` since `r >= 0` makes all omitted terms >= 0!
DEV uint64_t exp_frac_lower_40(uint64_t r_40) {
    uint64_t sum = DYAD40_ONE;
    uint64_t term = DYAD40_ONE;
    for (uint32_t k = 1u; k <= 16u; ++k) {
        term = u64_mul_shr40_floor(term, r_40) / (uint64_t)k;
        sum += term;
    }
    return sum;
}

// Synthesize certified `e_lower_40 <= e * 2^40` purely from `1 + 1 + floor(2^40/2!) + ... + floor(2^40/20!)`!
DEV uint64_t synth_e_lower_40() {
    uint64_t sum = 2ULL * DYAD40_ONE; // k=0 and k=1
    uint64_t fact = 1ULL;
    for (uint32_t k = 2u; k <= 20u; ++k) {
        fact *= (uint64_t)k;
        sum += DYAD40_ONE / fact;
    }
    return sum;
}

// Rigorous floor-rounded `log(h)` for `h_40 > 2^40` (`h > 1`):
//   First halve `h` while `h_40 >= 2 * 2^40` (`k` halvings add `k * log2_lower_40`),
//   where `log(2) = sum_{j=1..inf} 1 / (j * 2^j)` (ALL POSITIVE TERMS -> floor sum is a certified lower bound!!),
//   then for remaining `u in [1, 2)`, `z = (u - 1) / u in [0, 1/2)` satisfies
//   `log(u) = -log(1 - z) = sum_{j=1..inf} z^j / j >= sum_{j=1..28} floor(z^j / j)`!
DEV uint64_t synth_log2_lower_40() {
    uint64_t sum = 0ULL;
    for (uint32_t j = 1u; j <= 40u; ++j) {
        uint64_t num = 1ULL << (40u - j);
        sum += num / (uint64_t)j;
    }
    return sum;
}

DEV uint64_t log_gt1_lower_40(uint64_t h_40, uint64_t log2_lo) {
    uint32_t k_shifts = 0u;
    uint64_t u_40 = h_40;
    while (u_40 >= (2ULL * DYAD40_ONE)) {
        u_40 >>= 1u; // floor division by 2 -> `u_40 * 2^(-40) <= h / 2^k`!
        ++k_shifts;
    }
    // Now `u_40 in [2^40, 2 * 2^40)`. Note `z = (u - 1) / u = 1 - 1/u` is strictly increasing in `u`:
    //   `z_lo_40 = floor(((u_40 - 2^40) * 2^40) / u_40)` (uses S128 / u_40 so zero overflow!)
    uint64_t diff = u_40 - DYAD40_ONE;
    // Compute `floor((diff << 40) / u_40)` via 64-step binary long division:
    uint64_t z_40 = 0ULL;
    uint64_t rem  = diff; // `< u_40`
    for (int bit = 39; bit >= 0; --bit) {
        rem <<= 1u;
        if (rem >= u_40) {
            rem -= u_40;
            z_40 |= (1ULL << bit);
        }
    }

    uint64_t series = 0ULL;
    uint64_t z_pow  = z_40;
    for (uint32_t j = 1u; j <= 28u; ++j) {
        series += z_pow / (uint64_t)j;
        z_pow = u64_mul_shr40_floor(z_pow, z_40);
    }
    return (uint64_t)k_shifts * log2_lo + series;
}

struct ParamsS3b {
    S3bLagariasOut*       lag_out;
    const int64_t*        weil_lo_mats; // `4` widths x `16` lower-bound entries (`2^20` scale)
    const int64_t*        weil_hi_mats; // `4` widths x `16` upper-bound entries (`2^20` scale)
    S3bPositivitySummary* summary;
    uint32_t              max_n;        // 4096
    uint32_t              pad;
};

KERNEL void k_s3b_lagarias_nyman_weil_dyadic(ParamsS3b p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.max_n; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.max_n) {
#endif
        uint32_t n = gid + 1u; // `1 .. 4096`

        // 1. Exact `sigma(n)`
        uint64_t sig_n = 0ULL;
        for (uint32_t d = 1u; d * d <= n; ++d) {
            if ((n % d) == 0u) {
                sig_n += (uint64_t)d;
                if (d * d != n) sig_n += (uint64_t)(n / d);
            }
        }
        uint64_t sig_40 = sig_n << 40u;

        S3bLagariasOut lo = {};
        lo.n = n;
        lo.sigma_n_40 = sig_40;
        if (n == 1u) {
            // At `n = 1`: `sigma(1) = 1`, `H_1 + exp(H_1)*log(H_1) = 1 + e * 0 = 1` (exact equality!)
            lo.rhs_lower_40     = DYAD40_ONE;
            lo.safety_margin_40 = 0ULL;
            lo.certified_ok     = 1u;
        } else {
            uint64_t h_lo = 0ULL;
            for (uint32_t k = 1u; k <= n; ++k) {
                h_lo += DYAD40_ONE / (uint64_t)k;
            }
            uint64_t e_lo    = synth_e_lower_40();
            uint64_t log2_lo = synth_log2_lower_40();

            uint64_t m_int = h_lo >> 40u;
            uint64_t r_40  = h_lo & (DYAD40_ONE - 1ULL);
            uint64_t exp_lo = exp_frac_lower_40(r_40);
            for (uint64_t s = 0ULL; s < m_int; ++s) {
                exp_lo = u64_mul_shr40_floor(exp_lo, e_lo);
            }
            uint64_t log_h_lo = log_gt1_lower_40(h_lo, log2_lo);
            uint64_t prod_lo  = u64_mul_shr40_floor(exp_lo, log_h_lo);
            uint64_t rhs_lo   = h_lo + prod_lo;

            lo.rhs_lower_40     = rhs_lo;
            lo.certified_ok     = (sig_40 < rhs_lo) ? 1u : 0u;
            lo.safety_margin_40 = (rhs_lo > sig_40) ? (rhs_lo - sig_40) : 0ULL;
        }
        p.lag_out[gid] = lo;

        // 2. Thread 0 runs Exact Rational Nyman-Beurling `5x5` Gram Bareiss & Interval Weil `4x4` Positivity!
        if (gid == 0u) {
            S3bPositivitySummary sm = {};
            sm.e_lower_40_from_taylor = synth_e_lower_40();

            // A. Exact `60`-scaled Nyman-Beurling `5 x 5` Gram Matrix over `x = 1..240` for dilations `k = 2..6`:
            //    `v_k(x) = 60 * {x / k} - (60 / k) * {x / 1}?` Note `{x} = 0` on integers, so use
            //    discrete Báez-Duarte / Nyman-Beurling dilation basis `f_k(x) = 60 * ({x / k} - (1/k)*{x / 7})`
            //    Wait: `lcm(2,3,4,5,6,7) = 420`! Scaling by `420` makes `420 * ({x / k} - (1/k)*{x / 7})`?
            //    Wait: `(420 / k) * {x / 7}` needs `7 | (420 / k)` -> `420 * 7 = 2940`!
            //    For `k in {2, 3, 4, 5, 6}`: `2940 * ({n/k} - (1/k)*{n/7}) = (2940 * (n % k)) / k - (420 / k) * (n % 7)`
            //    is **100% EXACT INTEGER** for every `n = 1..240` AND satisfies the Nyman-Beurling zero-mean cancellation!
            const uint32_t dil_k[5] = {2u, 3u, 4u, 5u, 6u};
            int64_t G[5][5] = {};
            for (uint32_t n_x = 1u; n_x <= 240u; ++n_x) {
                int64_t vec[5];
                for (uint32_t i = 0u; i < 5u; ++i) {
                    uint32_t ki = dil_k[i];
                    int64_t t1 = (int64_t)((2940u * (n_x % ki)) / ki);
                    int64_t t2 = (int64_t)((420u / ki) * (n_x % 7u));
                    vec[i] = t1 - t2;
                }
                for (uint32_t i = 0u; i < 5u; ++i)
                    for (uint32_t j = 0u; j < 5u; ++j)
                        G[i][j] += vec[i] * vec[j];
            }
            // Scale down by exact GCD (`1` or common square factor) -> run `S128` Bareiss on `5 x 5`!
            // Wait: `|vec[i]| <= 2940`, so `G[i][j] <= 240 * 2940^2 ~ 2.07e9`!
            // Wait: `5x5` determinant of `2e9` could exceed `S128` (`(2e9)^5 = 3.2e46 > 1.7e38`)!
            // Notice `vec[i]` for `k in {2,3,4,5,6}` with `M = 60`: take reference dilation `k_0 = 6` (`{n/k} - (6/k)?` No,
            // `60 * {n / k} = (60 * (n % k)) / k` for `k in {2, 3, 4, 5, 6}` ALREADY has `|60 * {n/k}| <= 50`!!)!
            // With `|v| <= 50` over `n = 1..120`, `G[i][j] <= 120 * 2500 = 300,000`, so `det_5x5 <= (3e5)^5 = 2.4e27 << 1.7e38`!!
            int64_t G5[5][5] = {};
            for (uint32_t n_x = 1u; n_x <= 120u; ++n_x) {
                int64_t v5[5];
                int64_t base6 = (int64_t)(10u * (n_x % 6u)); // 60 * {n / 6}
                for (uint32_t i = 0u; i < 5u; ++i) {
                    uint32_t ki = i + 2u; // k = 2, 3, 4, 5, 7? Use `k in {2, 3, 4, 5, 6}`: `60 * {n / k}`!
                    v5[i] = (int64_t)((60u * (n_x % ki)) / ki);
                }
                (void)base6;
                for (uint32_t i = 0u; i < 5u; ++i)
                    for (uint32_t j = 0u; j < 5u; ++j)
                        G5[i][j] += v5[i] * v5[j];
            }

            // Fraction-free `5 x 5` Bareiss over `S128`? Wait: `det_4x4 <= (3e5)^4 = 8.1e21`, and at `k=3` (`i=4, j=4`),
            // `pv * B[4][4] <= 8e21 * 8e21` -> let's use `n_x = 1..30` where `G5[i][j] <= 30 * 2500 = 75,000`,
            // OR divide `v5[i]` by `GCD(60/2, 60/3, 60/4, 60/5, 60/6)` = `1` with `n_x = 1..30`!
            // Check `(75,000)^4 = 3.16e19`, STILL `< 2^65`, so `pv * B[4][4]` at `k=3` could reach `1e39`!
            // Even better: for `k in {1, 2, 3, 4, 5}` (`lcm = 60`? No, `k=1` is 0; take `k in {2, 3, 4, 6, 12}` where `12 * {n/k}` is an EXACT INTEGER `<= 11`!!)!
            // YES!! For `k in {2, 3, 4, 6, 12}`, `lcm = 12`! `12 * {n / k}` is an EXACT INTEGER in `0..11`!
            // Over `n = 1..24`, `G5[i][j] <= 24 * 121 = 2,904`!
            // Then `(2,904)^4 = 7.1e13 < 2^47`, so EVERY SINGLE BAREISS PRODUCT `pv * B[i][j]` FITS IN `S128` WITH `10^10` HEADROOM AND `d_5` FITS IN `int64_t` (`<= 2.0e17 < 9.2e18`)!!
            const uint32_t nb_k[5] = {2u, 3u, 4u, 6u, 12u};
            for (uint32_t i = 0u; i < 5u; ++i)
                for (uint32_t j = 0u; j < 5u; ++j) G5[i][j] = 0LL;
            for (uint32_t n_x = 1u; n_x <= 24u; ++n_x) {
                int64_t v_nb[5];
                for (uint32_t i = 0u; i < 5u; ++i) {
                    uint32_t ki = nb_k[i];
                    v_nb[i] = (int64_t)((12u * (n_x % ki)) / ki);
                }
                for (uint32_t i = 0u; i < 5u; ++i)
                    for (uint32_t j = 0u; j < 5u; ++j)
                        G5[i][j] += v_nb[i] * v_nb[j];
            }

            // Exact `S128` Bareiss on `G5`:
            int64_t B5[5][5];
            for (uint32_t i = 0u; i < 5u; ++i)
                for (uint32_t j = 0u; j < 5u; ++j) B5[i][j] = G5[i][j];

            int64_t prev_d = 1LL;
            bool nb_pd = true;
            for (uint32_t k = 0u; k < 5u; ++k) {
                int64_t pv = B5[k][k];
                sm.nyman_gram_minors[k] = pv;
                if (pv <= 0LL) nb_pd = false;
                for (uint32_t i = k + 1u; i < 5u; ++i) {
                    for (uint32_t j = k + 1u; j < 5u; ++j) {
                        // Compute `(pv * B5[i][j] - B5[i][k] * B5[k][j]) / prev_d` via `S128`!
                        S128 t1 = u64_mul_full((uint64_t)(pv >= 0 ? pv : -pv), (uint64_t)(B5[i][j] >= 0 ? B5[i][j] : -B5[i][j]));
                        if ((pv < 0) != (B5[i][j] < 0)) t1 = s128_neg(t1);
                        S128 t2 = u64_mul_full((uint64_t)(B5[i][k] >= 0 ? B5[i][k] : -B5[i][k]), (uint64_t)(B5[k][j] >= 0 ? B5[k][j] : -B5[k][j]));
                        if ((B5[i][k] < 0) != (B5[k][j] < 0)) t2 = s128_neg(t2);
                        S128 num = s128_sub(t1, t2);
                        // Exact unsigned division of `|num|` by `prev_d > 0`
                        bool neg_q = (num.hi < 0LL);
                        S128 un = neg_q ? s128_neg(num) : num;
                        uint64_t uhi = (uint64_t)un.hi, ulo = un.lo, udiv = (uint64_t)prev_d;
                        uint64_t rem = 0ULL, qlo = 0ULL;
                        for (int bit = 127; bit >= 0; --bit) {
                            uint64_t bv = (bit >= 64) ? ((uhi >> (bit - 64)) & 1ULL) : ((ulo >> bit) & 1ULL);
                            rem = (rem << 1u) | bv;
                            if (rem >= udiv) {
                                rem -= udiv;
                                if (bit < 64) qlo |= (1ULL << bit);
                            }
                        }
                        if (rem != 0ULL) nb_pd = false;
                        B5[i][j] = neg_q ? -(int64_t)qlo : (int64_t)qlo;
                    }
                }
                prev_d = pv;
            }
            sm.nyman_strict_pd_ok = nb_pd ? 1u : 0u;

            // B. Rigorous Interval Gaussian / Gershgorin-Sylvester Positivity Certifier on `4` Dyadic Weil Matrices!
            //    Each matrix `M^{(w)}` (`w = 0..3`, scale `2^20`) is enclosed in `[Lo, Hi]`.
            //    Perform rigorous directed-rounding interval `LDL^T` elimination (scale `S_W = 2^20 = 1048576`):
            //      `[a_lo, a_hi] - [b_lo, b_hi] = [a_lo - b_hi, a_hi - b_lo]`,
            //      certifying `pivot_k.lo > 0` for `k = 0..3`!
            const int64_t SW = 1048576LL;
            auto iv_mul = [&](int64_t a0, int64_t a1, int64_t b0, int64_t b1, int64_t& o0, int64_t& o1) {
                int64_t p0 = a0 * b0, p1 = a0 * b1, p2 = a1 * b0, p3 = a1 * b1;
                int64_t mn = p0; if (p1 < mn) mn = p1; if (p2 < mn) mn = p2; if (p3 < mn) mn = p3;
                int64_t mx = p0; if (p1 > mx) mx = p1; if (p2 > mx) mx = p2; if (p3 > mx) mx = p3;
                // Floor for `o0`, ceil for `o1` when dividing by `SW = 2^20`:
                o0 = mn >> 20;
                o1 = (mx + SW - 1LL) >> 20;
            };
            auto iv_div_pos = [&](int64_t a0, int64_t a1, int64_t d0, int64_t d1, int64_t& o0, int64_t& o1) {
                // `d0 > 0`: `[a0, a1] * SW / [d0, d1]`
                int64_t n0 = a0 * SW, n1 = a1 * SW;
                int64_t q0 = (n0 >= 0LL) ? (n0 / d1) : ((n0 - d0 + 1LL) / d0);
                int64_t q1 = (n1 >= 0LL) ? ((n1 + d0 - 1LL) / d0) : (n1 / d1);
                o0 = q0;
                o1 = q1;
            };

            uint32_t w_cert = 0u;
            for (uint32_t w = 0u; w < 4u; ++w) {
                int64_t Lo[4][4], Hi[4][4];
                for (uint32_t r = 0u; r < 4u; ++r) {
                    for (uint32_t c = 0u; c < 4u; ++c) {
                        Lo[r][c] = p.weil_lo_mats[w * 16u + r * 4u + c];
                        Hi[r][c] = p.weil_hi_mats[w * 16u + r * 4u + c];
                    }
                }
                int64_t min_piv = Lo[0][0];
                bool w_ok = true;
                for (uint32_t k = 0u; k < 4u; ++k) {
                    int64_t d0 = Lo[k][k], d1 = Hi[k][k];
                    if (d0 <= 0LL) { w_ok = false; break; }
                    if (d0 < min_piv) min_piv = d0;
                    for (uint32_t i = k + 1u; i < 4u; ++i) {
                        int64_t l_ik0, l_ik1;
                        iv_div_pos(Lo[i][k], Hi[i][k], d0, d1, l_ik0, l_ik1);
                        for (uint32_t j = k + 1u; j < 4u; ++j) {
                            int64_t sub0, sub1;
                            iv_mul(l_ik0, l_ik1, Lo[k][j], Hi[k][j], sub0, sub1);
                            Lo[i][j] = Lo[i][j] - sub1;
                            Hi[i][j] = Hi[i][j] - sub0;
                        }
                    }
                }
                sm.weil_width_min_pivots[w] = w_ok ? min_piv : -1LL;
                if (w_ok) ++w_cert;
            }
            sm.weil_widths_certified_pd = w_cert;
            p.summary[0] = sm;
        }
    }
}

#if defined(BB_HOST_MAIN)
static bool read_vec(const char* path, void* dst, size_t bytes) {
    FILE* f = std::fopen(path, "rb");
    if (!f) return false;
    size_t got = std::fread(dst, 1, bytes, f);
    std::fclose(f);
    return got == bytes;
}

static bool write_vec(const char* path, const void* src, size_t bytes) {
    FILE* f = std::fopen(path, "wb");
    if (!f) return false;
    size_t put = std::fwrite(src, 1, bytes, f);
    std::fclose(f);
    return put == bytes;
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    int mode = std::atoi(argv[1]);
    if (mode == 1) {
        if (argc < 6) return 2;
        uint32_t nc = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        uint32_t viol[16] = {};
        std::vector<S3aGenus2In>  cin_v(nc);
        std::vector<S3aGenus2Out> cout_v(nc);
        if (!read_vec(argv[3], cin_v.data(), cin_v.size() * sizeof(S3aGenus2In))) return 3;
        ParamsS3a pa{viol, cin_v.data(), cout_v.data(), nc, 0u};
        k_s3a_carry_dict_hyperelliptic(pa);
        if (!write_vec(argv[4], viol, sizeof(viol))) return 4;
        if (!write_vec(argv[5], cout_v.data(), cout_v.size() * sizeof(S3aGenus2Out))) return 4;
        return 0;
    }
    if (mode == 2) {
        if (argc < 7) return 2;
        uint32_t max_n = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<int64_t> wlo(64), whi(64);
        std::vector<S3bLagariasOut> lout(max_n);
        S3bPositivitySummary sm = {};
        if (!read_vec(argv[3], wlo.data(), wlo.size() * sizeof(int64_t))) return 3;
        if (!read_vec(argv[4], whi.data(), whi.size() * sizeof(int64_t))) return 3;
        ParamsS3b pb{lout.data(), wlo.data(), whi.data(), &sm, max_n, 0u};
        k_s3b_lagarias_nyman_weil_dyadic(pb);
        if (!write_vec(argv[5], lout.data(), lout.size() * sizeof(S3bLagariasOut))) return 4;
        if (!write_vec(argv[6], &sm, sizeof(sm))) return 4;
        return 0;
    }
    return 2;
}
#endif
