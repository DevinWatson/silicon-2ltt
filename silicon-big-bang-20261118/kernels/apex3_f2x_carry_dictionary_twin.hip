// Pure-Silicon Mathematical "Big Bang" — Apex 3 (Epochs 81..84) Kernel Suite
// (`kernels/apex3_f2x_carry_dictionary_twin.hip`: Side-by-Side `65,535`-Element
// Carry-Less `F_2[x]` (`4,720` Monic Irreducibles, Exact Necklace & Zero-Oscillation
// Shell Laws) vs Carried `Z` (`6,542` Primes) Sieve + `32x32` `S512` (`2^-192`)
// Explicit-Formula `LDL^T` Twin + `4,096`-Curve Artin-Schreier Hyperelliptic
// `y^2 + y = f(x)` (`g in {1, 2, 3}` over `F_2, F_4, F_8, F_16`) Exact Integer
// Weil RH & Function-Field Critical-Circle Trace Certifier).
//
// Zero non-integer types or instructions exist anywhere in this file.
// Mandatory Scope Note: Finite-width / bounded-prime-power positivity certificates
// over Z say nothing about the zeros of zeta(s) over Q; function-field Weil RH over
// F_q is a classical theorem for curves and claims no route to RH over Q.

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
typedef short int16_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#endif

static constexpr uint32_t A3_U_MAX    = 65535u;
static constexpr uint32_t A3_N_CURVES = 4096u;
static constexpr uint32_t A3_WEIL_DIM = 32u;
static constexpr uint32_t A3_MAT_ELEM = A3_WEIL_DIM * A3_WEIL_DIM; // 1,024
static constexpr uint32_t A3_N_MATS   = 4u;

// ===========================================================================
// Part I: Carry-Less `F_2[x]` Polynomial Arithmetic & Side-by-Side `Z` Sieve
// ===========================================================================
DEV uint32_t f2x_deg(uint32_t u) {
    uint32_t d = 0u;
    while ((u >> 1u) != 0u) {
        u >>= 1u;
        ++d;
    }
    return d;
}

DEV uint32_t f2x_clmul(uint32_t a, uint32_t b) {
    uint32_t res = 0u;
    uint32_t cur = a;
    uint32_t v   = b;
    while (v != 0u) {
        if ((v & 1u) != 0u) res ^= cur;
        cur <<= 1u;
        v >>= 1u;
    }
    return res;
}

DEV void f2x_divrem(uint32_t a, uint32_t b, uint32_t& quot, uint32_t& rem) {
    quot = 0u;
    rem  = a;
    if (b == 0u) return;
    uint32_t db = f2x_deg(b);
    while (rem != 0u) {
        uint32_t dr = f2x_deg(rem);
        if (dr < db) break;
        uint32_t sh = dr - db;
        quot ^= (1u << sh);
        rem  ^= (b << sh);
    }
}

DEV void factor_f2x_u16(
    uint32_t u,
    uint32_t& deg_u,
    uint32_t& is_irred,
    int32_t&  mu_f2x,
    uint32_t& lambda_deg,
    uint64_t& sigma1_norm)
{
    deg_u = f2x_deg(u);
    if (u == 1u) {
        is_irred    = 0u;
        mu_f2x      = 1;
        lambda_deg  = 0u;
        sigma1_norm = 1ULL;
        return;
    }
    uint32_t rem          = u;
    uint32_t recon        = 1u;
    mu_f2x                = 1;
    sigma1_norm           = 1ULL;
    uint32_t distinct_cnt = 0u;
    uint32_t total_mult   = 0u;
    uint32_t first_p_deg  = 0u;

    for (uint32_t d = 2u; d <= 255u; ++d) {
        uint32_t dd = f2x_deg(d);
        if (2u * dd > f2x_deg(rem)) break;
        uint32_t q, r;
        f2x_divrem(rem, d, q, r);
        if (r == 0u) {
            distinct_cnt += 1u;
            first_p_deg   = dd;
            uint32_t e    = 0u;
            uint64_t p_nm = 1ULL << dd;
            uint64_t p_pw = 1ULL;
            uint64_t p_sm = 1ULL;
            while (r == 0u) {
                rem   = q;
                recon = f2x_clmul(recon, d);
                ++e;
                p_pw *= p_nm;
                p_sm += p_pw;
                f2x_divrem(rem, d, q, r);
            }
            sigma1_norm *= p_sm;
            total_mult  += e;
            if (e > 1u) mu_f2x = 0;
            else mu_f2x = -mu_f2x;
        }
    }
    if (rem > 1u) {
        uint32_t dr = f2x_deg(rem);
        recon       = f2x_clmul(recon, rem);
        distinct_cnt += 1u;
        first_p_deg   = dr;
        total_mult   += 1u;
        sigma1_norm  *= (1ULL + (1ULL << dr));
        mu_f2x        = -mu_f2x;
    }
    if (recon != u) {
        is_irred   = 0u;
        lambda_deg = 0u;
        return;
    }
    is_irred   = (distinct_cnt == 1u && total_mult == 1u) ? 1u : 0u;
    lambda_deg = (distinct_cnt == 1u) ? first_p_deg : 0u;
}

DEV void factor_z_u16(
    uint32_t n,
    uint32_t& is_prime,
    int32_t&  mu_z,
    uint32_t& prime_base, // `p` if `n == p^e`, else `0`
    uint64_t& sigma1_z)
{
    if (n == 1u) {
        is_prime   = 0u;
        mu_z       = 1;
        prime_base = 0u;
        sigma1_z   = 1ULL;
        return;
    }
    uint32_t rem          = n;
    mu_z                  = 1;
    sigma1_z              = 1ULL;
    uint32_t distinct_cnt = 0u;
    uint32_t total_mult   = 0u;
    uint32_t first_p      = 0u;

    for (uint32_t d = 2u; d * d <= rem; ++d) {
        if (rem % d == 0u) {
            distinct_cnt += 1u;
            first_p       = d;
            uint32_t e    = 0u;
            uint64_t p_pw = 1ULL;
            uint64_t p_sm = 1ULL;
            while (rem % d == 0u) {
                rem /= d;
                ++e;
                p_pw *= static_cast<uint64_t>(d);
                p_sm += p_pw;
            }
            sigma1_z   *= p_sm;
            total_mult += e;
            if (e > 1u) mu_z = 0;
            else mu_z = -mu_z;
        }
    }
    if (rem > 1u) {
        distinct_cnt += 1u;
        first_p       = rem;
        total_mult   += 1u;
        sigma1_z     *= (1ULL + static_cast<uint64_t>(rem));
        mu_z          = -mu_z;
    }
    is_prime   = (distinct_cnt == 1u && total_mult == 1u) ? 1u : 0u;
    prime_base = (distinct_cnt == 1u) ? first_p : 0u;
}

struct A3ElemTwinRecord {
    uint32_t u;
    uint16_t deg_f2x;
    uint8_t  is_irred_f2x;
    uint8_t  is_prime_z;
    int16_t  mu_f2x;
    int16_t  mu_z;
    uint16_t lambda_deg_f2x;
    uint16_t prime_base_z;
    uint64_t sigma1_norm_f2x;
    uint64_t sigma1_z;
};
static_assert(sizeof(A3ElemTwinRecord) == 32, "A3ElemTwinRecord must be 32 bytes");

struct ParamsA3Sieve {
    A3ElemTwinRecord* out; // `65,536` elements (`u = 0..65,535`)
};

KERNEL void k_a3a_f2x_vs_z_sieve_65535(ParamsA3Sieve p) {
#if !defined(BB_HOST_MAIN)
    uint32_t u = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (u == 0u) {
        A3ElemTwinRecord z = {0u, 0u, 0u, 0u, 0, 0, 0u, 0u, 0ULL, 0ULL};
        p.out[0] = z;
        return;
    }
    if (u <= A3_U_MAX) {
        uint32_t deg_u = 0u, irred = 0u, lam_d = 0u, pr_z = 0u, pb_z = 0u;
        int32_t mu_f = 0, mu_n = 0;
        uint64_t s1_f = 0ULL, s1_n = 0ULL;
        factor_f2x_u16(u, deg_u, irred, mu_f, lam_d, s1_f);
        factor_z_u16(u, pr_z, mu_n, pb_z, s1_n);
        A3ElemTwinRecord r;
        r.u               = u;
        r.deg_f2x         = static_cast<uint16_t>(deg_u);
        r.is_irred_f2x    = static_cast<uint8_t>(irred);
        r.is_prime_z      = static_cast<uint8_t>(pr_z);
        r.mu_f2x          = static_cast<int16_t>(mu_f);
        r.mu_z            = static_cast<int16_t>(mu_n);
        r.lambda_deg_f2x  = static_cast<uint16_t>(lam_d);
        r.prime_base_z    = static_cast<uint16_t>(pb_z);
        r.sigma1_norm_f2x = s1_f;
        r.sigma1_z        = s1_n;
        p.out[u] = r;
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Part II: Freestanding `S512` (`2^-192`) `32x32` Explicit-Formula `LDL^T` Twin
// ===========================================================================
struct S512 {
    uint64_t w[8]; // two's-complement 512-bit integer, `1 == 2^192` (`w[3] = 1ULL`)
};
static_assert(sizeof(S512) == 64, "S512 must be 64 bytes");

struct U1024 {
    uint64_t w[16];
};

DEV S512 s512_zero() {
    S512 z;
    for (uint32_t i = 0u; i < 8u; ++i) z.w[i] = 0ULL;
    return z;
}

DEV bool s512_is_neg(const S512& a) { return (a.w[7] >> 63u) != 0ULL; }

DEV bool s512_is_zero(const S512& a) {
    uint64_t acc = 0ULL;
    for (uint32_t i = 0u; i < 8u; ++i) acc |= a.w[i];
    return acc == 0ULL;
}

DEV bool s512_is_pos(const S512& a) { return !s512_is_neg(a) && !s512_is_zero(a); }

DEV S512 s512_add(const S512& a, const S512& b) {
    S512 r;
    uint64_t c = 0ULL;
    for (uint32_t i = 0u; i < 8u; ++i) {
        uint64_t s1 = a.w[i] + b.w[i];
        uint64_t c1 = (s1 < a.w[i]) ? 1ULL : 0ULL;
        uint64_t s2 = s1 + c;
        uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
        r.w[i] = s2;
        c = c1 | c2;
    }
    return r;
}

DEV S512 s512_neg(const S512& a) {
    S512 inv;
    for (uint32_t i = 0u; i < 8u; ++i) inv.w[i] = ~a.w[i];
    S512 one = s512_zero();
    one.w[0] = 1ULL;
    return s512_add(inv, one);
}

DEV S512 s512_sub(const S512& a, const S512& b) { return s512_add(a, s512_neg(b)); }

DEV S512 s512_abs_u(const S512& a) { return s512_is_neg(a) ? s512_neg(a) : a; }

DEV int s512_cmp(const S512& a, const S512& b) {
    bool na = s512_is_neg(a), nb = s512_is_neg(b);
    if (na != nb) return na ? -1 : 1;
    for (int i = 7; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

DEV void mul64_u128_a3(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) {
    uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32u;
    uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32u;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    lo = (p00 & 0xFFFFFFFFULL) | (mid << 32u);
    hi = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
}

DEV U1024 u512_mul_u1024(const S512& a, const S512& b) {
    U1024 p;
    for (uint32_t k = 0u; k < 16u; ++k) p.w[k] = 0ULL;
    for (uint32_t i = 0u; i < 8u; ++i) {
        uint64_t carry = 0ULL;
        for (uint32_t j = 0u; j < 8u; ++j) {
            uint64_t lo, hi;
            mul64_u128_a3(a.w[i], b.w[j], lo, hi);
            uint64_t s1 = p.w[i + j] + lo;
            uint64_t c1 = (s1 < p.w[i + j]) ? 1ULL : 0ULL;
            uint64_t s2 = s1 + carry;
            uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
            p.w[i + j] = s2;
            carry = hi + c1 + c2;
        }
        p.w[i + 8u] += carry;
    }
    return p;
}

DEV void s512_mul_fc_shr192(const S512& a, const S512& b, S512& fl, S512& cl) {
    bool neg = s512_is_neg(a) ^ s512_is_neg(b);
    U1024 p = u512_mul_u1024(s512_abs_u(a), s512_abs_u(b));
    S512 q;
    for (uint32_t i = 0u; i < 8u; ++i) q.w[i] = p.w[i + 3u];
    bool rem = (p.w[0] | p.w[1] | p.w[2]) != 0ULL;
    S512 ulp = s512_zero();
    ulp.w[0] = 1ULL;
    if (!neg) {
        fl = q;
        cl = rem ? s512_add(q, ulp) : q;
    } else {
        cl = s512_neg(q);
        fl = rem ? s512_neg(s512_add(q, ulp)) : cl;
    }
}

DEV void s512_iv_mul_shr192(
    const S512& a0, const S512& a1,
    const S512& b0, const S512& b1,
    S512& out0, S512& out1)
{
    S512 fl[4], cl[4];
    s512_mul_fc_shr192(a0, b0, fl[0], cl[0]);
    s512_mul_fc_shr192(a0, b1, fl[1], cl[1]);
    s512_mul_fc_shr192(a1, b0, fl[2], cl[2]);
    s512_mul_fc_shr192(a1, b1, fl[3], cl[3]);
    out0 = fl[0]; out1 = cl[0];
    for (uint32_t k = 1u; k < 4u; ++k) {
        if (s512_cmp(fl[k], out0) < 0) out0 = fl[k];
        if (s512_cmp(cl[k], out1) > 0) out1 = cl[k];
    }
}

// `704`-bit (`11`-limb) unsigned shift-subtract division `(ua << 192) / ud`
DEV void u512_shl192_div_fc(const S512& ua, const S512& ud, S512& q_fl, bool& has_rem) {
    uint64_t num[11];
    num[0] = 0ULL; num[1] = 0ULL; num[2] = 0ULL;
    for (uint32_t i = 0u; i < 8u; ++i) num[i + 3u] = ua.w[i];

    S512 rem = s512_zero();
    q_fl     = s512_zero();
    for (int bit = 703; bit >= 0; --bit) {
        uint32_t limb = static_cast<uint32_t>(bit) >> 6u;
        uint32_t off  = static_cast<uint32_t>(bit) & 63u;
        uint64_t in_b = (num[limb] >> off) & 1ULL;
        for (int k = 7; k >= 1; --k) {
            rem.w[k] = (rem.w[k] << 1u) | (rem.w[k - 1] >> 63u);
        }
        rem.w[0] = (rem.w[0] << 1u) | in_b;

        bool ge = true;
        for (int k = 7; k >= 0; --k) {
            if (rem.w[k] != ud.w[k]) {
                ge = (rem.w[k] > ud.w[k]);
                break;
            }
        }
        if (ge) {
            uint64_t brw = 0ULL;
            for (uint32_t k = 0u; k < 8u; ++k) {
                uint64_t sub1 = rem.w[k] - ud.w[k];
                uint64_t b1   = (rem.w[k] < ud.w[k]) ? 1ULL : 0ULL;
                uint64_t sub2 = sub1 - brw;
                uint64_t b2   = (sub1 < brw) ? 1ULL : 0ULL;
                rem.w[k] = sub2;
                brw = b1 | b2;
            }
            if (bit < 512) {
                q_fl.w[limb] |= (1ULL << off);
            }
        }
    }
    has_rem = !s512_is_zero(rem);
}

DEV S512 s512_div_shl192_floor(const S512& a, const S512& d) {
    bool neg = s512_is_neg(a);
    S512 q; bool rem = false;
    u512_shl192_div_fc(s512_abs_u(a), d, q, rem);
    S512 ulp = s512_zero(); ulp.w[0] = 1ULL;
    if (!neg) return q;
    return rem ? s512_neg(s512_add(q, ulp)) : s512_neg(q);
}

DEV S512 s512_div_shl192_ceil(const S512& a, const S512& d) {
    bool neg = s512_is_neg(a);
    S512 q; bool rem = false;
    u512_shl192_div_fc(s512_abs_u(a), d, q, rem);
    S512 ulp = s512_zero(); ulp.w[0] = 1ULL;
    if (!neg) return rem ? s512_add(q, ulp) : q;
    return s512_neg(q);
}

DEV void s512_iv_div_pos(
    const S512& a0, const S512& a1,
    const S512& d0, const S512& d1,
    S512& out0, S512& out1)
{
    out0 = s512_div_shl192_floor(a0, s512_is_neg(a0) ? d0 : d1);
    out1 = s512_div_shl192_ceil(a1, s512_is_neg(a1) ? d1 : d0);
}

struct A3WeilTwinOut {
    S512     pivots_lo[A3_WEIL_DIM];
    S512     min_pivot_lo;
    S512     max_diag_width;
    uint32_t mat_tag;
    uint32_t certified_pd;
    uint32_t pad[14];
};
static_assert(sizeof(A3WeilTwinOut) == 2240, "A3WeilTwinOut must be 2240 bytes");

struct ParamsA3WeilTwin {
    const S512* weil_lo;
    const S512* weil_hi;
    S512*       work_lo;
    S512*       work_hi;
    const uint32_t* mat_tags;
    A3WeilTwinOut*  out;
};

KERNEL void k_a3a_s512_weil32_twin_ldlt(ParamsA3WeilTwin p) {
#if !defined(BB_HOST_MAIN)
    __shared__ S512 sh_d0;
    __shared__ S512 sh_d1;
    __shared__ uint32_t sh_ok;

    uint32_t m_idx = __builtin_amdgcn_workgroup_id_x();
    uint32_t tid   = __builtin_amdgcn_workitem_id_x();
    if (m_idx >= A3_N_MATS) return;

    const S512* src_lo = p.weil_lo + m_idx * A3_MAT_ELEM;
    const S512* src_hi = p.weil_hi + m_idx * A3_MAT_ELEM;
    S512* Lo           = p.work_lo + m_idx * A3_MAT_ELEM;
    S512* Hi           = p.work_hi + m_idx * A3_MAT_ELEM;

    for (uint32_t idx = tid; idx < A3_MAT_ELEM; idx += 256u) {
        Lo[idx] = src_lo[idx];
        Hi[idx] = src_hi[idx];
    }
    if (tid == 0u) {
        sh_ok = 1u;
        for (uint32_t k = 0u; k < A3_WEIL_DIM; ++k) p.out[m_idx].pivots_lo[k] = s512_zero();
        p.out[m_idx].min_pivot_lo   = s512_zero();
        p.out[m_idx].max_diag_width = s512_zero();
        p.out[m_idx].mat_tag        = p.mat_tags[m_idx];
        for (uint32_t z = 0u; z < 14u; ++z) p.out[m_idx].pad[z] = 0u;
    }
    BB_SYNC();

    for (uint32_t k = 0u; k < A3_WEIL_DIM; ++k) {
        if (tid == 0u) {
            S512 d0 = Lo[k * A3_WEIL_DIM + k];
            S512 d1 = Hi[k * A3_WEIL_DIM + k];
            sh_d0 = d0;
            sh_d1 = d1;
            if (!s512_is_pos(d0)) {
                sh_ok = 0u;
            } else {
                p.out[m_idx].pivots_lo[k] = d0;
                if (k == 0u || s512_cmp(d0, p.out[m_idx].min_pivot_lo) < 0) {
                    p.out[m_idx].min_pivot_lo = d0;
                }
                S512 wd = s512_sub(d1, d0);
                if (s512_cmp(wd, p.out[m_idx].max_diag_width) > 0) {
                    p.out[m_idx].max_diag_width = wd;
                }
            }
        }
        BB_SYNC();
        if (sh_ok == 0u) break;

        for (uint32_t i = k + 1u + tid; i < A3_WEIL_DIM; i += 256u) {
            S512 l0, l1;
            s512_iv_div_pos(Lo[i * A3_WEIL_DIM + k], Hi[i * A3_WEIL_DIM + k], sh_d0, sh_d1, l0, l1);
            Lo[i * A3_WEIL_DIM + k] = l0;
            Hi[i * A3_WEIL_DIM + k] = l1;
        }
        BB_SYNC();

        uint32_t rem_dim = A3_WEIL_DIM - (k + 1u);
        uint32_t n_pairs = rem_dim * rem_dim;
        for (uint32_t pid = tid; pid < n_pairs; pid += 256u) {
            uint32_t i = (k + 1u) + (pid / rem_dim);
            uint32_t j = (k + 1u) + (pid % rem_dim);
            if (j > i) continue;
            S512 li0 = Lo[i * A3_WEIL_DIM + k], li1 = Hi[i * A3_WEIL_DIM + k];
            S512 lj0 = Lo[j * A3_WEIL_DIM + k], lj1 = Hi[j * A3_WEIL_DIM + k];
            S512 m0, m1, s0, s1;
            s512_iv_mul_shr192(li0, li1, lj0, lj1, m0, m1);
            s512_iv_mul_shr192(m0, m1, sh_d0, sh_d1, s0, s1);
            Lo[i * A3_WEIL_DIM + j] = s512_sub(Lo[i * A3_WEIL_DIM + j], s1);
            Hi[i * A3_WEIL_DIM + j] = s512_sub(Hi[i * A3_WEIL_DIM + j], s0);
        }
        BB_SYNC();
    }
    if (tid == 0u) {
        p.out[m_idx].certified_pd = sh_ok;
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Part III: `4,096` Artin-Schreier Curves `y^2 + y = f(x)` over `F_2..F_16`
//           Exact Integer Weil RH & Critical-Circle Trace Certifier
// ===========================================================================
// Base field `F_{2^m}` (`m in {1, 2, 3, 4}`):
//   m = 1: `t + 1`           (`0x3`)
//   m = 2: `t^2 + t + 1`     (`0x7`)
//   m = 3: `t^3 + t + 1`     (`0xB`)
//   m = 4: `t^4 + t + 1`     (`0x13`)
DEV uint8_t gf2m_mod_poly(uint32_t m) {
    if (m == 1u) return 0x3u;
    if (m == 2u) return 0x7u;
    if (m == 3u) return 0xBu;
    return 0x13u;
}

DEV uint8_t gf2m_mul(uint8_t a, uint8_t b, uint32_t m) {
    if (m == 1u) return static_cast<uint8_t>(a & b);
    uint8_t modp = gf2m_mod_poly(m);
    uint8_t top  = static_cast<uint8_t>(1u << m);
    uint8_t res  = 0u;
    uint8_t cur  = a;
    uint8_t v    = b;
    for (uint32_t k = 0u; k < m; ++k) {
        if ((v & 1u) != 0u) res ^= cur;
        v >>= 1u;
        cur = static_cast<uint8_t>(cur << 1u);
        if ((cur & top) != 0u) cur ^= modp;
    }
    return res;
}

// Extension `F_{q^r} = F_q[Z] / (Q_{m, r}(Z))` for `r in {1, 2, 3}`:
//   `r = 1`: scalar `c0`
//   `r = 2`: `Z^2 + Z + beta = 0`, where `beta = 1` (`m=1,3`), `2` (`m=2`), `8` (`m=4`, `alpha^3`)
//   `r = 3`: `Z^3 + Z + gamma = 0`, where `gamma = 1` (`m=1,2,4`), `2` (`m=3`, `alpha`)
struct ExtElem {
    uint8_t c0;
    uint8_t c1;
    uint8_t c2;
};

DEV ExtElem ext_from_base(uint8_t a) {
    ExtElem e = {a, 0u, 0u};
    return e;
}

DEV ExtElem ext_xor(const ExtElem& x, const ExtElem& y) {
    ExtElem e = {
        static_cast<uint8_t>(x.c0 ^ y.c0),
        static_cast<uint8_t>(x.c1 ^ y.c1),
        static_cast<uint8_t>(x.c2 ^ y.c2)
    };
    return e;
}

DEV ExtElem ext_mul(const ExtElem& x, const ExtElem& y, uint32_t m, uint32_t r) {
    if (r == 1u) {
        return ext_from_base(gf2m_mul(x.c0, y.c0, m));
    }
    if (r == 2u) {
        uint8_t beta = (m == 2u) ? 2u : ((m == 4u) ? 8u : 1u);
        uint8_t p0 = gf2m_mul(x.c0, y.c0, m);
        uint8_t p1 = static_cast<uint8_t>(gf2m_mul(x.c0, y.c1, m) ^ gf2m_mul(x.c1, y.c0, m));
        uint8_t p2 = gf2m_mul(x.c1, y.c1, m);
        // `Z^2 = Z + beta`
        ExtElem e = {
            static_cast<uint8_t>(p0 ^ gf2m_mul(p2, beta, m)),
            static_cast<uint8_t>(p1 ^ p2),
            0u
        };
        return e;
    }
    // `r == 3`: `Z^3 = Z + gamma`, `Z^4 = Z^2 + gamma * Z`
    uint8_t gamma = (m == 3u) ? 2u : 1u;
    uint8_t d0 = gf2m_mul(x.c0, y.c0, m);
    uint8_t d1 = static_cast<uint8_t>(gf2m_mul(x.c0, y.c1, m) ^ gf2m_mul(x.c1, y.c0, m));
    uint8_t d2 = static_cast<uint8_t>(
        gf2m_mul(x.c0, y.c2, m) ^ gf2m_mul(x.c1, y.c1, m) ^ gf2m_mul(x.c2, y.c0, m)
    );
    uint8_t d3 = static_cast<uint8_t>(gf2m_mul(x.c1, y.c2, m) ^ gf2m_mul(x.c2, y.c1, m));
    uint8_t d4 = gf2m_mul(x.c2, y.c2, m);
    ExtElem e = {
        static_cast<uint8_t>(d0 ^ gf2m_mul(d3, gamma, m)),
        static_cast<uint8_t>(d1 ^ d3 ^ gf2m_mul(d4, gamma, m)),
        static_cast<uint8_t>(d2 ^ d4)
    };
    return e;
}

// Absolute Frobenius trace `Tr_{F_{2^{m*r}} / F_2}(w)` via `w ^ w^2 ^ ... ^ w^{2^{mr-1}}`
DEV uint32_t ext_abs_trace_f2(const ExtElem& w, uint32_t m, uint32_t r, bool& valid_subfield) {
    uint32_t deg_tot = m * r;
    ExtElem acc = w;
    ExtElem cur = w;
    for (uint32_t k = 1u; k < deg_tot; ++k) {
        cur = ext_mul(cur, cur, m, r);
        acc = ext_xor(acc, cur);
    }
    valid_subfield = (acc.c1 == 0u && acc.c2 == 0u && acc.c0 <= 1u);
    return static_cast<uint32_t>(acc.c0);
}

struct A3CurveSpec {
    uint8_t m;          // 1..4 (`q = 2^m in {2, 4, 8, 16}`)
    uint8_t deg_f;      // 3, 5, or 7 (`g = (deg_f - 1)/2 in {1, 2, 3}`)
    uint8_t coeffs[8];  // `f(x) = sum_{k=0}^{deg_f} coeffs[k] * x^k` over `F_{2^m}`
    uint8_t pad[6];
};
static_assert(sizeof(A3CurveSpec) == 16, "A3CurveSpec must be 16 bytes");

struct A3CurveCertOut {
    uint32_t q;
    uint32_t genus;
    uint32_t N1;
    uint32_t N2;
    uint32_t N3;
    int32_t  c1;
    int32_t  c2;
    int32_t  c3;
    int64_t  disc_H;          // exact integer discriminant of reduced trace poly `H_g` (`>= 0`)
    int64_t  y_sym_min;       // `min(Y_1, ..., Y_g)` (`>= 0` certifies `u_k^2 <= 4q`!)
    uint32_t weil_rh_ok;      // 1 iff exact integer Weil RH certificate holds (`|alpha_j|^2 == q`)
    uint32_t trace_bound_ok;  // 1 iff `s_n^2 <= 4 g^2 q^n` for all `n = 1..8`
    uint32_t field_tower_ok;  // 1 iff every `Tr_{F_{q^r}/F_2}` landed strictly in `{0, 1}`
    uint32_t poincare_ok;     // 1 iff the DIRECT point count `N_{g+1}` over `F_{q^{g+1}}` equals the
                              // Newton/functional-equation (Poincare duality) prediction from `N_1..N_g`
    uint32_t N4;              // direct `#C(F_{q^4})` (only for `g = 3`, else `0`)
    uint32_t N_direct_g1;     // the direct count `N_{g+1}` that `poincare_ok` was judged against
    uint32_t flat_xcheck_ok;  // 1 iff the flat `F_{2^{m r}}` counter reproduced EVERY legacy tower count
    uint32_t flat_field_ok;   // 1 iff irreducible modulus, subfield root and trace basis all self-checked
};
static_assert(sizeof(A3CurveCertOut) == 80, "A3CurveCertOut must be 80 bytes");

// ---------------------------------------------------------------------------
// Flat direct counter over `F_{2^d}` (`d = m * r <= 16`, polynomial basis mod an
// irreducible degree-`d` modulus). Genuine point count of `y^2 + y = f(x)` over
// `F_{q^r}`: every `x in F_{2^d}` with absolute trace `Tr(f(x)) = 0` lifts to `2`
// points, plus `1` point at infinity. Carry-less (shift/XOR) arithmetic only.
// ---------------------------------------------------------------------------
DEV uint32_t flat_modulus(uint32_t d) {
    switch (d) {
        case 1u:  return 0x3u;
        case 2u:  return 0x7u;
        case 3u:  return 0xBu;
        case 4u:  return 0x13u;
        case 6u:  return 0x43u;
        case 8u:  return 0x11Bu;
        case 9u:  return 0x211u;
        case 12u: return 0x1053u;
        default:  return 0x1002Du; // d = 16
    }
}

DEV uint32_t flat_mul(uint32_t a, uint32_t b, uint32_t d, uint32_t modp) {
    uint32_t res = 0u;
    uint32_t top = 1u << d;
    for (uint32_t k = 0u; k < d; ++k) {
        res ^= a & (0u - (b & 1u));
        b >>= 1u;
        a <<= 1u;
        a ^= modp & (0u - ((a & top) >> d));
    }
    return res;
}

DEV uint32_t flat_parity(uint32_t v) {
    v ^= v >> 16u; v ^= v >> 8u; v ^= v >> 4u; v ^= v >> 2u; v ^= v >> 1u;
    return v & 1u;
}

// Direct count `#C_f(F_{2^{m r}})`; `field_ok` is cleared if any self-check fails.
DEV uint32_t count_as_points_flat(const A3CurveSpec& spec, uint32_t r, bool& field_ok) {
    uint32_t m    = spec.m;
    uint32_t d    = m * r;
    uint32_t modp = flat_modulus(d);
    uint32_t size = 1u << d;

    // 1. Frobenius-sum trace basis: `Tr(t^i)` must land in `{0, 1}` for every basis element.
    uint32_t tmask = 0u;
    for (uint32_t i = 0u; i < d; ++i) {
        uint32_t cur = 1u << i;
        uint32_t acc = cur;
        for (uint32_t k = 1u; k < d; ++k) {
            cur = flat_mul(cur, cur, d, modp);
            acc ^= cur;
        }
        if (acc > 1u) field_ok = false;
        tmask |= (acc & 1u) << i;
    }
    // 2. `F_q = F_2[t]/(modq)` embeds via a root `w` of `modq` in `F_{2^d}`.
    uint32_t modq = static_cast<uint32_t>(gf2m_mod_poly(m));
    uint32_t w = 0u;
    bool found = false;
    for (uint32_t cand = 0u; cand < size && !found; ++cand) {
        uint32_t acc = 0u;
        uint32_t pw  = 1u;
        for (uint32_t k = 0u; k <= m; ++k) {
            if (((modq >> k) & 1u) != 0u) acc ^= pw;
            pw = flat_mul(pw, cand, d, modp);
        }
        if (acc == 0u) { w = cand; found = true; }
    }
    if (!found) field_ok = false;
    uint32_t wpow[4];
    wpow[0] = 1u;
    for (uint32_t k = 1u; k < m; ++k) wpow[k] = flat_mul(wpow[k - 1u], w, d, modp);
    uint32_t emb[9];
    for (uint32_t k = 0u; k <= spec.deg_f; ++k) {
        uint32_t cv = spec.coeffs[k];
        uint32_t e  = 0u;
        for (uint32_t b = 0u; b < m; ++b) if (((cv >> b) & 1u) != 0u) e ^= wpow[b];
        emb[k] = e;
    }

    uint32_t pts = 1u; // projective point at infinity
    for (uint32_t x = 0u; x < size; ++x) {
        uint32_t fx = emb[spec.deg_f];
        for (int k = static_cast<int>(spec.deg_f) - 1; k >= 0; --k) {
            fx = flat_mul(fx, x, d, modp) ^ emb[k];
        }
        if (flat_parity(fx & tmask) == 0u) pts += 2u;
    }
    return pts;
}

DEV uint32_t count_as_points_qr(const A3CurveSpec& spec, uint32_t r, bool& tower_ok) {
    uint32_t m    = spec.m;
    uint32_t q    = 1u << m;
    uint32_t card = (r == 1u) ? q : ((r == 2u) ? (q * q) : (q * q * q));
    uint32_t pts  = 1u; // projective point at infinity
    for (uint32_t idx = 0u; idx < card; ++idx) {
        ExtElem x;
        x.c0 = static_cast<uint8_t>(idx & (q - 1u));
        x.c1 = (r >= 2u) ? static_cast<uint8_t>((idx >> m) & (q - 1u)) : 0u;
        x.c2 = (r >= 3u) ? static_cast<uint8_t>((idx >> (2u * m)) & (q - 1u)) : 0u;

        // Horner evaluation of `f(x)` in `F_{q^r}`
        ExtElem fx = ext_from_base(spec.coeffs[spec.deg_f]);
        for (int k = static_cast<int>(spec.deg_f) - 1; k >= 0; --k) {
            fx = ext_xor(ext_mul(fx, x, m, r), ext_from_base(spec.coeffs[k]));
        }
        bool ok_sub = false;
        uint32_t tr = ext_abs_trace_f2(fx, m, r, ok_sub);
        if (!ok_sub) tower_ok = false;
        if (tr == 0u) pts += 2u;
    }
    return pts;
}

DEV A3CurveCertOut certify_artin_schreier_curve(const A3CurveSpec& spec) {
    A3CurveCertOut out;
    uint32_t m = spec.m;
    uint32_t q = 1u << m;
    uint32_t g = (static_cast<uint32_t>(spec.deg_f) - 1u) / 2u;
    out.q      = q;
    out.genus  = g;

    bool tower_ok = true;
    uint32_t N1 = count_as_points_qr(spec, 1u, tower_ok);
    uint32_t N2 = (g >= 2u || q <= 16u) ? count_as_points_qr(spec, 2u, tower_ok) : 0u;
    bool legacy_n3 = (g >= 3u || (g == 2u && q <= 4u));
    uint32_t N3 = legacy_n3 ? count_as_points_qr(spec, 3u, tower_ok) : 0u;

    // Genuine direct counts over `F_{q^r}` through the flat `F_{2^{m r}}` counter.
    bool flat_ok = true;
    bool xchk_ok = true;
    uint32_t F1 = count_as_points_flat(spec, 1u, flat_ok);
    uint32_t F2 = count_as_points_flat(spec, 2u, flat_ok);
    if (F1 != N1) xchk_ok = false;
    if (F2 != N2) xchk_ok = false;
    uint32_t N4 = 0u;
    uint32_t Ndir = F2;           // `g = 1`: direct `N_2`
    if (g >= 2u) {
        uint32_t F3 = count_as_points_flat(spec, 3u, flat_ok);
        if (legacy_n3 && F3 != N3) xchk_ok = false;
        N3   = F3;                // `g = 2`: direct `N_3` over `F_{q^3}`, for EVERY `q <= 16`
        Ndir = F3;
    }
    if (g >= 3u) {
        N4   = count_as_points_flat(spec, 4u, flat_ok); // `g = 3`: direct `N_4` over `F_{q^4}`
        Ndir = N4;
    }

    out.N1 = N1;
    out.N2 = N2;
    out.N3 = N3;
    out.N4 = N4;
    out.N_direct_g1    = Ndir;
    out.flat_xcheck_ok = xchk_ok ? 1u : 0u;
    out.flat_field_ok  = flat_ok ? 1u : 0u;
    out.field_tower_ok = tower_ok ? 1u : 0u;

    int64_t q64 = static_cast<int64_t>(q);
    int64_t s1  = q64 + 1LL - static_cast<int64_t>(N1);
    int64_t s2  = (g >= 2u) ? (q64 * q64 + 1LL - static_cast<int64_t>(N2)) : 0LL;
    int64_t s3  = (g >= 3u) ? (q64 * q64 * q64 + 1LL - static_cast<int64_t>(N3)) : 0LL;

    int64_t c[7] = {1LL, 0LL, 0LL, 0LL, 0LL, 0LL, 0LL};
    if (g == 1u) {
        c[1] = -s1;
        c[2] = q64;
        out.c1 = static_cast<int32_t>(c[1]);
        out.c2 = static_cast<int32_t>(c[2]);
        out.c3 = 0;
        out.disc_H    = 4LL * q64 - c[1] * c[1];
        out.y_sym_min = out.disc_H;
        out.weil_rh_ok = (out.disc_H >= 0LL) ? 1u : 0u;
        // Direct Poincare / Hasse-Davenport check against `N_2` over `F_{q^2}`!
        int64_t s2_pred = -c[1] * s1 - 2LL * c[2];
        int64_t N2_pred = q64 * q64 + 1LL - s2_pred;
        out.poincare_ok = (N2_pred == static_cast<int64_t>(N2)) ? 1u : 0u;
    } else if (g == 2u) {
        c[1] = -s1;
        c[2] = -(s2 + c[1] * s1) / 2LL;
        c[3] = q64 * c[1];
        c[4] = q64 * q64;
        out.c1 = static_cast<int32_t>(c[1]);
        out.c2 = static_cast<int32_t>(c[2]);
        out.c3 = static_cast<int32_t>(c[3]);
        int64_t disc2 = c[1] * c[1] - 4LL * (c[2] - 2LL * q64);
        int64_t Y1    = 4LL * q64 + 2LL * c[2] - c[1] * c[1];
        int64_t Y2    = (2LL * q64 + c[2]) * (2LL * q64 + c[2]) - 4LL * q64 * c[1] * c[1];
        out.disc_H    = disc2;
        out.y_sym_min = (Y1 < Y2) ? Y1 : Y2;
        out.weil_rh_ok = (disc2 >= 0LL && Y1 >= 0LL && Y2 >= 0LL) ? 1u : 0u;
        {
            // Poincare duality `c_3 = q c_1`: predict `N_3` and compare with the DIRECT count.
            int64_t s3_pred = -c[1] * s2 - c[2] * s1 - 3LL * c[3];
            int64_t N3_pred = q64 * q64 * q64 + 1LL - s3_pred;
            out.poincare_ok = (N3_pred == static_cast<int64_t>(N3)) ? 1u : 0u;
        }
    } else {
        c[1] = -s1;
        c[2] = -(s2 + c[1] * s1) / 2LL;
        c[3] = -(s3 + c[1] * s2 + c[2] * s1) / 3LL;
        c[4] = q64 * c[2];
        c[5] = q64 * q64 * c[1];
        c[6] = q64 * q64 * q64;
        out.c1 = static_cast<int32_t>(c[1]);
        out.c2 = static_cast<int32_t>(c[2]);
        out.c3 = static_cast<int32_t>(c[3]);

        int64_t e1 = -c[1];
        int64_t e2 = c[2] - 3LL * q64;
        int64_t e3 = -c[3] + 2LL * q64 * c[1];
        int64_t disc3 = e1 * e1 * e2 * e2
                      - 4LL * e2 * e2 * e2
                      - 4LL * e1 * e1 * e1 * e3
                      - 27LL * e3 * e3
                      + 18LL * e1 * e2 * e3;
        int64_t p1 = e1 * e1 - 2LL * e2;
        int64_t p2 = e2 * e2 - 2LL * e1 * e3;
        int64_t p3 = e3 * e3;
        int64_t Y1 = 12LL * q64 - p1;
        int64_t Y2 = 48LL * q64 * q64 - 8LL * q64 * p1 + p2;
        int64_t Y3 = 64LL * q64 * q64 * q64 - 16LL * q64 * q64 * p1 + 4LL * q64 * p2 - p3;
        int64_t ymin = Y1;
        if (Y2 < ymin) ymin = Y2;
        if (Y3 < ymin) ymin = Y3;
        out.disc_H     = disc3;
        out.y_sym_min  = ymin;
        out.weil_rh_ok = (disc3 >= 0LL && Y1 >= 0LL && Y2 >= 0LL && Y3 >= 0LL) ? 1u : 0u;
        {
            // Poincare duality `c_4 = q c_2` + Newton: `s_4 = -c_1 s_3 - c_2 s_2 - c_3 s_1 - 4 q c_2`.
            int64_t s4_pred = -c[1] * s3 - c[2] * s2 - c[3] * s1 - 4LL * q64 * c[2];
            int64_t N4_pred = q64 * q64 * q64 * q64 + 1LL - s4_pred;
            out.poincare_ok = (N4_pred == static_cast<int64_t>(N4)) ? 1u : 0u;
        }
    }

    // Critical-circle Newton-Li trace inequalities `s_n^2 <= 4 g^2 q^n` for `n = 1..8`!
    int64_t s_arr[9];
    s_arr[0] = static_cast<int64_t>(2u * g);
    uint32_t deg_w = 2u * g;
    bool tr_ok = true;
    int64_t q_pow = 1LL;
    int64_t four_g2 = 4LL * static_cast<int64_t>(g) * static_cast<int64_t>(g);
    for (uint32_t n = 1u; n <= 8u; ++n) {
        int64_t acc = 0LL;
        uint32_t kmax = (n < deg_w) ? n : deg_w;
        for (uint32_t k = 1u; k <= kmax; ++k) {
            if (k == n) acc -= static_cast<int64_t>(n) * c[k];
            else acc -= c[k] * s_arr[n - k];
        }
        s_arr[n] = acc;
        q_pow *= q64;
        if (acc * acc > four_g2 * q_pow) tr_ok = false;
    }
    out.trace_bound_ok = tr_ok ? 1u : 0u;
    return out;
}

struct ParamsA3Curves {
    const A3CurveSpec* specs;
    A3CurveCertOut*    out;
};

KERNEL void k_a3b_artin_schreier_weil_rh(ParamsA3Curves p) {
#if !defined(BB_HOST_MAIN)
    uint32_t cid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (cid < A3_N_CURVES) {
        p.out[cid] = certify_artin_schreier_curve(p.specs[cid]);
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Host Multi-Threaded Exact Differential CPU Replay (`BB_HOST_MAIN`)
// ===========================================================================
#if defined(BB_HOST_MAIN)
static void a3_ldlt_single(
    const S512* src_lo, const S512* src_hi, S512* Lo, S512* Hi,
    uint32_t m_tag, A3WeilTwinOut& out_rec)
{
    for (uint32_t i = 0u; i < A3_MAT_ELEM; ++i) {
        Lo[i] = src_lo[i];
        Hi[i] = src_hi[i];
    }
    for (uint32_t k = 0u; k < A3_WEIL_DIM; ++k) out_rec.pivots_lo[k] = s512_zero();
    out_rec.min_pivot_lo   = s512_zero();
    out_rec.max_diag_width = s512_zero();
    out_rec.mat_tag        = m_tag;
    for (uint32_t z = 0u; z < 14u; ++z) out_rec.pad[z] = 0u;

    uint32_t ok = 1u;
    for (uint32_t k = 0u; k < A3_WEIL_DIM; ++k) {
        S512 d0 = Lo[k * A3_WEIL_DIM + k];
        S512 d1 = Hi[k * A3_WEIL_DIM + k];
        if (!s512_is_pos(d0)) { ok = 0u; break; }
        out_rec.pivots_lo[k] = d0;
        if (k == 0u || s512_cmp(d0, out_rec.min_pivot_lo) < 0) out_rec.min_pivot_lo = d0;
        S512 wd = s512_sub(d1, d0);
        if (s512_cmp(wd, out_rec.max_diag_width) > 0) out_rec.max_diag_width = wd;

        for (uint32_t i = k + 1u; i < A3_WEIL_DIM; ++i) {
            S512 l0, l1;
            s512_iv_div_pos(Lo[i * A3_WEIL_DIM + k], Hi[i * A3_WEIL_DIM + k], d0, d1, l0, l1);
            Lo[i * A3_WEIL_DIM + k] = l0;
            Hi[i * A3_WEIL_DIM + k] = l1;
        }
        for (uint32_t i = k + 1u; i < A3_WEIL_DIM; ++i) {
            S512 li0 = Lo[i * A3_WEIL_DIM + k], li1 = Hi[i * A3_WEIL_DIM + k];
            for (uint32_t j = k + 1u; j <= i; ++j) {
                S512 lj0 = Lo[j * A3_WEIL_DIM + k], lj1 = Hi[j * A3_WEIL_DIM + k];
                S512 m0, m1, s0, s1;
                s512_iv_mul_shr192(li0, li1, lj0, lj1, m0, m1);
                s512_iv_mul_shr192(m0, m1, d0, d1, s0, s1);
                Lo[i * A3_WEIL_DIM + j] = s512_sub(Lo[i * A3_WEIL_DIM + j], s1);
                Hi[i * A3_WEIL_DIM + j] = s512_sub(Hi[i * A3_WEIL_DIM + j], s0);
            }
        }
    }
    out_rec.certified_pd = ok;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::fprintf(stderr, "Usage: %s <in_bundle.bin> <out_bundle.bin>\n", argv[0]);
        return 1;
    }
    std::vector<S512> weil_lo(A3_N_MATS * A3_MAT_ELEM);
    std::vector<S512> weil_hi(A3_N_MATS * A3_MAT_ELEM);
    uint32_t mat_tags[A3_N_MATS] = {0u};
    std::vector<A3CurveSpec> specs(A3_N_CURVES);
    {
        FILE* f = std::fopen(argv[1], "rb");
        if (!f) return 2;
        if (std::fread(weil_lo.data(), sizeof(S512), weil_lo.size(), f) != weil_lo.size()) return 3;
        if (std::fread(weil_hi.data(), sizeof(S512), weil_hi.size(), f) != weil_hi.size()) return 4;
        if (std::fread(mat_tags, sizeof(uint32_t), A3_N_MATS, f) != A3_N_MATS) return 5;
        if (std::fread(specs.data(), sizeof(A3CurveSpec), A3_N_CURVES, f) != A3_N_CURVES) return 6;
        std::fclose(f);
    }

    std::vector<A3ElemTwinRecord> sieve_out(A3_U_MAX + 1u);
    sieve_out[0] = {0u, 0u, 0u, 0u, 0, 0, 0u, 0u, 0ULL, 0ULL};
    std::vector<A3WeilTwinOut> weil_out(A3_N_MATS);
    std::vector<A3CurveCertOut> curve_out(A3_N_CURVES);

    uint32_t n_threads = 16u;
    std::vector<std::thread> pool;
    for (uint32_t th = 0u; th < n_threads; ++th) {
        pool.emplace_back([&, th]() {
            for (uint32_t u = 1u + th; u <= A3_U_MAX; u += n_threads) {
                uint32_t deg_u = 0u, irred = 0u, lam_d = 0u, pr_z = 0u, pb_z = 0u;
                int32_t mu_f = 0, mu_n = 0;
                uint64_t s1_f = 0ULL, s1_n = 0ULL;
                factor_f2x_u16(u, deg_u, irred, mu_f, lam_d, s1_f);
                factor_z_u16(u, pr_z, mu_n, pb_z, s1_n);
                A3ElemTwinRecord r;
                r.u               = u;
                r.deg_f2x         = static_cast<uint16_t>(deg_u);
                r.is_irred_f2x    = static_cast<uint8_t>(irred);
                r.is_prime_z      = static_cast<uint8_t>(pr_z);
                r.mu_f2x          = static_cast<int16_t>(mu_f);
                r.mu_z            = static_cast<int16_t>(mu_n);
                r.lambda_deg_f2x  = static_cast<uint16_t>(lam_d);
                r.prime_base_z    = static_cast<uint16_t>(pb_z);
                r.sigma1_norm_f2x = s1_f;
                r.sigma1_z        = s1_n;
                sieve_out[u] = r;
            }
            for (uint32_t m_idx = th; m_idx < A3_N_MATS; m_idx += n_threads) {
                std::vector<S512> wlo(A3_MAT_ELEM), whi(A3_MAT_ELEM);
                a3_ldlt_single(
                    weil_lo.data() + m_idx * A3_MAT_ELEM,
                    weil_hi.data() + m_idx * A3_MAT_ELEM,
                    wlo.data(),
                    whi.data(),
                    mat_tags[m_idx],
                    weil_out[m_idx]
                );
            }
            for (uint32_t cid = th; cid < A3_N_CURVES; cid += n_threads) {
                curve_out[cid] = certify_artin_schreier_curve(specs[cid]);
            }
        });
    }
    for (auto& t : pool) t.join();

    FILE* fout = std::fopen(argv[2], "wb");
    if (!fout) return 7;
    std::fwrite(sieve_out.data(), sizeof(A3ElemTwinRecord), sieve_out.size(), fout);
    std::fwrite(weil_out.data(), sizeof(A3WeilTwinOut), weil_out.size(), fout);
    std::fwrite(curve_out.data(), sizeof(A3CurveCertOut), curve_out.size(), fout);
    std::fclose(fout);
    return 0;
}
#endif
