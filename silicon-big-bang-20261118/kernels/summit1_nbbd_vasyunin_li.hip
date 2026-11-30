// Pure-Silicon Mathematical "Big Bang" — Summit 1 (Epochs 93..96) Kernel Suite
// (`kernels/summit1_nbbd_vasyunin_li.hip`:
//   1. `65,536`-Pair Exact Integer Gauss-Eisenstein, Dedekind-Floor & Carlitz-Apostol
//      Reciprocity Verifier across `{1..256}^2`;
//   2. Freestanding `1024`-Bit `S1024` (`2^-384`, `2048`-Bit Product & `1408`-Bit
//      Shift-Subtract Division) Cooperative Workgroup Interval `LDL^T` Schur
//      Certifier for the Nyman-Beurling-Baez-Duarte `L^2(0, 1)` Squared Distances
//      `d_N^2 = 1 - b_N^T G_N^-1 b_N` across `N in {1, 2, 4, 8, 12, 16, 24, 32, 48, 64}`;
//   3. Freestanding `512`-Bit `S512` (`2^-192`) Formal Power-Series Logarithmic
//      Derivative & Binomial Transform Certifier for the Exact Untruncated Li
//      Coefficients `lambda_1 .. lambda_32` of `zeta(s)` over `Q`).
//
// Zero non-integer types or instructions exist anywhere in this file.
// Mandatory Scope Note: Finite-N Nyman-Beurling-Baez-Duarte distances `d_N^2 > 0`
// and positivity of finitely many Li coefficients `lambda_1 .. lambda_32 > 0` say
// nothing about the zeros of `zeta(s)` over `Q`; literature equivalences remain on
// `paper_inputs` and no route to RH is claimed.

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

static constexpr uint32_t S1_GRID_M    = 256u;
static constexpr uint32_t S1_MAX_DIM   = 65u;              // max `N + 1` for `N = 64`
static constexpr uint32_t S1_MAT_ELEM  = S1_MAX_DIM * S1_MAX_DIM; // 4,225
static constexpr uint32_t S1_N_MATS    = 10u;              // N in {1,2,4,8,12,16,24,32,48,64}
static constexpr uint32_t S1_LI_NMAX   = 32u;              // lambda_1 .. lambda_32

// ===========================================================================
// Part I: `65,536`-Pair Carlitz-Apostol & Dedekind-Floor Reciprocity Grid
// ===========================================================================
DEV uint32_t gcd_u32_s1(uint32_t a, uint32_t b) {
    while (b != 0u) {
        uint32_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

DEV void floor_sums_ab(uint32_t a, uint32_t b, int64_t& f0_sum, int64_t& f1_sum, int64_t& s12_val) {
    f0_sum = 0LL;
    f1_sum = 0LL;
    int64_t raw_saw = 0LL;
    int64_t b64 = static_cast<int64_t>(b);
    for (uint32_t m = 1u; m < b; ++m) {
        uint32_t prod = m * a;
        uint32_t q    = prod / b;
        uint32_t r    = prod % b;
        f0_sum += static_cast<int64_t>(q);
        f1_sum += static_cast<int64_t>(m) * static_cast<int64_t>(q);
        if (r != 0u) {
            raw_saw += (2LL * static_cast<int64_t>(m) - b64) * (2LL * static_cast<int64_t>(r) - b64);
        }
    }
    s12_val = (3LL * raw_saw) / b64;
}

struct S1RecipRowSummary {
    uint32_t coprime_pairs;
    uint32_t gauss_pass;
    uint32_t ded_floor_pass;
    uint32_t carlitz_pass;
    int64_t  carlitz_lhs_sum;
    int64_t  pad;
};
static_assert(sizeof(S1RecipRowSummary) == 32, "S1RecipRowSummary must be 32 bytes");

DEV void eval_s1_recip_pair(
    uint32_t a, uint32_t b,
    uint32_t& cop, uint32_t& g_ok, uint32_t& df_ok, uint32_t& c_ok, int64_t& c_lhs)
{
    if (gcd_u32_s1(a, b) != 1u) {
        cop = 0u; g_ok = 0u; df_ok = 0u; c_ok = 0u; c_lhs = 0LL;
        return;
    }
    cop = 1u;
    int64_t f0_ab = 0LL, f1_ab = 0LL, s12_ab = 0LL;
    int64_t f0_ba = 0LL, f1_ba = 0LL, s12_ba = 0LL;
    floor_sums_ab(a, b, f0_ab, f1_ab, s12_ab);
    floor_sums_ab(b, a, f0_ba, f1_ba, s12_ba);
    (void)s12_ba;

    int64_t a64 = static_cast<int64_t>(a);
    int64_t b64 = static_cast<int64_t>(b);

    // 1. Gauss Lattice-Triangle Law: `sum floor(m*a/b) + sum floor(n*b/a) == (a - 1)*(b - 1)`
    g_ok = ((f0_ab + f0_ba) == (a64 - 1LL) * (b64 - 1LL)) ? 1u : 0u;

    // 2. Dedekind-Floor Bridge: `S_12(a, b) + 12 * sum_{m=1}^{b-1} m * floor(m*a/b) == (b - 1)*(4*a*b - 2*a - 3*b)`
    int64_t df_lhs = s12_ab + 12LL * f1_ab;
    int64_t df_rhs = (b64 - 1LL) * (4LL * a64 * b64 - 2LL * a64 - 3LL * b64);
    df_ok = (df_lhs == df_rhs) ? 1u : 0u;

    // 3. Carlitz-Apostol Floor-Moment Reciprocity:
    //    `12*a*sum m*floor(m*a/b) + 12*b*sum n*floor(n*b/a) == (a - 1)*(b - 1)*(8*a*b - a - b - 1)`
    c_lhs = 12LL * a64 * f1_ab + 12LL * b64 * f1_ba;
    int64_t c_rhs = (a64 - 1LL) * (b64 - 1LL) * (8LL * a64 * b64 - a64 - b64 - 1LL);
    c_ok = (c_lhs == c_rhs) ? 1u : 0u;
}

struct ParamsS1Recip {
    S1RecipRowSummary* rows;
};

KERNEL void k_s1a_carlitz_vasyunin_grid(ParamsS1Recip p) {
#if !defined(BB_HOST_MAIN)
    __shared__ uint32_t sh_cop[256];
    __shared__ uint32_t sh_g[256];
    __shared__ uint32_t sh_df[256];
    __shared__ uint32_t sh_c[256];
    __shared__ int64_t  sh_lhs[256];

    uint32_t bid = __builtin_amdgcn_workgroup_id_x();
    uint32_t tid = __builtin_amdgcn_workitem_id_x();
    if (bid >= S1_GRID_M) return;

    uint32_t cop = 0u, g_ok = 0u, df_ok = 0u, c_ok = 0u;
    int64_t c_lhs = 0LL;
    eval_s1_recip_pair(bid + 1u, tid + 1u, cop, g_ok, df_ok, c_ok, c_lhs);
    sh_cop[tid] = cop;
    sh_g[tid]   = g_ok;
    sh_df[tid]  = df_ok;
    sh_c[tid]   = c_ok;
    sh_lhs[tid] = c_lhs;
    BB_SYNC();

    if (tid == 0u) {
        S1RecipRowSummary rs = {0u, 0u, 0u, 0u, 0LL, 0LL};
        for (uint32_t i = 0u; i < 256u; ++i) {
            rs.coprime_pairs   += sh_cop[i];
            rs.gauss_pass      += sh_g[i];
            rs.ded_floor_pass  += sh_df[i];
            rs.carlitz_pass    += sh_c[i];
            rs.carlitz_lhs_sum += sh_lhs[i];
        }
        p.rows[bid] = rs;
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Part II: Freestanding `1024`-Bit `S1024` (`2^-384`) NBBD Augmented `LDL^T`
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

// Raw two's-complement negation (no flag): only for unsigned-magnitude use.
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

DEV S1024 s1024_abs_u(const S1024& a) { return s1024_is_neg(a) ? s1024_neg_raw(a) : a; }

DEV int s1024_cmp(const S1024& a, const S1024& b) {
    bool na = s1024_is_neg(a), nb = s1024_is_neg(b);
    if (na != nb) return na ? -1 : 1;
    for (int i = 15; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

DEV void mul64_u128_s1(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) {
    uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32u;
    uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32u;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    lo = (p00 & 0xFFFFFFFFULL) | (mid << 32u);
    hi = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
}

DEV U2048 u1024_mul_u2048(const S1024& a, const S1024& b) {
    U2048 p;
    for (uint32_t k = 0u; k < 32u; ++k) p.w[k] = 0ULL;
    for (uint32_t i = 0u; i < 16u; ++i) {
        uint64_t carry = 0ULL;
        for (uint32_t j = 0u; j < 16u; ++j) {
            uint64_t lo, hi;
            mul64_u128_s1(a.w[i], b.w[j], lo, hi);
            uint64_t s1 = p.w[i + j] + lo;
            uint64_t c1 = (s1 < p.w[i + j]) ? 1ULL : 0ULL;
            uint64_t s2 = s1 + carry;
            uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
            p.w[i + j] = s2;
            carry = hi + c1 + c2;
        }
        p.w[i + 16u] += carry;
    }
    return p;
}

// `p` is an unsigned `2048`-bit magnitude: after `>> 384` it must fit below `2^1023`
// (bits `1407..2047` of `p` all zero); otherwise `*ovf` is set.
DEV void s1024_mul_fc_shr384(uint32_t* ovf, const S1024& a, const S1024& b, S1024& fl, S1024& cl) {
    bool neg = s1024_is_neg(a) ^ s1024_is_neg(b);
    U2048 p = u1024_mul_u2048(s1024_abs_u(a), s1024_abs_u(b));
    S1024 q;
    for (uint32_t i = 0u; i < 16u; ++i) q.w[i] = p.w[i + 6u];
    if ((p.w[21] >> 63u) != 0ULL) s1024_flag_ovf(ovf);
    for (uint32_t k = 22u; k < 32u; ++k) {
        if (p.w[k] != 0ULL) { s1024_flag_ovf(ovf); break; }
    }
    bool rem = (p.w[0] | p.w[1] | p.w[2] | p.w[3] | p.w[4] | p.w[5]) != 0ULL;
    S1024 ulp = s1024_zero(); ulp.w[0] = 1ULL;
    if (!neg) {
        fl = q;
        cl = rem ? s1024_add(ovf, q, ulp) : q;
    } else {
        cl = s1024_neg(ovf, q);
        fl = rem ? s1024_neg(ovf, s1024_add(ovf, q, ulp)) : cl;
    }
}

DEV void s1024_iv_mul_shr384(
    uint32_t* ovf,
    const S1024& a0, const S1024& a1,
    const S1024& b0, const S1024& b1,
    S1024& out0, S1024& out1)
{
    S1024 fl[4], cl[4];
    s1024_mul_fc_shr384(ovf, a0, b0, fl[0], cl[0]);
    s1024_mul_fc_shr384(ovf, a0, b1, fl[1], cl[1]);
    s1024_mul_fc_shr384(ovf, a1, b0, fl[2], cl[2]);
    s1024_mul_fc_shr384(ovf, a1, b1, fl[3], cl[3]);
    out0 = fl[0]; out1 = cl[0];
    for (uint32_t k = 1u; k < 4u; ++k) {
        if (s1024_cmp(fl[k], out0) < 0) out0 = fl[k];
        if (s1024_cmp(cl[k], out1) > 0) out1 = cl[k];
    }
}

// `1408`-bit (`22`-limb) unsigned shift-subtract division `(ua << 384) / ud`
DEV void u1024_shl384_div_fc(uint32_t* ovf, const S1024& ua, const S1024& ud, S1024& q_fl, bool& has_rem) {
    uint64_t num[22];
    for (uint32_t i = 0u; i < 6u; ++i) num[i] = 0ULL;
    for (uint32_t i = 0u; i < 16u; ++i) num[i + 6u] = ua.w[i];

    S1024 rem = s1024_zero();
    q_fl      = s1024_zero();
    for (int bit = 1407; bit >= 0; --bit) {
        uint32_t limb = static_cast<uint32_t>(bit) >> 6u;
        uint32_t off  = static_cast<uint32_t>(bit) & 63u;
        uint64_t in_b = (num[limb] >> off) & 1ULL;
        for (int k = 15; k >= 1; --k) {
            rem.w[k] = (rem.w[k] << 1u) | (rem.w[k - 1] >> 63u);
        }
        rem.w[0] = (rem.w[0] << 1u) | in_b;

        bool ge = true;
        for (int k = 15; k >= 0; --k) {
            if (rem.w[k] != ud.w[k]) {
                ge = (rem.w[k] > ud.w[k]);
                break;
            }
        }
        if (ge) {
            uint64_t brw = 0ULL;
            for (uint32_t k = 0u; k < 16u; ++k) {
                uint64_t sub1 = rem.w[k] - ud.w[k];
                uint64_t b1   = (rem.w[k] < ud.w[k]) ? 1ULL : 0ULL;
                uint64_t sub2 = sub1 - brw;
                uint64_t b2   = (sub1 < brw) ? 1ULL : 0ULL;
                rem.w[k] = sub2;
                brw = b1 | b2;
            }
            if (bit < 1024) {
                q_fl.w[limb] |= (1ULL << off);
            } else {
                s1024_flag_ovf(ovf);
            }
        }
    }
    if (s1024_is_neg(q_fl)) s1024_flag_ovf(ovf);  // quotient magnitude must fit signed 1024 bits
    has_rem = !s1024_is_zero(rem);
}

DEV S1024 s1024_div_shl384_floor(uint32_t* ovf, const S1024& a, const S1024& d) {
    bool neg = s1024_is_neg(a);
    S1024 q; bool rem = false;
    u1024_shl384_div_fc(ovf, s1024_abs_u(a), d, q, rem);
    S1024 ulp = s1024_zero(); ulp.w[0] = 1ULL;
    if (!neg) return q;
    return rem ? s1024_neg(ovf, s1024_add(ovf, q, ulp)) : s1024_neg(ovf, q);
}

DEV S1024 s1024_div_shl384_ceil(uint32_t* ovf, const S1024& a, const S1024& d) {
    bool neg = s1024_is_neg(a);
    S1024 q; bool rem = false;
    u1024_shl384_div_fc(ovf, s1024_abs_u(a), d, q, rem);
    S1024 ulp = s1024_zero(); ulp.w[0] = 1ULL;
    if (!neg) return rem ? s1024_add(ovf, q, ulp) : q;
    return s1024_neg(ovf, q);
}

DEV void s1024_iv_div_pos(
    uint32_t* ovf,
    const S1024& a0, const S1024& a1,
    const S1024& d0, const S1024& d1,
    S1024& out0, S1024& out1)
{
    out0 = s1024_div_shl384_floor(ovf, a0, s1024_is_neg(a0) ? d0 : d1);
    out1 = s1024_div_shl384_ceil(ovf, a1, s1024_is_neg(a1) ? d1 : d0);
}

struct S1NBBDOut {
    S1024    pivots_lo[S1_MAX_DIM];
    S1024    d2_lo;          // terminal Schur pivot lower bound = certified `d_N^2` lower bound!
    S1024    d2_hi;          // terminal Schur pivot upper bound = certified `d_N^2` upper bound!
    S1024    min_gram_piv;   // min pivot of `G_N` (`0..N-1`)
    S1024    max_diag_width;
    uint32_t dim_N;          // `N` (`dim == N + 1`)
    uint32_t certified_pd;   // 1 iff all `N + 1` pivots `> 0` AND `d2_hi < 1`!
    uint32_t pad[30];
};
static_assert(sizeof(S1NBBDOut) == 8960, "S1NBBDOut must be 8960 bytes");

struct ParamsS1NBBD {
    const S1024* mat_lo;
    const S1024* mat_hi;
    S1024*       work_lo;
    S1024*       work_hi;
    const uint32_t* dims_N;
    S1NBBDOut*   out;
};

KERNEL void k_s1a_s1024_nbbd_schur_ldlt(ParamsS1NBBD p) {
#if !defined(BB_HOST_MAIN)
    __shared__ S1024 sh_d0;
    __shared__ S1024 sh_d1;
    __shared__ uint32_t sh_ok;
    __shared__ uint32_t sh_ovf;
    uint32_t* ovf = &sh_ovf;

    uint32_t m_idx = __builtin_amdgcn_workgroup_id_x();
    uint32_t tid   = __builtin_amdgcn_workitem_id_x();
    if (m_idx >= S1_N_MATS) return;

    uint32_t N   = p.dims_N[m_idx];
    uint32_t dim = N + 1u;
    const S1024* src_lo = p.mat_lo + m_idx * S1_MAT_ELEM;
    const S1024* src_hi = p.mat_hi + m_idx * S1_MAT_ELEM;
    S1024* Lo           = p.work_lo + m_idx * S1_MAT_ELEM;
    S1024* Hi           = p.work_hi + m_idx * S1_MAT_ELEM;

    for (uint32_t idx = tid; idx < S1_MAT_ELEM; idx += 256u) {
        Lo[idx] = src_lo[idx];
        Hi[idx] = src_hi[idx];
    }
    if (tid == 0u) {
        sh_ok = 1u;
        sh_ovf = 0u;
        for (uint32_t k = 0u; k < S1_MAX_DIM; ++k) p.out[m_idx].pivots_lo[k] = s1024_zero();
        p.out[m_idx].d2_lo          = s1024_zero();
        p.out[m_idx].d2_hi          = s1024_zero();
        p.out[m_idx].min_gram_piv   = s1024_zero();
        p.out[m_idx].max_diag_width = s1024_zero();
        p.out[m_idx].dim_N          = N;
        for (uint32_t z = 0u; z < 30u; ++z) p.out[m_idx].pad[z] = 0u;
    }
    BB_SYNC();

    for (uint32_t k = 0u; k < dim; ++k) {
        if (tid == 0u) {
            S1024 d0 = Lo[k * S1_MAX_DIM + k];
            S1024 d1 = Hi[k * S1_MAX_DIM + k];
            sh_d0 = d0;
            sh_d1 = d1;
            if (__atomic_load_n(ovf, __ATOMIC_RELAXED) != 0u || !s1024_is_pos(d0)) {
                sh_ok = 0u;
            } else {
                p.out[m_idx].pivots_lo[k] = d0;
                if (k < N) {
                    if (k == 0u || s1024_cmp(d0, p.out[m_idx].min_gram_piv) < 0) {
                        p.out[m_idx].min_gram_piv = d0;
                    }
                } else {
                    p.out[m_idx].d2_lo = d0;
                    p.out[m_idx].d2_hi = d1;
                    S1024 one_s1024 = s1024_zero();
                    one_s1024.w[6] = 1ULL;
                    if (s1024_cmp(d1, one_s1024) >= 0) sh_ok = 0u;
                }
                S1024 wd = s1024_sub(ovf, d1, d0);
                if (s1024_cmp(wd, p.out[m_idx].max_diag_width) > 0) {
                    p.out[m_idx].max_diag_width = wd;
                }
            }
        }
        BB_SYNC();
        if (sh_ok == 0u || k + 1u == dim) break;

        for (uint32_t i = k + 1u + tid; i < dim; i += 256u) {
            S1024 l0, l1;
            s1024_iv_div_pos(ovf, Lo[i * S1_MAX_DIM + k], Hi[i * S1_MAX_DIM + k], sh_d0, sh_d1, l0, l1);
            Lo[i * S1_MAX_DIM + k] = l0;
            Hi[i * S1_MAX_DIM + k] = l1;
        }
        BB_SYNC();

        uint32_t rem_dim = dim - (k + 1u);
        uint32_t n_pairs = rem_dim * rem_dim;
        for (uint32_t pid = tid; pid < n_pairs; pid += 256u) {
            uint32_t i = (k + 1u) + (pid / rem_dim);
            uint32_t j = (k + 1u) + (pid % rem_dim);
            if (j > i) continue;
            S1024 li0 = Lo[i * S1_MAX_DIM + k], li1 = Hi[i * S1_MAX_DIM + k];
            S1024 lj0 = Lo[j * S1_MAX_DIM + k], lj1 = Hi[j * S1_MAX_DIM + k];
            S1024 m0, m1, s0, s1;
            s1024_iv_mul_shr384(ovf, li0, li1, lj0, lj1, m0, m1);
            s1024_iv_mul_shr384(ovf, m0, m1, sh_d0, sh_d1, s0, s1);
            Lo[i * S1_MAX_DIM + j] = s1024_sub(ovf, Lo[i * S1_MAX_DIM + j], s1);
            Hi[i * S1_MAX_DIM + j] = s1024_sub(ovf, Hi[i * S1_MAX_DIM + j], s0);
        }
        BB_SYNC();
    }
    if (tid == 0u) {
        uint32_t o = __atomic_load_n(ovf, __ATOMIC_RELAXED);
        p.out[m_idx].pad[0] = o;  // sticky signed-1024 overflow flag (host requires 0)
        p.out[m_idx].certified_pd = (sh_ok != 0u && o == 0u) ? 1u : 0u;
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Part III: Freestanding `512`-Bit `S512` (`2^-192`) Exact Li `lambda_1..32`
// ===========================================================================
struct S512 {
    uint64_t w[8];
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

DEV void s512_flag_ovf(uint32_t* ovf) {
    if (ovf != nullptr) __atomic_store_n(ovf, 1u, __ATOMIC_RELAXED);
}

// Signed 512-bit add; sets the sticky flag `*ovf = 1` on two's-complement wraparound.
DEV S512 s512_add(uint32_t* ovf, const S512& a, const S512& b) {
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
    bool na = (a.w[7] >> 63u) != 0ULL, nb = (b.w[7] >> 63u) != 0ULL, nr = (r.w[7] >> 63u) != 0ULL;
    if (na == nb && nr != na) s512_flag_ovf(ovf);
    return r;
}

DEV S512 s512_neg_raw(const S512& a) {
    uint64_t c = 1ULL;
    S512 r;
    for (uint32_t i = 0u; i < 8u; ++i) {
        uint64_t inv = ~a.w[i];
        uint64_t s = inv + c;
        c = (s < inv) ? 1ULL : 0ULL;
        r.w[i] = s;
    }
    return r;
}

DEV S512 s512_neg(uint32_t* ovf, const S512& a) {
    S512 r = s512_neg_raw(a);
    if (((a.w[7] >> 63u) != 0ULL) && ((r.w[7] >> 63u) != 0ULL)) s512_flag_ovf(ovf);
    return r;
}

DEV S512 s512_sub(uint32_t* ovf, const S512& a, const S512& b) {
    return s512_add(ovf, a, s512_neg(ovf, b));
}

DEV S512 s512_abs_u(const S512& a) { return s512_is_neg(a) ? s512_neg_raw(a) : a; }

DEV int s512_cmp(const S512& a, const S512& b) {
    bool na = s512_is_neg(a), nb = s512_is_neg(b);
    if (na != nb) return na ? -1 : 1;
    for (int i = 7; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

DEV S512 s512_mul_u64(uint32_t* ovf, const S512& a, uint64_t m) {
    S512 acc = s512_zero();
    S512 cur = a;
    uint64_t v = m;
    while (v != 0ULL) {
        if ((v & 1ULL) != 0ULL) acc = s512_add(ovf, acc, cur);
        v >>= 1u;
        if (v != 0ULL) cur = s512_add(ovf, cur, cur);
    }
    return acc;
}

DEV U1024 u512_mul_u1024_s1(const S512& a, const S512& b) {
    U1024 p;
    for (uint32_t k = 0u; k < 16u; ++k) p.w[k] = 0ULL;
    for (uint32_t i = 0u; i < 8u; ++i) {
        uint64_t carry = 0ULL;
        for (uint32_t j = 0u; j < 8u; ++j) {
            uint64_t lo, hi;
            mul64_u128_s1(a.w[i], b.w[j], lo, hi);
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

// Unsigned magnitude `p` (`1024` bits) after `>> 192` must fit below `2^511`; otherwise `*ovf` is set.
DEV void s512_mul_fc_shr192(uint32_t* ovf, const S512& a, const S512& b, S512& fl, S512& cl) {
    bool neg = s512_is_neg(a) ^ s512_is_neg(b);
    U1024 p = u512_mul_u1024_s1(s512_abs_u(a), s512_abs_u(b));
    S512 q;
    for (uint32_t i = 0u; i < 8u; ++i) q.w[i] = p.w[i + 3u];
    if ((p.w[10] >> 63u) != 0ULL) s512_flag_ovf(ovf);
    for (uint32_t k = 11u; k < 16u; ++k) {
        if (p.w[k] != 0ULL) { s512_flag_ovf(ovf); break; }
    }
    bool rem = (p.w[0] | p.w[1] | p.w[2]) != 0ULL;
    S512 ulp = s512_zero(); ulp.w[0] = 1ULL;
    if (!neg) {
        fl = q;
        cl = rem ? s512_add(ovf, q, ulp) : q;
    } else {
        cl = s512_neg(ovf, q);
        fl = rem ? s512_neg(ovf, s512_add(ovf, q, ulp)) : cl;
    }
}

DEV void s512_iv_mul_shr192(
    uint32_t* ovf,
    const S512& a0, const S512& a1,
    const S512& b0, const S512& b1,
    S512& out0, S512& out1)
{
    S512 fl[4], cl[4];
    s512_mul_fc_shr192(ovf, a0, b0, fl[0], cl[0]);
    s512_mul_fc_shr192(ovf, a0, b1, fl[1], cl[1]);
    s512_mul_fc_shr192(ovf, a1, b0, fl[2], cl[2]);
    s512_mul_fc_shr192(ovf, a1, b1, fl[3], cl[3]);
    out0 = fl[0]; out1 = cl[0];
    for (uint32_t k = 1u; k < 4u; ++k) {
        if (s512_cmp(fl[k], out0) < 0) out0 = fl[k];
        if (s512_cmp(cl[k], out1) > 0) out1 = cl[k];
    }
}

struct S1LiRecord {
    S512     li_lo;
    S512     li_hi;
    uint32_t n;
    uint32_t certified_pos;
    uint64_t pad[3];
};
static_assert(sizeof(S1LiRecord) == 160, "S1LiRecord must be 160 bytes");

DEV void compute_li32_from_taylor(
    uint32_t* ovf,
    const S512* a_lo, const S512* a_hi,       // `33` coeffs `a_0..a_32` of `w * zeta(1 + w)` (`a_0 == 1`)
    const S512* arch_lo, const S512* arch_hi, // `32` coeffs `arch_0..arch_31` of `-ln(pi)/2 + psi((3+w)/2)/2`
    S1LiRecord* out)                          // `32` records (`n = 1..32`)
{
    // 1. Formal power-series logarithmic derivative `d_k = (k + 1)*a_{k+1} - sum_{j=0}^{k-1} d_j * a_{k-j}`
    S512 d_lo[S1_LI_NMAX];
    S512 d_hi[S1_LI_NMAX];
    S512 g_lo[S1_LI_NMAX];
    S512 g_hi[S1_LI_NMAX];

    for (uint32_t k = 0u; k < S1_LI_NMAX; ++k) {
        S512 cur_lo = s512_mul_u64(ovf, a_lo[k + 1u], static_cast<uint64_t>(k + 1u));
        S512 cur_hi = s512_mul_u64(ovf, a_hi[k + 1u], static_cast<uint64_t>(k + 1u));
        for (uint32_t j = 0u; j < k; ++j) {
            S512 p0, p1;
            s512_iv_mul_shr192(ovf, d_lo[j], d_hi[j], a_lo[k - j], a_hi[k - j], p0, p1);
            cur_lo = s512_sub(ovf, cur_lo, p1);
            cur_hi = s512_sub(ovf, cur_hi, p0);
        }
        d_lo[k] = cur_lo;
        d_hi[k] = cur_hi;
        g_lo[k] = s512_add(ovf, cur_lo, arch_lo[k]);
        g_hi[k] = s512_add(ovf, cur_hi, arch_hi[k]);
    }

    // 2. Exact Pascal triangle `C(n, k)` for `1 <= k <= n <= 32` (`<= 2^32`, fits in `uint64_t`)
    uint64_t binom[33][33];
    for (uint32_t n = 0u; n <= S1_LI_NMAX; ++n) {
        for (uint32_t k = 0u; k <= S1_LI_NMAX; ++k) binom[n][k] = 0ULL;
        binom[n][0] = 1ULL;
        for (uint32_t k = 1u; k <= n; ++k) {
            binom[n][k] = binom[n - 1u][k - 1u] + binom[n - 1u][k];
        }
    }

    // 3. `lambda_n = sum_{k=1}^n C(n, k) * g_{k - 1}`
    for (uint32_t n = 1u; n <= S1_LI_NMAX; ++n) {
        S512 slo = s512_zero();
        S512 shi = s512_zero();
        for (uint32_t k = 1u; k <= n; ++k) {
            uint64_t cnk = binom[n][k];
            slo = s512_add(ovf, slo, s512_mul_u64(ovf, g_lo[k - 1u], cnk));
            shi = s512_add(ovf, shi, s512_mul_u64(ovf, g_hi[k - 1u], cnk));
        }
        S1LiRecord rec;
        rec.li_lo         = slo;
        rec.li_hi         = shi;
        rec.n             = n;
        rec.certified_pos = s512_is_pos(slo) ? 1u : 0u;
        rec.pad[0] = 0ULL; rec.pad[1] = 0ULL; rec.pad[2] = 0ULL;
        out[n - 1u] = rec;
    }
    // Fail closed: any sticky signed-512 overflow voids every record (host requires `pad[0] == 0`).
    uint32_t o = __atomic_load_n(ovf, __ATOMIC_RELAXED);
    for (uint32_t n = 0u; n < S1_LI_NMAX; ++n) {
        out[n].pad[0] = static_cast<uint64_t>(o);
        if (o != 0u) out[n].certified_pos = 0u;
    }
}

struct ParamsS1Li {
    const S512* a_lo;
    const S512* a_hi;
    const S512* arch_lo;
    const S512* arch_hi;
    S1LiRecord* out;
};

KERNEL void k_s1a_s512_exact_li32_certifier(ParamsS1Li p) {
#if !defined(BB_HOST_MAIN)
    if (__builtin_amdgcn_workgroup_id_x() == 0u && __builtin_amdgcn_workitem_id_x() == 0u) {
        uint32_t ovf_v = 0u;
        compute_li32_from_taylor(&ovf_v, p.a_lo, p.a_hi, p.arch_lo, p.arch_hi, p.out);
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Host Multi-Threaded Exact Differential CPU Replay (`BB_HOST_MAIN`)
// ===========================================================================
#if defined(BB_HOST_MAIN)
static void s1_nbbd_ldlt_single(
    const S1024* src_lo, const S1024* src_hi, S1024* Lo, S1024* Hi,
    uint32_t N, S1NBBDOut& out_rec)
{
    uint32_t dim = N + 1u;
    for (uint32_t i = 0u; i < S1_MAT_ELEM; ++i) {
        Lo[i] = src_lo[i];
        Hi[i] = src_hi[i];
    }
    for (uint32_t k = 0u; k < S1_MAX_DIM; ++k) out_rec.pivots_lo[k] = s1024_zero();
    out_rec.d2_lo          = s1024_zero();
    out_rec.d2_hi          = s1024_zero();
    out_rec.min_gram_piv   = s1024_zero();
    out_rec.max_diag_width = s1024_zero();
    out_rec.dim_N          = N;
    for (uint32_t z = 0u; z < 30u; ++z) out_rec.pad[z] = 0u;

    uint32_t ovf_v = 0u;
    uint32_t* ovf = &ovf_v;
    uint32_t ok = 1u;
    for (uint32_t k = 0u; k < dim; ++k) {
        S1024 d0 = Lo[k * S1_MAX_DIM + k];
        S1024 d1 = Hi[k * S1_MAX_DIM + k];
        if (ovf_v != 0u || !s1024_is_pos(d0)) { ok = 0u; break; }
        out_rec.pivots_lo[k] = d0;
        if (k < N) {
            if (k == 0u || s1024_cmp(d0, out_rec.min_gram_piv) < 0) out_rec.min_gram_piv = d0;
        } else {
            out_rec.d2_lo = d0;
            out_rec.d2_hi = d1;
            S1024 one_s1024 = s1024_zero();
            one_s1024.w[6] = 1ULL;
            if (s1024_cmp(d1, one_s1024) >= 0) { ok = 0u; break; }
        }
        S1024 wd = s1024_sub(ovf, d1, d0);
        if (s1024_cmp(wd, out_rec.max_diag_width) > 0) out_rec.max_diag_width = wd;
        if (k + 1u == dim) break;

        for (uint32_t i = k + 1u; i < dim; ++i) {
            S1024 l0, l1;
            s1024_iv_div_pos(ovf, Lo[i * S1_MAX_DIM + k], Hi[i * S1_MAX_DIM + k], d0, d1, l0, l1);
            Lo[i * S1_MAX_DIM + k] = l0;
            Hi[i * S1_MAX_DIM + k] = l1;
        }
        for (uint32_t i = k + 1u; i < dim; ++i) {
            S1024 li0 = Lo[i * S1_MAX_DIM + k], li1 = Hi[i * S1_MAX_DIM + k];
            for (uint32_t j = k + 1u; j <= i; ++j) {
                S1024 lj0 = Lo[j * S1_MAX_DIM + k], lj1 = Hi[j * S1_MAX_DIM + k];
                S1024 m0, m1, s0, s1;
                s1024_iv_mul_shr384(ovf, li0, li1, lj0, lj1, m0, m1);
                s1024_iv_mul_shr384(ovf, m0, m1, d0, d1, s0, s1);
                Lo[i * S1_MAX_DIM + j] = s1024_sub(ovf, Lo[i * S1_MAX_DIM + j], s1);
                Hi[i * S1_MAX_DIM + j] = s1024_sub(ovf, Hi[i * S1_MAX_DIM + j], s0);
            }
        }
    }
    out_rec.pad[0] = ovf_v;
    out_rec.certified_pd = (ok != 0u && ovf_v == 0u) ? 1u : 0u;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::fprintf(stderr, "Usage: %s <in_bundle.bin> <out_bundle.bin>\n", argv[0]);
        return 1;
    }
    std::vector<S1024> mat_lo(S1_N_MATS * S1_MAT_ELEM);
    std::vector<S1024> mat_hi(S1_N_MATS * S1_MAT_ELEM);
    uint32_t dims_N[S1_N_MATS] = {0u};
    std::vector<S512> a_lo(S1_LI_NMAX + 1u), a_hi(S1_LI_NMAX + 1u);
    std::vector<S512> arch_lo(S1_LI_NMAX), arch_hi(S1_LI_NMAX);
    {
        FILE* f = std::fopen(argv[1], "rb");
        if (!f) return 2;
        if (std::fread(mat_lo.data(), sizeof(S1024), mat_lo.size(), f) != mat_lo.size()) return 3;
        if (std::fread(mat_hi.data(), sizeof(S1024), mat_hi.size(), f) != mat_hi.size()) return 4;
        if (std::fread(dims_N, sizeof(uint32_t), S1_N_MATS, f) != S1_N_MATS) return 5;
        if (std::fread(a_lo.data(), sizeof(S512), a_lo.size(), f) != a_lo.size()) return 6;
        if (std::fread(a_hi.data(), sizeof(S512), a_hi.size(), f) != a_hi.size()) return 7;
        if (std::fread(arch_lo.data(), sizeof(S512), arch_lo.size(), f) != arch_lo.size()) return 8;
        if (std::fread(arch_hi.data(), sizeof(S512), arch_hi.size(), f) != arch_hi.size()) return 9;
        std::fclose(f);
    }

    std::vector<S1RecipRowSummary> recip_rows(S1_GRID_M);
    std::vector<S1NBBDOut> nbbd_out(S1_N_MATS);
    std::vector<S1LiRecord> li_out(S1_LI_NMAX);

    uint32_t n_threads = 16u;
    std::vector<std::thread> pool;
    for (uint32_t th = 0u; th < n_threads; ++th) {
        pool.emplace_back([&, th]() {
            for (uint32_t a_idx = th; a_idx < S1_GRID_M; a_idx += n_threads) {
                S1RecipRowSummary rs = {0u, 0u, 0u, 0u, 0LL, 0LL};
                for (uint32_t b = 1u; b <= 256u; ++b) {
                    uint32_t cop = 0u, g_ok = 0u, df_ok = 0u, c_ok = 0u;
                    int64_t c_lhs = 0LL;
                    eval_s1_recip_pair(a_idx + 1u, b, cop, g_ok, df_ok, c_ok, c_lhs);
                    rs.coprime_pairs   += cop;
                    rs.gauss_pass      += g_ok;
                    rs.ded_floor_pass  += df_ok;
                    rs.carlitz_pass    += c_ok;
                    rs.carlitz_lhs_sum += c_lhs;
                }
                recip_rows[a_idx] = rs;
            }
            for (uint32_t m_idx = th; m_idx < S1_N_MATS; m_idx += n_threads) {
                std::vector<S1024> wlo(S1_MAT_ELEM), whi(S1_MAT_ELEM);
                s1_nbbd_ldlt_single(
                    mat_lo.data() + m_idx * S1_MAT_ELEM,
                    mat_hi.data() + m_idx * S1_MAT_ELEM,
                    wlo.data(),
                    whi.data(),
                    dims_N[m_idx],
                    nbbd_out[m_idx]
                );
            }
        });
    }
    for (auto& t : pool) t.join();

    uint32_t li_ovf_v = 0u;
    compute_li32_from_taylor(&li_ovf_v, a_lo.data(), a_hi.data(), arch_lo.data(), arch_hi.data(), li_out.data());

    FILE* fout = std::fopen(argv[2], "wb");
    if (!fout) return 10;
    std::fwrite(recip_rows.data(), sizeof(S1RecipRowSummary), recip_rows.size(), fout);
    std::fwrite(nbbd_out.data(), sizeof(S1NBBDOut), nbbd_out.size(), fout);
    std::fwrite(li_out.data(), sizeof(S1LiRecord), li_out.size(), fout);
    std::fclose(fout);
    return 0;
}
#endif
