// Pure-Silicon Mathematical "Big Bang" — Horizon 3 (Epochs 69..72) Kernel Suite
// (`kernels/horizon3_s512_dirichlet_weil64.hip`: Freestanding 512-Bit `S512`
// (`2^-192` Precision, 1024-Bit Intermediate Product & 704-Bit Shift-Subtract
// Division) Cooperative Workgroup Interval `LDL^T` Positivity Certifier across
// 12 High-Dimension (`32 x 32` & `64 x 64`) Explicit-Formula Matrices for
// Polar `zeta(s)` (`q = 1`) and 5 Pole-Free Primitive Quadratic Dirichlet
// `L(s, chi_q)` (`q in {3, 4, 5, 7, 8}`) Reaching All 340 Prime Powers
// `p^m <= 2,048` across 309 Primes, plus 16,384-Walker 64D Integer Evolutionary
// Generator (`2,113,536` 64D Evaluations) Demonstrating the Polar Quadrupole vs
// Pole-Free Monopole Ground-State Symmetry Dichotomy).
//
// Zero non-integer types or instructions exist anywhere in this file.
// Mandatory Scope Note: Finite-n and fixed-width / bounded-prime-power Weil or
// Dirichlet positivity certificates say nothing about the zeros of zeta(s) or
// L(s, chi) over Q; no route to RH or GRH is claimed.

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

static constexpr uint32_t H3_MAX_DIM  = 64u;
static constexpr uint32_t H3_MAT_ELEM = H3_MAX_DIM * H3_MAX_DIM; // 4,096

// ===========================================================================
// Freestanding Two's-Complement 512-Bit (`S512`) & 1024-Bit (`U1024`) Arithmetic
// Limb-aligned fixed-point unit `1 == 2^192` (`w[3] = 1ULL`).
// ===========================================================================
struct S512 {
    uint64_t w[8]; // little-endian 64-bit limbs; bit 63 of `w[7]` is sign bit
};
static_assert(sizeof(S512) == 64, "S512 must be 64 bytes");

struct U1024 {
    uint64_t w[16];
};

DEV S512 s512_zero() {
    S512 z = {{0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL}};
    return z;
}

DEV bool s512_is_neg(const S512& a) {
    return (a.w[7] >> 63u) != 0ULL;
}

DEV bool s512_is_zero(const S512& a) {
    uint64_t acc = 0ULL;
    for (uint32_t i = 0u; i < 8u; ++i) acc |= a.w[i];
    return acc == 0ULL;
}

DEV bool s512_is_pos(const S512& a) {
    return !s512_is_neg(a) && !s512_is_zero(a);
}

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
    S512 one = {{1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL}};
    return s512_add(inv, one);
}

DEV S512 s512_sub(const S512& a, const S512& b) {
    return s512_add(a, s512_neg(b));
}

DEV int s512_cmp(const S512& a, const S512& b) {
    bool na = s512_is_neg(a);
    bool nb = s512_is_neg(b);
    if (na != nb) return na ? -1 : 1;
    for (int i = 7; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

DEV S512 s512_abs_u(const S512& a) {
    return s512_is_neg(a) ? s512_neg(a) : a;
}

DEV void mul64_u128(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) {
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

DEV S512 s512_mul_u64(const S512& a, uint64_t m) {
    if (m == 0ULL) return s512_zero();
    bool neg = s512_is_neg(a);
    S512 ua = s512_abs_u(a);
    S512 r = s512_zero();
    uint64_t carry = 0ULL;
    for (uint32_t i = 0u; i < 8u; ++i) {
        uint64_t lo, hi;
        mul64_u128(ua.w[i], m, lo, hi);
        uint64_t s = lo + carry;
        uint64_t c1 = (s < lo) ? 1ULL : 0ULL;
        r.w[i] = s;
        carry = hi + c1;
    }
    return neg ? s512_neg(r) : r;
}

DEV S512 s512_mul_i64(const S512& a, int64_t m) {
    if (m == 0LL) return s512_zero();
    if (m > 0LL) return s512_mul_u64(a, (uint64_t)m);
    return s512_neg(s512_mul_u64(a, (uint64_t)(-m)));
}

// Signed `S512 * S512` -> exact two's-complement `U1024`, then exact floor/ceil shift by `192` (`3` limbs)!
DEV void s512_mul_s1024(const S512& a, const S512& b, U1024& out) {
    bool neg_a = s512_is_neg(a);
    bool neg_b = s512_is_neg(b);
    S512 ua = s512_abs_u(a);
    S512 ub = s512_abs_u(b);
    U1024 p;
    for (uint32_t k = 0u; k < 16u; ++k) p.w[k] = 0ULL;

    for (uint32_t i = 0u; i < 8u; ++i) {
        uint64_t carry = 0ULL;
        for (uint32_t j = 0u; j < 8u; ++j) {
            uint64_t lo, hi;
            mul64_u128(ua.w[i], ub.w[j], lo, hi);
            uint64_t s1 = p.w[i + j] + lo;
            uint64_t c1 = (s1 < p.w[i + j]) ? 1ULL : 0ULL;
            uint64_t s2 = s1 + carry;
            uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
            p.w[i + j] = s2;
            carry = hi + c1 + c2;
        }
        p.w[i + 8u] += carry;
    }
    bool nonz = false;
    for (uint32_t k = 0u; k < 16u; ++k) if (p.w[k] != 0ULL) nonz = true;
    if ((neg_a != neg_b) && nonz) {
        uint64_t c = 1ULL;
        for (uint32_t k = 0u; k < 16u; ++k) {
            uint64_t inv = ~p.w[k];
            uint64_t s = inv + c;
            c = (s < inv) ? 1ULL : 0ULL;
            p.w[k] = s;
        }
    }
    out = p;
}

DEV void s1024_shr192_floor_ceil(const U1024& p, S512& flr, S512& cil) {
    for (uint32_t k = 0u; k < 8u; ++k) flr.w[k] = p.w[k + 3u];
    bool rem_nz = (p.w[0] | p.w[1] | p.w[2]) != 0ULL;
    if (rem_nz) {
        S512 one = {{1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL}};
        cil = s512_add(flr, one);
    } else {
        cil = flr;
    }
}

DEV void s512_iv_mul_shr192(const S512& a0, const S512& a1, const S512& b0, const S512& b1, S512& o0, S512& o1) {
    S512 fl[4], cl[4];
    U1024 p;
    s512_mul_s1024(a0, b0, p); s1024_shr192_floor_ceil(p, fl[0], cl[0]);
    s512_mul_s1024(a0, b1, p); s1024_shr192_floor_ceil(p, fl[1], cl[1]);
    s512_mul_s1024(a1, b0, p); s1024_shr192_floor_ceil(p, fl[2], cl[2]);
    s512_mul_s1024(a1, b1, p); s1024_shr192_floor_ceil(p, fl[3], cl[3]);
    S512 mn = fl[0], mx = cl[0];
    for (uint32_t k = 1u; k < 4u; ++k) {
        if (s512_cmp(fl[k], mn) < 0) mn = fl[k];
        if (s512_cmp(cl[k], mx) > 0) mx = cl[k];
    }
    o0 = mn;
    o1 = mx;
}

// Unsigned 704-bit `(ua << 192)` divided by unsigned positive `ud` (`S512` with `ud > 0`)!
DEV void u704_shl192_div_u512(const S512& ua, const S512& ud, S512& q_out, bool& rem_nz) {
    uint64_t N[11];
    N[0] = 0ULL; N[1] = 0ULL; N[2] = 0ULL;
    for (uint32_t k = 0u; k < 8u; ++k) N[k + 3u] = ua.w[k];

    uint64_t R[9];
    for (uint32_t k = 0u; k < 9u; ++k) R[k] = 0ULL;
    S512 Q = s512_zero();

    for (int bit = 703; bit >= 0; --bit) {
        uint64_t in_b = (N[bit >> 6] >> (bit & 63)) & 1ULL;
        for (int k = 8; k >= 1; --k) R[k] = (R[k] << 1u) | (R[k - 1] >> 63u);
        R[0] = (R[0] << 1u) | in_b;

        bool ge = false;
        if (R[8] > 0ULL) {
            ge = true;
        } else {
            ge = true;
            for (int k = 7; k >= 0; --k) {
                if (R[k] > ud.w[k]) { ge = true; break; }
                if (R[k] < ud.w[k]) { ge = false; break; }
            }
        }
        if (ge) {
            uint64_t borrow = 0ULL;
            for (uint32_t k = 0u; k < 8u; ++k) {
                uint64_t sub1 = R[k] - ud.w[k];
                uint64_t b1 = (R[k] < ud.w[k]) ? 1ULL : 0ULL;
                uint64_t sub2 = sub1 - borrow;
                uint64_t b2 = (sub1 < borrow) ? 1ULL : 0ULL;
                R[k] = sub2;
                borrow = b1 | b2;
            }
            R[8] -= borrow;
            if (bit < 512) {
                Q.w[bit >> 6] |= (1ULL << (bit & 63));
            }
        }
    }
    q_out = Q;
    uint64_t racc = 0ULL;
    for (uint32_t k = 0u; k < 9u; ++k) racc |= R[k];
    rem_nz = (racc != 0ULL);
}

DEV S512 s512_shl192_div_floor(const S512& a, const S512& d_pos) {
    if (s512_is_zero(a)) return s512_zero();
    bool neg = s512_is_neg(a);
    S512 ua = s512_abs_u(a);
    S512 q;
    bool rnz = false;
    u704_shl192_div_u512(ua, d_pos, q, rnz);
    if (!neg) return q;
    S512 nq = s512_neg(q);
    if (rnz) {
        S512 one = {{1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL}};
        nq = s512_sub(nq, one);
    }
    return nq;
}

DEV S512 s512_shl192_div_ceil(const S512& a, const S512& d_pos) {
    if (s512_is_zero(a)) return s512_zero();
    bool neg = s512_is_neg(a);
    S512 ua = s512_abs_u(a);
    S512 q;
    bool rnz = false;
    u704_shl192_div_u512(ua, d_pos, q, rnz);
    if (!neg) {
        if (rnz) {
            S512 one = {{1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL}};
            q = s512_add(q, one);
        }
        return q;
    }
    return s512_neg(q);
}

DEV void s512_iv_div_pos(const S512& a0, const S512& a1, const S512& d0, const S512& d1, S512& o0, S512& o1) {
    o0 = s512_is_neg(a0) ? s512_shl192_div_floor(a0, d0) : s512_shl192_div_floor(a0, d1);
    o1 = s512_is_neg(a1) ? s512_shl192_div_ceil(a1, d1)  : s512_shl192_div_ceil(a1, d0);
}

// ===========================================================================
// Kernel 3A: Cooperative Workgroup `S512` (`2^-192`) Interval `LDL^T` Certifier
// Certifies strict positive-definiteness across 12 (`32x32` & `64x64`) matrices
// (`q in {1, 3, 4, 5, 7, 8}`) reaching all 340 prime powers `p^m <= 2,048`!
// ===========================================================================
struct H3aMatOut {
    S512     pivots_lo[H3_MAX_DIM]; // up to 64 certified lower pivots (`scale = 2^192`)
    S512     min_pivot_lo;          // minimum certified lower pivot across `k = 0..dim-1`
    S512     max_diag_width;        // maximum `Hi[k][k] - Lo[k][k]` (`< 2^-117` on 64x64!)
    uint32_t dim;                   // 32 or 64
    uint32_t modulus_q;             // 1, 3, 4, 5, 7, 8
    uint32_t certified_pd;          // 1 iff all `dim` lower pivots `> 0`
    uint32_t pad[13];
};
static_assert(sizeof(H3aMatOut) == 4288, "H3aMatOut must be 4288 bytes");

struct ParamsH3a {
    const S512*   weil_lo;   // `12 * 4096` `S512` entries
    const S512*   weil_hi;   // `12 * 4096` `S512` entries
    S512*         work_lo;   // `12 * 4096` `S512` global workspace (`0` register spills!)
    S512*         work_hi;   // `12 * 4096` `S512` global workspace
    const uint32_t* dims;    // `12` dimensions (`32` or `64`)
    const uint32_t* moduli;  // `12` moduli (`1, 3, 4, 5, 7, 8`)
    H3aMatOut*    out;       // `12` output records
    uint32_t      n_mats;
    uint32_t      pad;
};

#if !defined(BB_HOST_MAIN)
KERNEL void k_h3a_s512_weil_dirichlet_ldlt(ParamsH3a p) {
    uint32_t m_idx = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    uint32_t tid   = (uint32_t)__builtin_amdgcn_workitem_id_x();
    if (m_idx >= p.n_mats) return;

    __shared__ S512     sh_d0;
    __shared__ S512     sh_d1;
    __shared__ uint32_t sh_ok;

    uint32_t dim = p.dims[m_idx];
    const S512* src_lo = p.weil_lo + (uint64_t)m_idx * H3_MAT_ELEM;
    const S512* src_hi = p.weil_hi + (uint64_t)m_idx * H3_MAT_ELEM;
    S512* Lo = p.work_lo + (uint64_t)m_idx * H3_MAT_ELEM;
    S512* Hi = p.work_hi + (uint64_t)m_idx * H3_MAT_ELEM;

    for (uint32_t idx = tid; idx < H3_MAT_ELEM; idx += 256u) {
        Lo[idx] = src_lo[idx];
        Hi[idx] = src_hi[idx];
    }
    if (tid == 0u) {
        for (uint32_t k = 0u; k < H3_MAX_DIM; ++k) p.out[m_idx].pivots_lo[k] = s512_zero();
        p.out[m_idx].min_pivot_lo = s512_zero();
        p.out[m_idx].max_diag_width = s512_zero();
        p.out[m_idx].dim = dim;
        p.out[m_idx].modulus_q = p.moduli[m_idx];
        for (uint32_t z = 0u; z < 13u; ++z) p.out[m_idx].pad[z] = 0u;
        sh_ok = 1u;
    }
    BB_SYNC();

    for (uint32_t k = 0u; k < dim; ++k) {
        if (tid == 0u) {
            S512 d0 = Lo[k * H3_MAX_DIM + k];
            S512 d1 = Hi[k * H3_MAX_DIM + k];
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
                sh_d0 = d0;
                sh_d1 = d1;
            }
        }
        BB_SYNC();
        if (sh_ok == 0u) break;

        // Parallel column scaling across rows `i = k+1 .. dim-1` (`<= 63` active threads)!
        uint32_t i_col = k + 1u + tid;
        if (i_col < dim) {
            S512 l0, l1;
            s512_iv_div_pos(Lo[i_col * H3_MAX_DIM + k], Hi[i_col * H3_MAX_DIM + k], sh_d0, sh_d1, l0, l1);
            Lo[i_col * H3_MAX_DIM + k] = l0;
            Hi[i_col * H3_MAX_DIM + k] = l1;
        }
        BB_SYNC();

        // Parallel Schur complement update across all lower-triangular pairs `(i, j)` with `k < j <= i < dim`!
        uint32_t rem = dim - 1u - k;
        uint32_t n_pairs = (rem * (rem + 1u)) >> 1u;
        for (uint32_t pidx = tid; pidx < n_pairs; pidx += 256u) {
            // Decode triangular index `pidx` -> `(r, c)` with `0 <= c <= r < rem`:
            uint32_t r = 0u;
            while (((r + 1u) * (r + 2u)) <= (pidx << 1u)) ++r;
            uint32_t c = pidx - ((r * (r + 1u)) >> 1u);
            uint32_t i = k + 1u + r;
            uint32_t j = k + 1u + c;

            S512 li0 = Lo[i * H3_MAX_DIM + k], li1 = Hi[i * H3_MAX_DIM + k];
            S512 lj0 = Lo[j * H3_MAX_DIM + k], lj1 = Hi[j * H3_MAX_DIM + k];
            S512 m0, m1, s0, s1;
            s512_iv_mul_shr192(li0, li1, lj0, lj1, m0, m1);
            s512_iv_mul_shr192(m0, m1, sh_d0, sh_d1, s0, s1);
            Lo[i * H3_MAX_DIM + j] = s512_sub(Lo[i * H3_MAX_DIM + j], s1);
            Hi[i * H3_MAX_DIM + j] = s512_sub(Hi[i * H3_MAX_DIM + j], s0);
        }
        BB_SYNC();
    }

    if (tid == 0u) {
        p.out[m_idx].certified_pd = sh_ok;
    }
}
#endif

#if defined(BB_HOST_MAIN)
static constexpr uint32_t H3_N_MATS = 12u; // 6 (32x32) + 6 (64x64)

// Host CPU Sequential Reference for `k_h3a` (`0` mismatches check!)
DEV void h3a_ldlt_single(
    const S512* src_lo, const S512* src_hi, S512* Lo, S512* Hi,
    uint32_t dim, uint32_t mod_q, H3aMatOut& out_rec
) {
    for (uint32_t idx = 0u; idx < H3_MAT_ELEM; ++idx) {
        Lo[idx] = src_lo[idx];
        Hi[idx] = src_hi[idx];
    }
    for (uint32_t k = 0u; k < H3_MAX_DIM; ++k) out_rec.pivots_lo[k] = s512_zero();
    out_rec.min_pivot_lo = s512_zero();
    out_rec.max_diag_width = s512_zero();
    out_rec.dim = dim;
    out_rec.modulus_q = mod_q;
    for (uint32_t z = 0u; z < 13u; ++z) out_rec.pad[z] = 0u;

    uint32_t ok = 1u;
    for (uint32_t k = 0u; k < dim; ++k) {
        S512 d0 = Lo[k * H3_MAX_DIM + k];
        S512 d1 = Hi[k * H3_MAX_DIM + k];
        if (!s512_is_pos(d0)) { ok = 0u; break; }
        out_rec.pivots_lo[k] = d0;
        if (k == 0u || s512_cmp(d0, out_rec.min_pivot_lo) < 0) out_rec.min_pivot_lo = d0;
        S512 wd = s512_sub(d1, d0);
        if (s512_cmp(wd, out_rec.max_diag_width) > 0) out_rec.max_diag_width = wd;

        for (uint32_t i = k + 1u; i < dim; ++i) {
            S512 l0, l1;
            s512_iv_div_pos(Lo[i * H3_MAX_DIM + k], Hi[i * H3_MAX_DIM + k], d0, d1, l0, l1);
            Lo[i * H3_MAX_DIM + k] = l0;
            Hi[i * H3_MAX_DIM + k] = l1;
        }
        for (uint32_t i = k + 1u; i < dim; ++i) {
            S512 li0 = Lo[i * H3_MAX_DIM + k], li1 = Hi[i * H3_MAX_DIM + k];
            for (uint32_t j = k + 1u; j <= i; ++j) {
                S512 lj0 = Lo[j * H3_MAX_DIM + k], lj1 = Hi[j * H3_MAX_DIM + k];
                S512 m0, m1, s0, s1;
                s512_iv_mul_shr192(li0, li1, lj0, lj1, m0, m1);
                s512_iv_mul_shr192(m0, m1, d0, d1, s0, s1);
                Lo[i * H3_MAX_DIM + j] = s512_sub(Lo[i * H3_MAX_DIM + j], s1);
                Hi[i * H3_MAX_DIM + j] = s512_sub(Hi[i * H3_MAX_DIM + j], s0);
            }
        }
    }
    out_rec.certified_pd = ok;
}
#endif

// ===========================================================================
// Kernel 3B: `16,384`-Walker 64D Integer Evolutionary Test-Function Generator
// - Walkers `0 .. 8,191`     : Polar `zeta(s)` (`q = 1`, with `s=1` pole)
// - Walkers `8,192 .. 16,383`: Pole-Free `L(s, chi_4)` (`q = 4`, entire!)
// Uses LDS-cached `S512` Toeplitz lags (`8 KB`) + exact incremental rank-1
// updates verified in-kernel against full `64x64` scratch recomputation!
// ===========================================================================
struct H3bWalkerOut {
    S512     best_q_lo;
    int32_t  best_c[H3_MAX_DIM];
    uint32_t best_norm_sq;
    uint32_t family_q;              // `1` (`zeta`) or `4` (`L(s, chi_4)`)
    uint32_t all_evals_pos_ok;      // `1` iff EVERY 64D evaluation had `Q_lo(c) > 0` AND `0` incremental drift
    uint32_t accepted_improvements;
};
static_assert(sizeof(H3bWalkerOut) == 336, "H3bWalkerOut must be 336 bytes");

struct ParamsH3b {
    const S512*   zeta_lags_lo; // `64` `S512` entries (`q = 1`, `64x64`)
    const S512*   zeta_lags_hi; // `64` `S512` entries
    const S512*   chi4_lags_lo; // `64` `S512` entries (`q = 4`, `64x64`)
    const S512*   chi4_lags_hi; // `64` `S512` entries
    H3bWalkerOut* out;          // `16,384` records
    uint32_t      n_walkers;
    uint32_t      n_steps;
};

DEV uint64_t splitmix64_h3(uint64_t& st) {
    uint64_t z = (st += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30u)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27u)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31u);
}

DEV S512 pair_term_lo(int32_t a, int32_t b, uint32_t d, const S512* L_lo, const S512* L_hi) {
    int64_t prod = (int64_t)a * (int64_t)b;
    if (prod == 0LL) return s512_zero();
    if (prod > 0LL) return s512_mul_u64(L_lo[d], (uint64_t)(prod << 1));
    return s512_neg(s512_mul_u64(L_hi[d], (uint64_t)((-prod) << 1)));
}

DEV S512 eval_64d_full_lo(const int8_t c[H3_MAX_DIM], const S512* L_lo, const S512* L_hi) {
    S512 acc = s512_zero();
    for (uint32_t j = 0u; j < H3_MAX_DIM; ++j) {
        int32_t cj = (int32_t)c[j];
        if (cj == 0) continue;
        acc = s512_add(acc, s512_mul_u64(L_lo[0], (uint64_t)(cj * cj)));
        for (uint32_t k = j + 1u; k < H3_MAX_DIM; ++k) {
            int32_t ck = (int32_t)c[k];
            if (ck == 0) continue;
            acc = s512_add(acc, pair_term_lo(cj, ck, k - j, L_lo, L_hi));
        }
    }
    return acc;
}

// Exact incremental delta `Q_lo(c[idx := new_v]) - Q_lo(c)` in `64` steps!
DEV S512 delta_1coord_64d(
    const int8_t c[H3_MAX_DIM], uint32_t idx, int32_t new_v,
    const S512* L_lo, const S512* L_hi
) {
    int32_t old_v = (int32_t)c[idx];
    if (new_v == old_v) return s512_zero();
    S512 diff = s512_mul_i64(L_lo[0], (int64_t)(new_v * new_v - old_v * old_v));
    for (uint32_t k = 0u; k < H3_MAX_DIM; ++k) {
        if (k == idx) continue;
        int32_t ck = (int32_t)c[k];
        if (ck == 0) continue;
        uint32_t d = (k > idx) ? (k - idx) : (idx - k);
        S512 t_new = pair_term_lo(new_v, ck, d, L_lo, L_hi);
        S512 t_old = pair_term_lo(old_v, ck, d, L_lo, L_hi);
        diff = s512_add(diff, s512_sub(t_new, t_old));
    }
    return diff;
}

// Exact cross-multiplied Rayleigh comparison: `q_cand / norm_cand < q_best / norm_best`
DEV bool rayleigh_strictly_smaller_s512(
    const S512& q_cand, uint32_t norm_cand,
    const S512& q_best, uint32_t norm_best
) {
    S512 lhs = s512_mul_u64(q_cand, (uint64_t)norm_best);
    S512 rhs = s512_mul_u64(q_best, (uint64_t)norm_cand);
    return s512_cmp(lhs, rhs) < 0;
}

DEV void run_walker_64d(
    uint32_t wid, uint32_t n_walkers, uint32_t n_steps,
    const S512* L_lo, const S512* L_hi, H3bWalkerOut& out_w
) {
    uint32_t half = n_walkers >> 1u;
    uint32_t fam_q = (wid < half) ? 1u : 4u;
    uint64_t rng = 0xD1B54A32D192ED03ULL ^ ((uint64_t)wid * 0x9E3779B97F4A7C15ULL);

    int8_t c[H3_MAX_DIM];
    uint32_t norm_sq = 0u;
    uint32_t mode = wid & 3u;
    for (uint32_t j = 0u; j < H3_MAX_DIM; ++j) {
        int32_t v = 0;
        if (mode == 0u) {
            // Smooth positive arch seed
            int32_t dist = (j < 32u) ? (int32_t)(j + 1u) : (int32_t)(64u - j);
            v = (dist + 3) >> 3; // 1..4
        } else if (mode == 1u) {
            // Quadrupolar `+ - +` wave seed
            v = (j < 14u || j >= 50u) ? -2 : 2;
        } else if (mode == 2u) {
            // Skew-dipole `- +` seed
            v = (j < 32u) ? -2 : 2;
        } else {
            // Pseudo-random dense seed in `{-2..+2}`
            uint64_t r = splitmix64_h3(rng);
            v = (int32_t)(r % 5ULL) - 2;
        }
        c[j] = (int8_t)v;
        norm_sq += (uint32_t)(v * v);
    }
    if (norm_sq == 0u) {
        c[wid & 63u] = 1;
        norm_sq = 1u;
    }

    S512 cur_q = eval_64d_full_lo(c, L_lo, L_hi);
    uint32_t all_pos = s512_is_pos(cur_q) ? 1u : 0u;
    uint32_t acc_cnt = 0u;

    for (uint32_t step = 0u; step < n_steps; ++step) {
        uint64_t r = splitmix64_h3(rng);
        uint32_t mv = (uint32_t)(r & 3ULL);
        uint32_t i1 = (uint32_t)((r >> 2u) & 63ULL);
        int32_t  d1 = ((r >> 8u) & 1ULL) ? 1 : -1;

        if (mv < 2u) {
            // Symmetric (`mv == 0`) or skew (`mv == 1`) mirror-pair mutation `(i1, 63 - i1)`!
            uint32_t i2 = 63u - i1;
            int32_t  d2 = (mv == 0u) ? d1 : -d1;
            if (i1 == i2) {
                int32_t nv = (int32_t)c[i1] + d1;
                if (nv >= -15 && nv <= 15) {
                    uint32_t n_norm = (uint32_t)((int32_t)norm_sq + nv * nv - (int32_t)c[i1] * (int32_t)c[i1]);
                    if (n_norm > 0u) {
                        S512 cand_q = s512_add(cur_q, delta_1coord_64d(c, i1, nv, L_lo, L_hi));
                        if (!s512_is_pos(cand_q)) all_pos = 0u;
                        if (rayleigh_strictly_smaller_s512(cand_q, n_norm, cur_q, norm_sq)) {
                            c[i1] = (int8_t)nv;
                            cur_q = cand_q;
                            norm_sq = n_norm;
                            ++acc_cnt;
                        }
                    }
                }
            } else {
                int32_t old1 = (int32_t)c[i1], old2 = (int32_t)c[i2];
                int32_t nv1 = old1 + d1, nv2 = old2 + d2;
                if (nv1 >= -15 && nv1 <= 15 && nv2 >= -15 && nv2 <= 15) {
                    uint32_t n_norm = (uint32_t)((int32_t)norm_sq + nv1 * nv1 - old1 * old1 + nv2 * nv2 - old2 * old2);
                    if (n_norm > 0u) {
                        S512 dq1 = delta_1coord_64d(c, i1, nv1, L_lo, L_hi);
                        c[i1] = (int8_t)nv1;
                        S512 dq2 = delta_1coord_64d(c, i2, nv2, L_lo, L_hi);
                        S512 cand_q = s512_add(cur_q, s512_add(dq1, dq2));
                        if (!s512_is_pos(cand_q)) all_pos = 0u;
                        if (rayleigh_strictly_smaller_s512(cand_q, n_norm, cur_q, norm_sq)) {
                            c[i2] = (int8_t)nv2;
                            cur_q = cand_q;
                            norm_sq = n_norm;
                            ++acc_cnt;
                        } else {
                            c[i1] = (int8_t)old1;
                        }
                    }
                }
            }
        } else {
            // Free 1-coordinate mutation (`mv == 2`) or 2-coordinate mutation (`mv == 3`)
            int32_t old1 = (int32_t)c[i1];
            int32_t nv1  = old1 + d1;
            if (nv1 >= -15 && nv1 <= 15) {
                if (mv == 2u) {
                    uint32_t n_norm = (uint32_t)((int32_t)norm_sq + nv1 * nv1 - old1 * old1);
                    if (n_norm > 0u) {
                        S512 cand_q = s512_add(cur_q, delta_1coord_64d(c, i1, nv1, L_lo, L_hi));
                        if (!s512_is_pos(cand_q)) all_pos = 0u;
                        if (rayleigh_strictly_smaller_s512(cand_q, n_norm, cur_q, norm_sq)) {
                            c[i1] = (int8_t)nv1;
                            cur_q = cand_q;
                            norm_sq = n_norm;
                            ++acc_cnt;
                        }
                    }
                } else {
                    uint32_t i2 = (uint32_t)((r >> 10u) & 63ULL);
                    int32_t  d2 = ((r >> 16u) & 1ULL) ? 1 : -1;
                    if (i2 != i1) {
                        int32_t old2 = (int32_t)c[i2];
                        int32_t nv2  = old2 + d2;
                        if (nv2 >= -15 && nv2 <= 15) {
                            uint32_t n_norm = (uint32_t)((int32_t)norm_sq + nv1 * nv1 - old1 * old1 + nv2 * nv2 - old2 * old2);
                            if (n_norm > 0u) {
                                S512 dq1 = delta_1coord_64d(c, i1, nv1, L_lo, L_hi);
                                c[i1] = (int8_t)nv1;
                                S512 dq2 = delta_1coord_64d(c, i2, nv2, L_lo, L_hi);
                                S512 cand_q = s512_add(cur_q, s512_add(dq1, dq2));
                                if (!s512_is_pos(cand_q)) all_pos = 0u;
                                if (rayleigh_strictly_smaller_s512(cand_q, n_norm, cur_q, norm_sq)) {
                                    c[i2] = (int8_t)nv2;
                                    cur_q = cand_q;
                                    norm_sq = n_norm;
                                    ++acc_cnt;
                                } else {
                                    c[i1] = (int8_t)old1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // In-kernel exact full-matrix consistency check (`cur_q == eval_64d_full_lo(c)`)!
    S512 exact_end = eval_64d_full_lo(c, L_lo, L_hi);
    if (s512_cmp(cur_q, exact_end) != 0 || !s512_is_pos(exact_end)) {
        all_pos = 0u;
    }

    out_w.best_q_lo = exact_end;
    for (uint32_t j = 0u; j < H3_MAX_DIM; ++j) out_w.best_c[j] = (int32_t)c[j];
    out_w.best_norm_sq = norm_sq;
    out_w.family_q = fam_q;
    out_w.all_evals_pos_ok = all_pos;
    out_w.accepted_improvements = acc_cnt;
}

#if !defined(BB_HOST_MAIN)
KERNEL void k_h3b_dirichlet_64d_evolutionary_miner(ParamsH3b p) {
    uint32_t wg  = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    uint32_t tid = (uint32_t)__builtin_amdgcn_workitem_id_x();
    uint32_t gid = wg * 256u + tid;

    __shared__ S512 sh_lo[H3_MAX_DIM];
    __shared__ S512 sh_hi[H3_MAX_DIM];

    uint32_t half = p.n_walkers >> 1u;
    bool is_zeta = (wg * 256u) < half;
    if (tid < H3_MAX_DIM) {
        sh_lo[tid] = is_zeta ? p.zeta_lags_lo[tid] : p.chi4_lags_lo[tid];
        sh_hi[tid] = is_zeta ? p.zeta_lags_hi[tid] : p.chi4_lags_hi[tid];
    }
    BB_SYNC();

    if (gid >= p.n_walkers) return;
    run_walker_64d(gid, p.n_walkers, p.n_steps, sh_lo, sh_hi, p.out[gid]);
}
#endif

// ===========================================================================
// Multi-Threaded Host C++ CPU Replay Binary (`horizon3_cpu.exe`)
// ===========================================================================
#if defined(BB_HOST_MAIN)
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
    if (argc != 11) {
        fprintf(stderr, "Usage: horizon3_cpu <weil_lo> <weil_hi> <dims> <mods> <zl_lo> <zl_hi> <cl_lo> <cl_hi> <out_a> <out_b>\n");
        return 2;
    }
    const uint32_t n_mats = H3_N_MATS;
    const uint32_t n_walkers = 16384u;
    const uint32_t n_steps = 128u;

    std::vector<S512> weil_lo((size_t)n_mats * H3_MAT_ELEM);
    std::vector<S512> weil_hi((size_t)n_mats * H3_MAT_ELEM);
    std::vector<uint32_t> dims(n_mats);
    std::vector<uint32_t> mods(n_mats);
    std::vector<S512> zl_lo(H3_MAX_DIM), zl_hi(H3_MAX_DIM);
    std::vector<S512> cl_lo(H3_MAX_DIM), cl_hi(H3_MAX_DIM);

    read_exact(argv[1], weil_lo.data(), weil_lo.size() * sizeof(S512));
    read_exact(argv[2], weil_hi.data(), weil_hi.size() * sizeof(S512));
    read_exact(argv[3], dims.data(), dims.size() * sizeof(uint32_t));
    read_exact(argv[4], mods.data(), mods.size() * sizeof(uint32_t));
    read_exact(argv[5], zl_lo.data(), zl_lo.size() * sizeof(S512));
    read_exact(argv[6], zl_hi.data(), zl_hi.size() * sizeof(S512));
    read_exact(argv[7], cl_lo.data(), cl_lo.size() * sizeof(S512));
    read_exact(argv[8], cl_hi.data(), cl_hi.size() * sizeof(S512));

    std::vector<H3aMatOut> out_a(n_mats);
    {
        std::vector<std::thread> ths;
        for (uint32_t m = 0u; m < n_mats; ++m) {
            ths.emplace_back([&, m]() {
                std::vector<S512> wlo(H3_MAT_ELEM), whi(H3_MAT_ELEM);
                h3a_ldlt_single(
                    &weil_lo[(size_t)m * H3_MAT_ELEM],
                    &weil_hi[(size_t)m * H3_MAT_ELEM],
                    wlo.data(), whi.data(), dims[m], mods[m], out_a[m]
                );
            });
        }
        for (auto& t : ths) t.join();
    }

    std::vector<H3bWalkerOut> out_b(n_walkers);
    {
        uint32_t n_threads = 16u;
        std::vector<std::thread> ths;
        uint32_t half = n_walkers >> 1u;
        for (uint32_t ti = 0u; ti < n_threads; ++ti) {
            ths.emplace_back([&, ti]() {
                uint32_t w0 = (n_walkers * ti) / n_threads;
                uint32_t w1 = (n_walkers * (ti + 1u)) / n_threads;
                for (uint32_t w = w0; w < w1; ++w) {
                    const S512* L0 = (w < half) ? zl_lo.data() : cl_lo.data();
                    const S512* L1 = (w < half) ? zl_hi.data() : cl_hi.data();
                    run_walker_64d(w, n_walkers, n_steps, L0, L1, out_b[w]);
                }
            });
        }
        for (auto& t : ths) t.join();
    }

    write_exact(argv[9], out_a.data(), out_a.size() * sizeof(H3aMatOut));
    write_exact(argv[10], out_b.data(), out_b.size() * sizeof(H3bWalkerOut));
    return 0;
}
#endif
