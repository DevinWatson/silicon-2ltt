// Pure-Silicon Mathematical "Big Bang" — Apex 1A (Epochs 73..76) Kernel Suite
// (`kernels/apex1_s1024_weil128_certifier.hip`: Freestanding 1024-Bit `S1024`
// (`16`-Limb Two's-Complement, `2^-384` Precision, `2048`-Bit Intermediate
// Product & `1408`-Bit Shift-Subtract Division) Cooperative Workgroup Interval
// `LDL^T` Positivity Certifier across 12 Ultra-High-Dimension (`96 x 96` and
// `128 x 128`) Explicit-Formula Matrices for Polar `zeta(s)` (`q = 1`) and
// 5 Pole-Free Primitive Quadratic Dirichlet `L(s, chi_q)` (`q in {3,4,5,7,8}`)
// Reaching All 3,590 Prime Powers `p^m <= 32,768` across 3,512 Primes!).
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

static constexpr uint32_t A1_MAX_DIM  = 128u;
static constexpr uint32_t A1_MAT_ELEM = A1_MAX_DIM * A1_MAX_DIM; // 16,384

// ===========================================================================
// Freestanding Two's-Complement 1024-Bit (`S1024`) & 2048-Bit (`U2048`)
// Limb-aligned fixed-point unit `1 == 2^384` (`w[6] = 1ULL`).
// ===========================================================================
struct S1024 {
    uint64_t w[16]; // little-endian 64-bit limbs; bit 63 of `w[15]` is sign bit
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

DEV bool s1024_is_neg(const S1024& a) {
    return (a.w[15] >> 63u) != 0ULL;
}

DEV bool s1024_is_zero(const S1024& a) {
    uint64_t acc = 0ULL;
    for (uint32_t i = 0u; i < 16u; ++i) acc |= a.w[i];
    return acc == 0ULL;
}

DEV bool s1024_is_pos(const S1024& a) {
    return !s1024_is_neg(a) && !s1024_is_zero(a);
}

DEV S1024 s1024_add(const S1024& a, const S1024& b) {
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

DEV S1024 s1024_neg(const S1024& a) {
    S1024 inv;
    for (uint32_t i = 0u; i < 16u; ++i) inv.w[i] = ~a.w[i];
    S1024 one = s1024_zero();
    one.w[0] = 1ULL;
    return s1024_add(inv, one);
}

DEV S1024 s1024_sub(const S1024& a, const S1024& b) {
    return s1024_add(a, s1024_neg(b));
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

DEV S1024 s1024_abs_u(const S1024& a) {
    return s1024_is_neg(a) ? s1024_neg(a) : a;
}

DEV void mul64_u128_a1(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) {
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

// Signed `S1024 * S1024` -> exact two's-complement `U2048`, then exact floor/ceil shift by `384` (`6` limbs)!
DEV void s1024_mul_s2048(const S1024& a, const S1024& b, U2048& out) {
    bool neg_a = s1024_is_neg(a);
    bool neg_b = s1024_is_neg(b);
    S1024 ua = s1024_abs_u(a);
    S1024 ub = s1024_abs_u(b);
    U2048 p;
    for (uint32_t k = 0u; k < 32u; ++k) p.w[k] = 0ULL;

    for (uint32_t i = 0u; i < 16u; ++i) {
        if (ua.w[i] == 0ULL) continue;
        uint64_t carry = 0ULL;
        for (uint32_t j = 0u; j < 16u; ++j) {
            uint64_t lo, hi;
            mul64_u128_a1(ua.w[i], ub.w[j], lo, hi);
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

DEV void s2048_shr384_floor_ceil(const U2048& p, S1024& flr, S1024& cil) {
    for (uint32_t k = 0u; k < 16u; ++k) flr.w[k] = p.w[k + 6u];
    uint64_t rem = 0ULL;
    for (uint32_t k = 0u; k < 6u; ++k) rem |= p.w[k];
    if (rem != 0ULL) {
        S1024 one = s1024_zero();
        one.w[0] = 1ULL;
        cil = s1024_add(flr, one);
    } else {
        cil = flr;
    }
}

DEV void s1024_iv_mul_shr384(
    const S1024& a0, const S1024& a1,
    const S1024& b0, const S1024& b1,
    S1024& o0, S1024& o1
) {
    S1024 fl[4], cl[4];
    U2048 p;
    s1024_mul_s2048(a0, b0, p); s2048_shr384_floor_ceil(p, fl[0], cl[0]);
    s1024_mul_s2048(a0, b1, p); s2048_shr384_floor_ceil(p, fl[1], cl[1]);
    s1024_mul_s2048(a1, b0, p); s2048_shr384_floor_ceil(p, fl[2], cl[2]);
    s1024_mul_s2048(a1, b1, p); s2048_shr384_floor_ceil(p, fl[3], cl[3]);
    S1024 mn = fl[0], mx = cl[0];
    for (uint32_t k = 1u; k < 4u; ++k) {
        if (s1024_cmp(fl[k], mn) < 0) mn = fl[k];
        if (s1024_cmp(cl[k], mx) > 0) mx = cl[k];
    }
    o0 = mn;
    o1 = mx;
}

// Unsigned 1408-bit `(ua << 384)` divided by unsigned positive `ud` (`S1024` with `ud > 0`)!
DEV void u1408_shl384_div_u1024(const S1024& ua, const S1024& ud, S1024& q_out, bool& rem_nz) {
    uint64_t N[22];
    for (uint32_t k = 0u; k < 6u; ++k) N[k] = 0ULL;
    for (uint32_t k = 0u; k < 16u; ++k) N[k + 6u] = ua.w[k];

    // Find highest non-zero bit of `N` to skip leading zero bits cleanly!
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
            if (bit < 1024) {
                Q.w[bit >> 6] |= (1ULL << (bit & 63));
            }
        }
    }
    q_out = Q;
    uint64_t racc = 0ULL;
    for (uint32_t k = 0u; k < 17u; ++k) racc |= R[k];
    rem_nz = (racc != 0ULL);
}

DEV S1024 s1024_shl384_div_floor(const S1024& a, const S1024& d_pos) {
    if (s1024_is_zero(a)) return s1024_zero();
    bool neg = s1024_is_neg(a);
    S1024 ua = s1024_abs_u(a);
    S1024 q;
    bool rnz = false;
    u1408_shl384_div_u1024(ua, d_pos, q, rnz);
    if (!neg) return q;
    S1024 nq = s1024_neg(q);
    if (rnz) {
        S1024 one = s1024_zero();
        one.w[0] = 1ULL;
        nq = s1024_sub(nq, one);
    }
    return nq;
}

DEV S1024 s1024_shl384_div_ceil(const S1024& a, const S1024& d_pos) {
    if (s1024_is_zero(a)) return s1024_zero();
    bool neg = s1024_is_neg(a);
    S1024 ua = s1024_abs_u(a);
    S1024 q;
    bool rnz = false;
    u1408_shl384_div_u1024(ua, d_pos, q, rnz);
    if (!neg) {
        if (rnz) {
            S1024 one = s1024_zero();
            one.w[0] = 1ULL;
            q = s1024_add(q, one);
        }
        return q;
    }
    return s1024_neg(q);
}

DEV void s1024_iv_div_pos(
    const S1024& a0, const S1024& a1,
    const S1024& d0, const S1024& d1,
    S1024& o0, S1024& o1
) {
    o0 = s1024_is_neg(a0) ? s1024_shl384_div_floor(a0, d0) : s1024_shl384_div_floor(a0, d1);
    o1 = s1024_is_neg(a1) ? s1024_shl384_div_ceil(a1, d1)  : s1024_shl384_div_ceil(a1, d0);
}

// ===========================================================================
// Kernel 1A: Cooperative Workgroup `S1024` (`2^-384`) `96x96` & `128x128` `LDL^T`
// ===========================================================================
struct A1MatOut {
    S1024    pivots_lo[A1_MAX_DIM]; // up to 128 certified lower pivots (`scale = 2^384`)
    S1024    min_pivot_lo;          // minimum certified lower pivot across `k = 0..dim-1`
    S1024    max_diag_width;        // maximum `Hi[k][k] - Lo[k][k]` (`< 2^-153` on 128x128!)
    uint32_t dim;                   // 96 or 128
    uint32_t modulus_q;             // 1, 3, 4, 5, 7, 8
    uint32_t certified_pd;          // 1 iff all `dim` lower pivots `> 0`
    uint32_t pad[29];
};
static_assert(sizeof(A1MatOut) == 16768, "A1MatOut must be 16768 bytes");

struct ParamsA1 {
    const S1024*    weil_lo;  // `12 * 16384` `S1024` entries
    const S1024*    weil_hi;  // `12 * 16384` `S1024` entries
    S1024*          work_lo;  // `12 * 16384` `S1024` global workspace
    S1024*          work_hi;  // `12 * 16384` `S1024` global workspace
    const uint32_t* dims;
    const uint32_t* moduli;
    A1MatOut*       out;
    uint32_t        n_mats;
    uint32_t        pad;
};

#if !defined(BB_HOST_MAIN)
KERNEL void k_a1_s1024_weil128_ldlt(ParamsA1 p) {
    uint32_t m_idx = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    uint32_t tid   = (uint32_t)__builtin_amdgcn_workitem_id_x();
    if (m_idx >= p.n_mats) return;

    __shared__ S1024    sh_d0;
    __shared__ S1024    sh_d1;
    __shared__ uint32_t sh_ok;

    uint32_t dim = p.dims[m_idx];
    const S1024* src_lo = p.weil_lo + (uint64_t)m_idx * A1_MAT_ELEM;
    const S1024* src_hi = p.weil_hi + (uint64_t)m_idx * A1_MAT_ELEM;
    S1024* Lo = p.work_lo + (uint64_t)m_idx * A1_MAT_ELEM;
    S1024* Hi = p.work_hi + (uint64_t)m_idx * A1_MAT_ELEM;

    for (uint32_t idx = tid; idx < A1_MAT_ELEM; idx += 256u) {
        Lo[idx] = src_lo[idx];
        Hi[idx] = src_hi[idx];
    }
    if (tid == 0u) {
        for (uint32_t k = 0u; k < A1_MAX_DIM; ++k) p.out[m_idx].pivots_lo[k] = s1024_zero();
        p.out[m_idx].min_pivot_lo = s1024_zero();
        p.out[m_idx].max_diag_width = s1024_zero();
        p.out[m_idx].dim = dim;
        p.out[m_idx].modulus_q = p.moduli[m_idx];
        for (uint32_t z = 0u; z < 29u; ++z) p.out[m_idx].pad[z] = 0u;
        sh_ok = 1u;
    }
    BB_SYNC();

    for (uint32_t k = 0u; k < dim; ++k) {
        if (tid == 0u) {
            S1024 d0 = Lo[k * A1_MAX_DIM + k];
            S1024 d1 = Hi[k * A1_MAX_DIM + k];
            if (!s1024_is_pos(d0)) {
                sh_ok = 0u;
            } else {
                p.out[m_idx].pivots_lo[k] = d0;
                if (k == 0u || s1024_cmp(d0, p.out[m_idx].min_pivot_lo) < 0) {
                    p.out[m_idx].min_pivot_lo = d0;
                }
                S1024 wd = s1024_sub(d1, d0);
                if (s1024_cmp(wd, p.out[m_idx].max_diag_width) > 0) {
                    p.out[m_idx].max_diag_width = wd;
                }
                sh_d0 = d0;
                sh_d1 = d1;
            }
        }
        BB_SYNC();
        if (sh_ok == 0u) break;

        // Parallel column scaling across rows `i = k+1 .. dim-1` (`<= 127` active threads < 256!)
        uint32_t i_col = k + 1u + tid;
        if (i_col < dim) {
            S1024 l0, l1;
            s1024_iv_div_pos(Lo[i_col * A1_MAX_DIM + k], Hi[i_col * A1_MAX_DIM + k], sh_d0, sh_d1, l0, l1);
            Lo[i_col * A1_MAX_DIM + k] = l0;
            Hi[i_col * A1_MAX_DIM + k] = l1;
        }
        BB_SYNC();

        // Parallel Schur complement update across all `<= 8,128` lower-triangular pairs!
        uint32_t rem = dim - 1u - k;
        uint32_t n_pairs = (rem * (rem + 1u)) >> 1u;
        for (uint32_t pidx = tid; pidx < n_pairs; pidx += 256u) {
            uint32_t r = 0u;
            while (((r + 1u) * (r + 2u)) <= (pidx << 1u)) ++r;
            uint32_t c = pidx - ((r * (r + 1u)) >> 1u);
            uint32_t i = k + 1u + r;
            uint32_t j = k + 1u + c;

            S1024 li0 = Lo[i * A1_MAX_DIM + k], li1 = Hi[i * A1_MAX_DIM + k];
            S1024 lj0 = Lo[j * A1_MAX_DIM + k], lj1 = Hi[j * A1_MAX_DIM + k];
            S1024 m0, m1, s0, s1;
            s1024_iv_mul_shr384(li0, li1, lj0, lj1, m0, m1);
            s1024_iv_mul_shr384(m0, m1, sh_d0, sh_d1, s0, s1);
            Lo[i * A1_MAX_DIM + j] = s1024_sub(Lo[i * A1_MAX_DIM + j], s1);
            Hi[i * A1_MAX_DIM + j] = s1024_sub(Hi[i * A1_MAX_DIM + j], s0);
        }
        BB_SYNC();
    }

    if (tid == 0u) {
        p.out[m_idx].certified_pd = sh_ok;
    }
}
#endif

#if defined(BB_HOST_MAIN)
static constexpr uint32_t A1_N_MATS = 12u;

static void a1_ldlt_single(
    const S1024* src_lo, const S1024* src_hi, S1024* Lo, S1024* Hi,
    uint32_t dim, uint32_t mod_q, A1MatOut& out_rec
) {
    for (uint32_t idx = 0u; idx < A1_MAT_ELEM; ++idx) {
        Lo[idx] = src_lo[idx];
        Hi[idx] = src_hi[idx];
    }
    for (uint32_t k = 0u; k < A1_MAX_DIM; ++k) out_rec.pivots_lo[k] = s1024_zero();
    out_rec.min_pivot_lo = s1024_zero();
    out_rec.max_diag_width = s1024_zero();
    out_rec.dim = dim;
    out_rec.modulus_q = mod_q;
    for (uint32_t z = 0u; z < 29u; ++z) out_rec.pad[z] = 0u;

    uint32_t ok = 1u;
    for (uint32_t k = 0u; k < dim; ++k) {
        S1024 d0 = Lo[k * A1_MAX_DIM + k];
        S1024 d1 = Hi[k * A1_MAX_DIM + k];
        if (!s1024_is_pos(d0)) { ok = 0u; break; }
        out_rec.pivots_lo[k] = d0;
        if (k == 0u || s1024_cmp(d0, out_rec.min_pivot_lo) < 0) out_rec.min_pivot_lo = d0;
        S1024 wd = s1024_sub(d1, d0);
        if (s1024_cmp(wd, out_rec.max_diag_width) > 0) out_rec.max_diag_width = wd;

        for (uint32_t i = k + 1u; i < dim; ++i) {
            S1024 l0, l1;
            s1024_iv_div_pos(Lo[i * A1_MAX_DIM + k], Hi[i * A1_MAX_DIM + k], d0, d1, l0, l1);
            Lo[i * A1_MAX_DIM + k] = l0;
            Hi[i * A1_MAX_DIM + k] = l1;
        }
        for (uint32_t i = k + 1u; i < dim; ++i) {
            S1024 li0 = Lo[i * A1_MAX_DIM + k], li1 = Hi[i * A1_MAX_DIM + k];
            for (uint32_t j = k + 1u; j <= i; ++j) {
                S1024 lj0 = Lo[j * A1_MAX_DIM + k], lj1 = Hi[j * A1_MAX_DIM + k];
                S1024 m0, m1, s0, s1;
                s1024_iv_mul_shr384(li0, li1, lj0, lj1, m0, m1);
                s1024_iv_mul_shr384(m0, m1, d0, d1, s0, s1);
                Lo[i * A1_MAX_DIM + j] = s1024_sub(Lo[i * A1_MAX_DIM + j], s1);
                Hi[i * A1_MAX_DIM + j] = s1024_sub(Hi[i * A1_MAX_DIM + j], s0);
            }
        }
    }
    out_rec.certified_pd = ok;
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
    if (argc != 6) {
        fprintf(stderr, "Usage: apex1_cpu <weil_lo> <weil_hi> <dims> <mods> <out>\n");
        return 2;
    }
    std::vector<S1024> weil_lo((size_t)A1_N_MATS * A1_MAT_ELEM);
    std::vector<S1024> weil_hi((size_t)A1_N_MATS * A1_MAT_ELEM);
    std::vector<uint32_t> dims(A1_N_MATS);
    std::vector<uint32_t> mods(A1_N_MATS);

    read_exact(argv[1], weil_lo.data(), weil_lo.size() * sizeof(S1024));
    read_exact(argv[2], weil_hi.data(), weil_hi.size() * sizeof(S1024));
    read_exact(argv[3], dims.data(), dims.size() * sizeof(uint32_t));
    read_exact(argv[4], mods.data(), mods.size() * sizeof(uint32_t));

    std::vector<A1MatOut> out_a(A1_N_MATS);
    std::vector<std::thread> ths;
    for (uint32_t m = 0u; m < A1_N_MATS; ++m) {
        ths.emplace_back([&, m]() {
            std::vector<S1024> wlo(A1_MAT_ELEM), whi(A1_MAT_ELEM);
            a1_ldlt_single(
                &weil_lo[(size_t)m * A1_MAT_ELEM],
                &weil_hi[(size_t)m * A1_MAT_ELEM],
                wlo.data(), whi.data(), dims[m], mods[m], out_a[m]
            );
        });
    }
    for (auto& t : ths) t.join();

    write_exact(argv[5], out_a.data(), out_a.size() * sizeof(A1MatOut));
    return 0;
}
#endif
