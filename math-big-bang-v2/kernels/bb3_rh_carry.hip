// Frontier Track `RH-Min` Pure-Silicon GPU Kernels (Phase 3 Wave 1, Plan v3.4)
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernels: ZERO FP types/ops, ZERO scratch spills, ZERO integer divisions.
//
// Kernels:
//   1. `bb3_rh_carry_twin_eval`      : Carry-dictionary F_2[x] vs Z twins, Frobenius linearity check,
//                                      `qN = M^k + R` path-quadric decomposition & divisor-carry defect.
//   2. `bb3_rh_beurling_litmus_eval` : Exact 128-bit signed quadratic form evaluation simultaneously
//                                      over W_{F_2[x]}, W_Z, and adversarial W_Beurling.
//   3. `bb3_rh_dball_batch_add`      : Parallel exact `DBall<1>` outward-rounded addition with i30
//                                      sign-extension, |e| <= 2^28 trap check & +1 ULP sticky bit.
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 \
//       -std=c++17 -Wall -Wextra -Werror kernels/bb3_rh_carry.hip \
//       -o E:\math-big-bang-v2\hsaco\bb3_rh_carry.hsaco

#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))

typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef int int32_t;
typedef long long int64_t;

// ---------------------------------------------------------------------------
// Canonical Counter-PRNG: SplitMix64(BLAKE3_u64("SG3:RNG", seed||epoch||kid||wid))
// ---------------------------------------------------------------------------

DEV uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

#define B3_G(a, b, c, d, mx, my) \
    do {                         \
        a = a + b + (mx);        \
        d = rotr32(d ^ a, 16u);  \
        c = c + d;               \
        b = rotr32(b ^ c, 12u);  \
        a = a + b + (my);        \
        d = rotr32(d ^ a, 8u);   \
        c = c + d;               \
        b = rotr32(b ^ c, 7u);   \
    } while (0)

#define B3_ROUND(m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15) \
    do {                                                                                \
        B3_G(v0, v4, v8, v12, m0, m1);                                                  \
        B3_G(v1, v5, v9, v13, m2, m3);                                                  \
        B3_G(v2, v6, v10, v14, m4, m5);                                                 \
        B3_G(v3, v7, v11, v15, m6, m7);                                                 \
        B3_G(v0, v5, v10, v15, m8, m9);                                                 \
        B3_G(v1, v6, v11, v12, m10, m11);                                               \
        B3_G(v2, v7, v8, v13, m12, m13);                                                \
        B3_G(v3, v4, v9, v14, m14, m15);                                                \
    } while (0)

DEV uint64_t bb3_sg3_rng_seed(uint64_t seed, uint64_t epoch, uint64_t kernel_id, uint64_t work_id) {
    uint32_t v0 = 0xb0bb084du;
    uint32_t v1 = 0x18ff7d38u;
    uint32_t v2 = 0x2cd78624u;
    uint32_t v3 = 0x0b2c4d4du;
    uint32_t v4 = 0xdb3cb07du;
    uint32_t v5 = 0x3be5b9a6u;
    uint32_t v6 = 0xed9143b9u;
    uint32_t v7 = 0xb6e75813u;
    uint32_t v8 = 0x6A09E667u;
    uint32_t v9 = 0xBB67AE85u;
    uint32_t v10 = 0x3C6EF372u;
    uint32_t v11 = 0xA54FF53Au;
    uint32_t v12 = 0u;
    uint32_t v13 = 0u;
    uint32_t v14 = 32u;
    uint32_t v15 = 75u;

    uint32_t w0 = (uint32_t)(seed & 0xFFFFFFFFULL);
    uint32_t w1 = (uint32_t)(seed >> 32);
    uint32_t w2 = (uint32_t)(epoch & 0xFFFFFFFFULL);
    uint32_t w3 = (uint32_t)(epoch >> 32);
    uint32_t w4 = (uint32_t)(kernel_id & 0xFFFFFFFFULL);
    uint32_t w5 = (uint32_t)(kernel_id >> 32);
    uint32_t w6 = (uint32_t)(work_id & 0xFFFFFFFFULL);
    uint32_t w7 = (uint32_t)(work_id >> 32);
    uint32_t z = 0u;

    B3_ROUND(w0, w1, w2, w3, w4, w5, w6, w7, z, z, z, z, z, z, z, z);
    B3_ROUND(w2, w6, w3, z, w7, w0, w4, z, w1, z, z, w5, z, z, z, z);
    B3_ROUND(w3, w4, z, z, z, w2, w7, z, w6, w5, z, w0, z, z, z, w1);
    B3_ROUND(z, w7, z, z, z, w3, z, z, w4, w0, z, w2, w5, z, w1, w6);
    B3_ROUND(z, z, z, z, z, z, z, z, w7, w2, w5, w3, w0, w1, w6, w4);
    B3_ROUND(z, z, z, w5, z, z, z, w1, z, w3, w0, z, w2, w6, w4, w7);
    B3_ROUND(z, z, w5, w0, w1, z, z, w6, z, z, w2, z, w3, w4, w7, z);

    uint32_t out0 = v0 ^ v8;
    uint32_t out1 = v1 ^ v9;
    return ((uint64_t)out1 << 32) | (uint64_t)out0;
}

DEV uint64_t sm64_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

DEV uint64_t sm64_next(uint64_t& st) {
    st += 0x9E3779B97F4A7C15ULL;
    return sm64_mix(st);
}

// ---------------------------------------------------------------------------
// Pure-Integer 64x64 -> 128 Carried & Carry-Less Arithmetic (Zero FP/Div)
// ---------------------------------------------------------------------------

DEV void mul64_wide(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) {
    uint64_t a0 = a & 0xFFFFFFFFULL;
    uint64_t a1 = a >> 32;
    uint64_t b0 = b & 0xFFFFFFFFULL;
    uint64_t b1 = b >> 32;

    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;

    uint64_t mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    lo = (p00 & 0xFFFFFFFFULL) | (mid << 32);
    hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
}

DEV void clmul64_wide(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) {
    uint64_t rlo = 0ULL;
    uint64_t rhi = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 64u; ++i) {
        uint64_t mask = 0ULL - ((b >> i) & 1ULL);
        uint64_t al = (i == 0u) ? a : (a << i);
        uint64_t ah = (i == 0u) ? 0ULL : (a >> (64u - i));
        rlo ^= (al & mask);
        rhi ^= (ah & mask);
    }
    lo = rlo;
    hi = rhi;
}

DEV uint32_t popcount64(uint64_t x) {
    return (uint32_t)__builtin_popcountll(x);
}

DEV uint32_t clz64_safe(uint64_t x) {
    return (x == 0ULL) ? 64u : (uint32_t)__builtin_clzll(x);
}

// Pure-integer floor(sqrt(x)) for x < 2^64 (zero FP, zero v_sqrt!)
DEV uint64_t isqrt64(uint64_t x) {
    uint64_t res = 0ULL;
    uint64_t bit = 1ULL << 62;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 32u; ++i) {
        uint64_t trial = res + bit;
        res >>= 1;
        if (x >= trial) {
            x -= trial;
            res += bit;
        }
        bit >>= 2;
    }
    return res;
}

// Pure-integer floor(cbrt(x)) for x < 2^36 via 12-bit binary search (zero div/FP!)
DEV uint64_t icbrt36(uint64_t x) {
    uint64_t lo = 0ULL;
    uint64_t hi = 4096ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 12u; ++i) {
        uint64_t mid = (lo + hi) >> 1;
        uint64_t cube = mid * mid * mid;
        if (cube <= x) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return lo;
}

// Pure shift-subtract integer divisibility test (no `/` or `%` -> zero v_rcp_f32!)
DEV uint32_t is_div_u16(uint32_t n, uint32_t d) {
    uint32_t r = n;
    #pragma clang loop unroll(disable)
    for (int32_t bit = 8; bit >= 0; --bit) {
        uint32_t sub = d << (uint32_t)bit;
        if (r >= sub) {
            r -= sub;
        }
    }
    return (r == 0u) ? 1u : 0u;
}

// Pure GF(2)[x] polynomial divisibility test for small 9-bit polynomials (deg <= 8)
DEV uint32_t is_gf2_div_u16(uint32_t n, uint32_t d) {
    if (d == 0u) return 0u;
    uint32_t deg_d = 31u - (uint32_t)__builtin_clz(d);
    uint32_t r = n;
    #pragma clang loop unroll(disable)
    for (int32_t bit = 8; bit >= 0; --bit) {
        if ((uint32_t)bit < deg_d) break;
        if ((r >> (uint32_t)bit) & 1u) {
            r ^= (d << ((uint32_t)bit - deg_d));
        }
    }
    return (r == 0u) ? 1u : 0u;
}

// ---------------------------------------------------------------------------
// Kernel 1: `bb3_rh_carry_twin_eval` (64 B aligned CarryTwinRec)
// ---------------------------------------------------------------------------

struct alignas(64) CarryTwinRec {
    uint64_t work_id;
    uint64_t mul_lo;
    uint64_t clmul_lo;
    uint64_t carry_diff_hi;
    int64_t  quadric_rem_z;
    uint64_t quadric_rem_f2;
    uint32_t carry_popcount;
    uint32_t frob_defect_flags;
    uint32_t sigma_z_small;
    uint32_t sigma_f2_small;
};

static_assert(sizeof(CarryTwinRec) == 64, "CarryTwinRec must be 64 B");

KERNEL void bb3_rh_carry_twin_eval(
    uint64_t seed,
    uint64_t epoch,
    uint64_t kernel_id,
    uint64_t start_work_id,
    uint32_t count,
    CarryTwinRec* out_recs
) {
    uint32_t tid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (tid >= count) return;

    uint64_t wid = start_work_id + (uint64_t)tid;
    uint64_t st = bb3_sg3_rng_seed(seed, epoch, kernel_id, wid);
    uint64_t a = sm64_next(st);
    uint64_t b = sm64_next(st);
    uint64_t raw_n = sm64_next(st);

    // 1. Carried Z vs Carry-less F_2[x] multiplication & carry defect
    uint64_t m_lo = 0ULL, m_hi = 0ULL;
    uint64_t c_lo = 0ULL, c_hi = 0ULL;
    mul64_wide(a, b, m_lo, m_hi);
    clmul64_wide(a, b, c_lo, c_hi);

    uint64_t diff_lo = m_lo ^ c_lo;
    uint64_t diff_hi = m_hi ^ c_hi;
    uint32_t c_pop = popcount64(diff_lo) + popcount64(diff_hi);

    // 2. Frobenius linearity check:
    //    F_2[x]: clmul(a^b, a^b) ^ clmul(a,a) ^ clmul(b,b) == 0 ALWAYS!
    //    Z     : (a+b)^2 ^ a^2 ^ b^2 (nonzero whenever 2*a*b + carries != 0)
    uint64_t fs_lo = 0ULL, fs_hi = 0ULL;
    uint64_t fa_lo = 0ULL, fa_hi = 0ULL;
    uint64_t fb_lo = 0ULL, fb_hi = 0ULL;
    clmul64_wide(a ^ b, a ^ b, fs_lo, fs_hi);
    clmul64_wide(a, a, fa_lo, fa_hi);
    clmul64_wide(b, b, fb_lo, fb_hi);
    uint64_t frob_f2_err = (fs_lo ^ fa_lo ^ fb_lo) | (fs_hi ^ fa_hi ^ fb_hi);

    uint64_t sum_ab = a + b;
    uint64_t z_frob_def = (sum_ab * sum_ab) ^ (a * a) ^ (b * b);
    uint32_t add_carry_pop = popcount64(sum_ab ^ (a ^ b));
    uint32_t frob_flags = ((frob_f2_err != 0ULL) ? 1u : 0u)
                        | ((z_frob_def != 0ULL) ? 2u : 0u)
                        | ((add_carry_pop & 0xFFu) << 8);

    // 3. Elementary `qN = M^k + R` path-quadric decomposition (k in {2, 3}, q in {1, 3, 5, 7})
    uint64_t q = 1ULL + ((wid & 3ULL) << 1);  // {1, 3, 5, 7}
    uint32_t k_is_3 = (uint32_t)((wid >> 2) & 1ULL);
    uint64_t N_val = ((raw_n & 0xFFFFFFFEULL) | 1ULL) + 2ULL;  // odd in [3 .. 2^32 + 1]
    uint64_t qN = q * N_val;
    int64_t rem_z = 0LL;
    uint64_t rem_f2 = 0ULL;

    if (k_is_3 == 0u) {
        uint64_t m0 = isqrt64(qN);
        uint64_t p0 = m0 * m0;
        uint64_t m1 = m0 + 1ULL;
        uint64_t p1 = m1 * m1;
        uint64_t d0 = qN - p0;
        uint64_t d1 = p1 - qN;
        uint64_t m_near = (d0 <= d1) ? m0 : m1;
        rem_z = (d0 <= d1) ? (int64_t)d0 : -(int64_t)d1;

        uint64_t cl_qn_lo = 0ULL, cl_qn_hi = 0ULL;
        uint64_t cl_m2_lo = 0ULL, cl_m2_hi = 0ULL;
        clmul64_wide(q, N_val, cl_qn_lo, cl_qn_hi);
        clmul64_wide(m_near, m_near, cl_m2_lo, cl_m2_hi);
        rem_f2 = cl_qn_lo ^ cl_m2_lo;
    } else {
        uint64_t m0 = icbrt36(qN);
        uint64_t p0 = m0 * m0 * m0;
        uint64_t m1 = m0 + 1ULL;
        uint64_t p1 = m1 * m1 * m1;
        uint64_t d0 = qN - p0;
        uint64_t d1 = p1 - qN;
        uint64_t m_near = (d0 <= d1) ? m0 : m1;
        rem_z = (d0 <= d1) ? (int64_t)d0 : -(int64_t)d1;

        uint64_t cl_qn_lo = 0ULL, cl_qn_hi = 0ULL;
        uint64_t cl_m2_lo = 0ULL, cl_m2_hi = 0ULL;
        uint64_t cl_m3_lo = 0ULL, cl_m3_hi = 0ULL;
        clmul64_wide(q, N_val, cl_qn_lo, cl_qn_hi);
        clmul64_wide(m_near, m_near, cl_m2_lo, cl_m2_hi);
        clmul64_wide(cl_m2_lo, m_near, cl_m3_lo, cl_m3_hi);
        rem_f2 = cl_qn_lo ^ cl_m3_lo;
    }

    // 4. Small-window divisor-carry twin: sigma_Z(n) vs sigma_{F_2[x]}(n) for n in [2..257]
    uint32_t n_sm = 2u + (uint32_t)(wid & 255ULL);
    uint32_t sig_z = 0u;
    uint32_t sig_f2 = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t d = 1u; d <= n_sm; ++d) {
        if (is_div_u16(n_sm, d)) {
            sig_z += d;
        }
        if (is_gf2_div_u16(n_sm, d)) {
            // Norm of polynomial d over F_2[x] is 2^{deg(d)}
            uint32_t deg = 31u - (uint32_t)__builtin_clz(d);
            sig_f2 += (1u << deg);
        }
    }

    CarryTwinRec rec;
    rec.work_id = wid;
    rec.mul_lo = m_lo;
    rec.clmul_lo = c_lo;
    rec.carry_diff_hi = diff_hi;
    rec.quadric_rem_z = rem_z;
    rec.quadric_rem_f2 = rem_f2;
    rec.carry_popcount = c_pop;
    rec.frob_defect_flags = frob_flags;
    rec.sigma_z_small = sig_z;
    rec.sigma_f2_small = sig_f2;
    out_recs[tid] = rec;
}

// ---------------------------------------------------------------------------
// Kernel 2: `bb3_rh_beurling_litmus_eval` (32 B aligned BeurlingEvalRec)
// ---------------------------------------------------------------------------

struct alignas(32) BeurlingEvalRec {
    int64_t  q_f2_lo;
    int64_t  q_z_lo;
    int64_t  q_beurling_lo;
    uint64_t flags;
};

static_assert(sizeof(BeurlingEvalRec) == 32, "BeurlingEvalRec must be 32 B");

DEV void eval_quad_8x8_s128(
    const int64_t* W,
    const int32_t* c,
    uint64_t& acc_lo,
    int64_t& acc_hi
) {
    uint64_t alo = 0ULL;
    int64_t ahi = 0LL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 8u; ++i) {
        int64_t ci = (int64_t)c[i];
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < 8u; ++j) {
            int64_t cj = (int64_t)c[j];
            int64_t cij = ci * cj;
            int64_t wij = W[(i << 3) + j];
            // Exact signed 64x64 -> 128 product
            uint32_t neg = ((cij < 0LL) ^ (wij < 0LL)) ? 1u : 0u;
            uint64_t ua = (cij < 0LL) ? (0ULL - (uint64_t)cij) : (uint64_t)cij;
            uint64_t ub = (wij < 0LL) ? (0ULL - (uint64_t)wij) : (uint64_t)wij;
            uint64_t plo = 0ULL, phi = 0ULL;
            mul64_wide(ua, ub, plo, phi);
            uint64_t slo = plo;
            uint64_t shi = phi;
            if (neg && (plo != 0ULL || phi != 0ULL)) {
                slo = 0ULL - plo;
                shi = ~phi + ((slo == 0ULL) ? 1ULL : 0ULL);
            }
            uint64_t nlo = alo + slo;
            uint64_t carry = (nlo < alo) ? 1ULL : 0ULL;
            alo = nlo;
            ahi = ahi + (int64_t)shi + (int64_t)carry;
        }
    }
    acc_lo = alo;
    acc_hi = ahi;
}

KERNEL void bb3_rh_beurling_litmus_eval(
    const int64_t* W_f2,
    const int64_t* W_z,
    const int64_t* W_beurling,
    const int32_t* cands,
    uint32_t num_cands,
    BeurlingEvalRec* out_recs
) {
    uint32_t tid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (tid >= num_cands) return;

    const int32_t* c = cands + ((uint64_t)tid << 3);
    uint64_t lo_f2 = 0ULL, lo_z = 0ULL, lo_b = 0ULL;
    int64_t hi_f2 = 0LL, hi_z = 0LL, hi_b = 0LL;

    eval_quad_8x8_s128(W_f2, c, lo_f2, hi_f2);
    eval_quad_8x8_s128(W_z, c, lo_z, hi_z);
    eval_quad_8x8_s128(W_beurling, c, lo_b, hi_b);

    uint64_t neg_f2 = (hi_f2 < 0LL) ? 1ULL : 0ULL;
    uint64_t neg_z = (hi_z < 0LL) ? 1ULL : 0ULL;
    uint64_t neg_b = (hi_b < 0LL) ? 1ULL : 0ULL;
    uint64_t disc = ((neg_f2 == 0ULL) && (neg_z == 0ULL) && (neg_b == 1ULL)) ? 1ULL : 0ULL;

    BeurlingEvalRec rec;
    rec.q_f2_lo = (int64_t)lo_f2;
    rec.q_z_lo = (int64_t)lo_z;
    rec.q_beurling_lo = (int64_t)lo_b;
    rec.flags = neg_f2 | (neg_z << 1) | (neg_b << 2) | (disc << 3);
    out_recs[tid] = rec;
}

// ---------------------------------------------------------------------------
// Kernel 3: `bb3_rh_dball_batch_add` (Exact `DBall<1>` Bit-Identical to CPU)
// ---------------------------------------------------------------------------

static constexpr int64_t DB_EMAX = 268435456LL;  // 2^28

DEV int64_t decode_i30_dev(uint64_t raw30) {
    uint64_t x = raw30 & 0x3FFFFFFFULL;
    return (x & 0x20000000ULL) ? (int64_t)(x | 0xFFFFFFFFC0000000ULL) : (int64_t)x;
}

DEV uint32_t rad_add_dev(
    uint64_t r1, int64_t e1,
    uint64_t r2, int64_t e2,
    uint64_t& ro, int64_t& eo
) {
    if (r1 == 0ULL) {
        ro = r2;
        eo = (r2 == 0ULL) ? 0LL : e2;
        return (eo < -DB_EMAX || eo > DB_EMAX) ? 1u : 0u;
    }
    if (r2 == 0ULL) {
        ro = r1;
        eo = e1;
        return (eo < -DB_EMAX || eo > DB_EMAX) ? 1u : 0u;
    }
    if (e1 < e2) {
        uint64_t tr = r1; r1 = r2; r2 = tr;
        int64_t te = e1; e1 = e2; e2 = te;
    }
    uint64_t d = (uint64_t)(e1 - e2);
    if (d >= 64ULL) {
        uint64_t s = r1 + 1ULL;
        if (s == 0ULL) {
            ro = 1ULL << 63;
            eo = e1 + 1LL;
        } else {
            ro = s;
            eo = e1;
        }
        return (eo > DB_EMAX) ? 1u : 0u;
    }
    uint64_t r2_hi = r2 >> d;
    uint64_t sticky = (d > 0ULL && ((r2 << (64ULL - d)) != 0ULL)) ? 1ULL : 0ULL;
    uint64_t s1 = r1 + r2_hi;
    uint64_t c1 = (s1 < r1) ? 1ULL : 0ULL;
    uint64_t s2 = s1 + sticky;
    uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
    uint64_t cout = c1 | c2;
    if (cout == 0ULL) {
        ro = s2;
        eo = e1;
        return (eo > DB_EMAX) ? 1u : 0u;
    }
    uint64_t rem0 = s2 & 1ULL;
    uint64_t r_tmp = (1ULL << 63) | (s2 >> 1);
    uint64_t r_fin = r_tmp + rem0;
    uint64_t extra = (r_fin < r_tmp) ? 1ULL : 0ULL;
    ro = extra ? (1ULL << 63) : r_fin;
    eo = e1 + 1LL + (int64_t)extra;
    return (eo > DB_EMAX) ? 1u : 0u;
}

DEV void norm_db1(uint64_t& m, int64_t& em, uint64_t& sg) {
    if (m == 0ULL) {
        em = 0LL;
        sg = 0ULL;
        return;
    }
    uint32_t lz = clz64_safe(m);
    if (lz == 0u) return;
    int64_t avail = em + DB_EMAX;
    if (avail <= 0LL) return;
    uint32_t sh = ((int64_t)lz < avail) ? lz : (uint32_t)avail;
    m <<= sh;
    em -= (int64_t)sh;
}

KERNEL void bb3_rh_dball_batch_add(
    const uint64_t* a_words,
    const uint64_t* b_words,
    uint32_t count,
    uint64_t* out_words
) {
    uint32_t tid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (tid >= count) return;

    uint64_t base = (uint64_t)tid * 3ULL;
    uint64_t aw0 = a_words[base + 0ULL];
    uint64_t arm = a_words[base + 1ULL];
    uint64_t am  = a_words[base + 2ULL];
    uint64_t bw0 = b_words[base + 0ULL];
    uint64_t brm = b_words[base + 1ULL];
    uint64_t bm  = b_words[base + 2ULL];

    uint64_t a_l2 = (aw0 >> 62) & 3ULL;
    uint64_t b_l2 = (bw0 >> 62) & 3ULL;
    uint64_t a_tr = (aw0 >> 31) & 1ULL;
    uint64_t b_tr = (bw0 >> 31) & 1ULL;
    int64_t a_em = decode_i30_dev(aw0 & 0x3FFFFFFFULL);
    int64_t a_er = decode_i30_dev((aw0 >> 32) & 0x3FFFFFFFULL);
    int64_t b_em = decode_i30_dev(bw0 & 0x3FFFFFFFULL);
    int64_t b_er = decode_i30_dev((bw0 >> 32) & 0x3FFFFFFFULL);
    uint64_t a_sg = (aw0 >> 30) & 1ULL;
    uint64_t b_sg = (bw0 >> 30) & 1ULL;

    uint32_t trapped = (a_l2 != 0ULL || b_l2 != 0ULL || a_tr != 0ULL || b_tr != 0ULL
                        || a_em < -DB_EMAX || a_em > DB_EMAX || a_er < -DB_EMAX || a_er > DB_EMAX
                        || b_em < -DB_EMAX || b_em > DB_EMAX || b_er < -DB_EMAX || b_er > DB_EMAX) ? 1u : 0u;

    if (trapped) {
        out_words[base + 0ULL] = (1ULL << 31);
        out_words[base + 1ULL] = 0ULL;
        out_words[base + 2ULL] = 0ULL;
        return;
    }

    uint64_t orm = 0ULL;
    int64_t oer = 0LL;
    if (rad_add_dev(arm, a_er, brm, b_er, orm, oer)) {
        out_words[base + 0ULL] = (1ULL << 31);
        out_words[base + 1ULL] = 0ULL;
        out_words[base + 2ULL] = 0ULL;
        return;
    }

    norm_db1(am, a_em, a_sg);
    norm_db1(bm, b_em, b_sg);

    uint64_t om = 0ULL;
    int64_t oem = 0LL;
    uint64_t osg = 0ULL;

    if (am == 0ULL) {
        om = bm; oem = b_em; osg = b_sg;
    } else if (bm == 0ULL) {
        om = am; oem = a_em; osg = a_sg;
    } else {
        uint64_t big_m = am, sm_m = bm;
        int64_t big_e = a_em, sm_e = b_em;
        uint64_t big_s = a_sg, sm_s = b_sg;
        if ((b_em > a_em) || (b_em == a_em && bm > am)) {
            big_m = bm; big_e = b_em; big_s = b_sg;
            sm_m = am;  sm_e = a_em;  sm_s = a_sg;
        }
        uint64_t d = (uint64_t)(big_e - sm_e);
        uint64_t sm_al = 0ULL;
        uint32_t sticky = 0u;
        if (d >= 64ULL) {
            sm_al = 0ULL;
            sticky = 1u;
        } else {
            sm_al = sm_m >> d;
            sticky = (d > 0ULL && ((sm_m << (64ULL - d)) != 0ULL)) ? 1u : 0u;
        }

        int64_t err_e = big_e;
        uint32_t err_fl = sticky;
        osg = big_s;
        if (big_s == sm_s) {
            uint64_t s = big_m + sm_al;
            uint64_t cout = (s < big_m) ? 1ULL : 0ULL;
            if (cout) {
                err_fl = (uint32_t)((s & 1ULL) | (uint64_t)sticky);
                om = (1ULL << 63) | (s >> 1);
                oem = big_e + 1LL;
                err_e = oem;
                if (oem > DB_EMAX) {
                    out_words[base + 0ULL] = (1ULL << 31);
                    out_words[base + 1ULL] = 0ULL;
                    out_words[base + 2ULL] = 0ULL;
                    return;
                }
            } else {
                om = s;
                oem = big_e;
            }
        } else {
            om = big_m - sm_al;
            oem = big_e;
        }

        if (err_fl) {
            if (rad_add_dev(orm, oer, 1ULL, err_e, orm, oer)) {
                out_words[base + 0ULL] = (1ULL << 31);
                out_words[base + 1ULL] = 0ULL;
                out_words[base + 2ULL] = 0ULL;
                return;
            }
        }
        norm_db1(om, oem, osg);
    }

    uint64_t w0 = ((uint64_t)oem & 0x3FFFFFFFULL)
                | ((osg & 1ULL) << 30)
                | (((uint64_t)oer & 0x3FFFFFFFULL) << 32);
    out_words[base + 0ULL] = w0;
    out_words[base + 1ULL] = orm;
    out_words[base + 2ULL] = om;
}
