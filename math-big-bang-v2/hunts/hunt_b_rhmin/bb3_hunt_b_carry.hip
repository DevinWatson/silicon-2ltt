// Frontier Hunt B (`RH-Min`) Pure-Silicon GPU Kernels
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernels: ZERO FP types/ops, ZERO scratch spills, ZERO integer divisions,
// VGPR <= 96, LDS <= 32768 B, 100% deterministic per-workgroup LDS reduction (0 global atomics!).
//
// Kernels:
//   1. `bb3_hunt_b_carry_scan_agg`  : >= 10^8 carry-dictionary F_2[x] vs Z evaluations, Frobenius &
//                                     distributivity checks, and `qN = M^k + R` across k in {2, 3, 4}.
//   2. `bb3_hunt_b_beurling6_eval`  : Simultaneous exact signed 128-bit 16x16 Weil quadratic-form
//                                     screening across W_{F_2}, W_Z, and 6 adversarial Beurling systems.
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 \
//       -std=c++17 -Wall -Wextra -Werror hunts/hunt_b_rhmin/bb3_hunt_b_carry.hip \
//       -o E:\math-big-bang-v2\hunts\hsaco\bb3_hunt_b_carry.hsaco

#define DEV static inline __attribute__((device))
#define LDS __attribute__((shared))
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

DEV uint64_t clmul64_lo(uint64_t a, uint64_t b) {
    uint64_t rlo = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 64u; ++i) {
        uint64_t mask = 0ULL - ((b >> i) & 1ULL);
        rlo ^= ((a << i) & mask);
    }
    return rlo;
}

DEV uint32_t popcount64(uint64_t x) {
    return (uint32_t)__builtin_popcountll(x);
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

// Pure-integer floor(x^{1/4}) = isqrt(isqrt(x)) (exact for all x < 2^64!)
DEV uint64_t iqrt64(uint64_t x) {
    return isqrt64(isqrt64(x));
}

// ---------------------------------------------------------------------------
// Deterministic 256-Thread Workgroup LDS Tree Reductions (Zero Global Atomics)
// ---------------------------------------------------------------------------

DEV uint64_t wg_reduce_sum(uint64_t* smem, uint32_t ltid, uint64_t val) {
    smem[ltid] = val;
    __builtin_amdgcn_s_barrier();
    #pragma clang loop unroll(disable)
    for (uint32_t s = 128u; s > 0u; s >>= 1) {
        if (ltid < s) {
            smem[ltid] += smem[ltid + s];
        }
        __builtin_amdgcn_s_barrier();
    }
    uint64_t out = smem[0];
    __builtin_amdgcn_s_barrier();
    return out;
}

DEV uint64_t wg_reduce_xor(uint64_t* smem, uint32_t ltid, uint64_t val) {
    smem[ltid] = val;
    __builtin_amdgcn_s_barrier();
    #pragma clang loop unroll(disable)
    for (uint32_t s = 128u; s > 0u; s >>= 1) {
        if (ltid < s) {
            smem[ltid] ^= smem[ltid + s];
        }
        __builtin_amdgcn_s_barrier();
    }
    uint64_t out = smem[0];
    __builtin_amdgcn_s_barrier();
    return out;
}

// ---------------------------------------------------------------------------
// Kernel 1: `bb3_hunt_b_carry_scan_agg` (128 B CarryGroupAgg per 256 threads)
// ---------------------------------------------------------------------------

struct alignas(64) CarryGroupAgg {
    uint64_t w[16];
};

static_assert(sizeof(CarryGroupAgg) == 128, "CarryGroupAgg must be 128 B");

KERNEL void bb3_hunt_b_carry_scan_agg(
    uint64_t seed,
    uint64_t epoch,
    uint64_t kernel_id,
    uint64_t start_work_id,
    uint32_t count,
    CarryGroupAgg* out_groups
) {
    LDS uint64_t smem[256];
    uint32_t ltid = __builtin_amdgcn_workitem_id_x();
    uint32_t wg = __builtin_amdgcn_workgroup_id_x();
    uint32_t gid = wg * 256u + ltid;
    uint32_t active = (gid < count) ? 1u : 0u;

    uint64_t c_pop = 0ULL;
    uint64_t add_c_pop = 0ULL;
    uint64_t frob_f2_err = 0ULL;
    uint64_t frob_z_nz = 0ULL;
    uint64_t dist_f2_err = 0ULL;
    uint64_t dist_z_nz = 0ULL;
    uint64_t env_viol = 0ULL;
    uint64_t k2_zero = 0ULL;
    uint64_t k3_zero = 0ULL;
    uint64_t k4_zero = 0ULL;
    uint64_t small_r = 0ULL;
    uint64_t f2_zero = 0ULL;
    uint64_t qn_c_pop = 0ULL;
    uint64_t digest = 0ULL;

    if (active) {
        uint64_t wid = start_work_id + (uint64_t)gid;
        uint64_t st = bb3_sg3_rng_seed(seed, epoch, kernel_id, wid);
        uint64_t a = sm64_next(st);
        uint64_t b = sm64_next(st);
        uint64_t c = sm64_next(st);
        uint64_t raw_n = sm64_next(st);

        // 1. Carried Z vs Carry-Free F_2[x] multiplication
        uint64_t m_lo = 0ULL, m_hi = 0ULL;
        uint64_t cl_lo = 0ULL, cl_hi = 0ULL;
        mul64_wide(a, b, m_lo, m_hi);
        clmul64_wide(a, b, cl_lo, cl_hi);
        c_pop = (uint64_t)(popcount64(m_lo ^ cl_lo) + popcount64(m_hi ^ cl_hi));

        // 2. Addition carry defect & Frobenius linearity:
        //    F_2[x]: clmul(a^b, a^b) == clmul(a, a) ^ clmul(b, b) (both lo and hi!)
        uint64_t sum_ab = a + b;
        add_c_pop = (uint64_t)popcount64(sum_ab ^ (a ^ b));
        uint64_t fs_lo = 0ULL, fs_hi = 0ULL;
        uint64_t fa_lo = 0ULL, fa_hi = 0ULL;
        uint64_t fb_lo = 0ULL, fb_hi = 0ULL;
        clmul64_wide(a ^ b, a ^ b, fs_lo, fs_hi);
        clmul64_wide(a, a, fa_lo, fa_hi);
        clmul64_wide(b, b, fb_lo, fb_hi);
        if (((fs_lo ^ fa_lo ^ fb_lo) | (fs_hi ^ fa_hi ^ fb_hi)) != 0ULL) {
            frob_f2_err = 1ULL;
        }
        uint64_t z_frob = (sum_ab * sum_ab) ^ (a * a) ^ (b * b);
        if (z_frob != 0ULL) {
            frob_z_nz = 1ULL;
        }

        // 3. Carry-free right-distributivity: clmul_lo(a, b ^ c) == clmul_lo(a, b) ^ clmul_lo(a, c)
        uint64_t d_lhs = clmul64_lo(a, b ^ c);
        uint64_t d_ac = clmul64_lo(a, c);
        if ((d_lhs ^ cl_lo ^ d_ac) != 0ULL) {
            dist_f2_err = 1ULL;
        }
        if (((a * (b ^ c)) ^ m_lo ^ (a * c)) != 0ULL) {
            dist_z_nz = 1ULL;
        }

        // 4. `qN = M^k + R` across k in {2, 3, 4} and q in {1, 3, 5, 7}
        uint64_t q = 1ULL + ((wid & 3ULL) << 1);
        uint32_t k_sel = (uint32_t)((wid >> 2) & 3ULL);  // 0,3 -> k=2; 1 -> k=3; 2 -> k=4
        uint64_t n_val = ((raw_n & 0xFFFFFFFEULL) | 1ULL) + 2ULL;
        uint64_t qn = q * n_val;
        uint64_t cl_qn = clmul64_lo(q, n_val);
        qn_c_pop = (uint64_t)popcount64(qn ^ cl_qn);

        uint64_t m0 = 0ULL;
        uint64_t p0 = 0ULL;
        uint64_t p1 = 0ULL;
        uint64_t m1 = 0ULL;
        if (k_sel == 1u) {
            m0 = icbrt36(qn);
            m1 = m0 + 1ULL;
            p0 = m0 * m0 * m0;
            p1 = m1 * m1 * m1;
        } else if (k_sel == 2u) {
            m0 = iqrt64(qn);
            m1 = m0 + 1ULL;
            uint64_t m0_2 = m0 * m0;
            uint64_t m1_2 = m1 * m1;
            p0 = m0_2 * m0_2;
            p1 = m1_2 * m1_2;
        } else {
            m0 = isqrt64(qn);
            m1 = m0 + 1ULL;
            p0 = m0 * m0;
            p1 = m1 * m1;
        }

        uint64_t d0 = qn - p0;
        uint64_t d1 = p1 - qn;
        uint64_t m_near = (d0 <= d1) ? m0 : m1;
        uint64_t abs_r = (d0 <= d1) ? d0 : d1;
        int64_t rem_z = (d0 <= d1) ? (int64_t)d0 : -(int64_t)d1;
        uint64_t gap = p1 - p0;

        if ((abs_r << 1) > gap) {
            env_viol = 1ULL;
        }
        if (abs_r == 0ULL) {
            if (k_sel == 1u) k3_zero = 1ULL;
            else if (k_sel == 2u) k4_zero = 1ULL;
            else k2_zero = 1ULL;
        }
        if (abs_r <= m_near) {
            small_r = 1ULL;
        }

        uint64_t cl_m2 = clmul64_lo(m_near, m_near);
        uint64_t cl_mk = cl_m2;
        if (k_sel == 1u) {
            cl_mk = clmul64_lo(cl_m2, m_near);
        } else if (k_sel == 2u) {
            cl_mk = clmul64_lo(cl_m2, cl_m2);
        }
        uint64_t rem_f2 = cl_qn ^ cl_mk;
        if (rem_f2 == 0ULL) {
            f2_zero = 1ULL;
        }

        digest = m_lo ^ cl_lo ^ (m_hi << 1) ^ (uint64_t)rem_z ^ rem_f2 ^ d_lhs;
    }

    uint64_t g_act   = wg_reduce_sum(smem, ltid, (uint64_t)active);
    uint64_t g_cpop  = wg_reduce_sum(smem, ltid, c_pop);
    uint64_t g_apop  = wg_reduce_sum(smem, ltid, add_c_pop);
    uint64_t g_ff2   = wg_reduce_sum(smem, ltid, frob_f2_err);
    uint64_t g_fz    = wg_reduce_sum(smem, ltid, frob_z_nz);
    uint64_t g_df2   = wg_reduce_sum(smem, ltid, dist_f2_err);
    uint64_t g_dz    = wg_reduce_sum(smem, ltid, dist_z_nz);
    uint64_t g_env   = wg_reduce_sum(smem, ltid, env_viol);
    uint64_t g_k2z   = wg_reduce_sum(smem, ltid, k2_zero);
    uint64_t g_k3z   = wg_reduce_sum(smem, ltid, k3_zero);
    uint64_t g_k4z   = wg_reduce_sum(smem, ltid, k4_zero);
    uint64_t g_smr   = wg_reduce_sum(smem, ltid, small_r);
    uint64_t g_f2z   = wg_reduce_sum(smem, ltid, f2_zero);
    uint64_t g_qnp   = wg_reduce_sum(smem, ltid, qn_c_pop);
    uint64_t g_dig   = wg_reduce_xor(smem, ltid, digest);

    if (ltid == 0u) {
        CarryGroupAgg rec;
        rec.w[0] = start_work_id + (uint64_t)(wg * 256u);
        rec.w[1] = g_act;
        rec.w[2] = g_cpop;
        rec.w[3] = g_apop;
        rec.w[4] = g_ff2;
        rec.w[5] = g_fz;
        rec.w[6] = g_df2;
        rec.w[7] = g_dz;
        rec.w[8] = g_env;
        rec.w[9] = g_k2z;
        rec.w[10] = g_k3z;
        rec.w[11] = g_k4z;
        rec.w[12] = g_smr;
        rec.w[13] = g_f2z;
        rec.w[14] = g_qnp;
        rec.w[15] = g_dig;
        out_groups[wg] = rec;
    }
}

// ---------------------------------------------------------------------------
// Kernel 2: `bb3_hunt_b_beurling6_eval` (16x16 Exact 128-bit Across 8 Systems)
// ---------------------------------------------------------------------------

struct alignas(64) Beurling6GroupAgg {
    uint64_t w[16];
};

static_assert(sizeof(Beurling6GroupAgg) == 128, "Beurling6GroupAgg must be 128 B");

DEV void eval_quad_16x16_packed_s128(
    const int64_t* W,
    uint64_t c_packed,
    uint64_t& acc_lo,
    int64_t& acc_hi
) {
    uint64_t alo = 0ULL;
    int64_t ahi = 0LL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 16u; ++i) {
        uint32_t ni = (uint32_t)((c_packed >> (i << 2)) & 0xFULL);
        int64_t ci = (ni == 15u) ? 0LL : ((int64_t)ni - 7LL);
        if (ci == 0LL) continue;
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < 16u; ++j) {
            uint32_t nj = (uint32_t)((c_packed >> (j << 2)) & 0xFULL);
            int64_t cj = (nj == 15u) ? 0LL : ((int64_t)nj - 7LL);
            if (cj == 0LL) continue;
            int64_t cij = ci * cj;
            int64_t wij = W[(i << 4) + j];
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

KERNEL void bb3_hunt_b_beurling6_eval(
    const int64_t* W_all,
    uint64_t seed,
    uint64_t epoch,
    uint64_t kernel_id,
    uint64_t start_work_id,
    uint32_t count,
    Beurling6GroupAgg* out_groups
) {
    // 16 KiB for 8 matrices (8 * 256 * 8 B) + 2 KiB for reduction = 18 KiB <= 32 KiB LDS!
    LDS int64_t lds_w[2048];
    LDS uint64_t smem[256];

    uint32_t ltid = __builtin_amdgcn_workitem_id_x();
    uint32_t wg = __builtin_amdgcn_workgroup_id_x();
    uint32_t gid = wg * 256u + ltid;
    uint32_t active = (gid < count) ? 1u : 0u;

    // Cooperative load of all 8 16x16 matrices into LDS
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 8u; ++k) {
        uint32_t idx = (k << 8) + ltid;
        lds_w[idx] = W_all[idx];
    }
    __builtin_amdgcn_s_barrier();

    uint32_t neg_mask = 0u;
    uint64_t digest = 0ULL;

    if (active) {
        uint64_t wid = start_work_id + (uint64_t)gid;
        uint64_t st = bb3_sg3_rng_seed(seed, epoch, kernel_id, wid);
        uint64_t c_packed = sm64_next(st);
        // Apply sparsity mask on half of work items to probe both sparse and dense directions!
        if ((wid & 1ULL) != 0ULL) {
            uint64_t sp = sm64_next(st);
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < 16u; ++i) {
                if (((sp >> (i << 1)) & 3ULL) != 0ULL) {
                    // Set nibble i to 15 (which decodes to 0!)
                    c_packed |= (0xFULL << (i << 2));
                }
            }
        }

        #pragma clang loop unroll(disable)
        for (uint32_t m = 0u; m < 8u; ++m) {
            uint64_t qlo = 0ULL;
            int64_t qhi = 0LL;
            eval_quad_16x16_packed_s128(lds_w + (m << 8), c_packed, qlo, qhi);
            if (qhi < 0LL) {
                neg_mask |= (1u << m);
            }
            digest ^= (qlo + (uint64_t)m);
        }
    }

    uint32_t f2_z_ok = (active && ((neg_mask & 3u) == 0u)) ? 1u : 0u;

    uint64_t g0 = wg_reduce_sum(smem, ltid, (uint64_t)((neg_mask >> 0) & 1u));
    uint64_t g1 = wg_reduce_sum(smem, ltid, (uint64_t)((neg_mask >> 1) & 1u));
    uint64_t g2 = wg_reduce_sum(smem, ltid, (uint64_t)((neg_mask >> 2) & 1u));
    uint64_t g3 = wg_reduce_sum(smem, ltid, (uint64_t)((neg_mask >> 3) & 1u));
    uint64_t g4 = wg_reduce_sum(smem, ltid, (uint64_t)((neg_mask >> 4) & 1u));
    uint64_t g5 = wg_reduce_sum(smem, ltid, (uint64_t)((neg_mask >> 5) & 1u));
    uint64_t g6 = wg_reduce_sum(smem, ltid, (uint64_t)((neg_mask >> 6) & 1u));
    uint64_t g7 = wg_reduce_sum(smem, ltid, (uint64_t)((neg_mask >> 7) & 1u));

    uint64_t d0 = wg_reduce_sum(smem, ltid, (uint64_t)(f2_z_ok & ((neg_mask >> 2) & 1u)));
    uint64_t d1 = wg_reduce_sum(smem, ltid, (uint64_t)(f2_z_ok & ((neg_mask >> 3) & 1u)));
    uint64_t d2 = wg_reduce_sum(smem, ltid, (uint64_t)(f2_z_ok & ((neg_mask >> 4) & 1u)));
    uint64_t d3 = wg_reduce_sum(smem, ltid, (uint64_t)(f2_z_ok & ((neg_mask >> 5) & 1u)));
    uint64_t d4 = wg_reduce_sum(smem, ltid, (uint64_t)(f2_z_ok & ((neg_mask >> 6) & 1u)));
    uint64_t d5 = wg_reduce_sum(smem, ltid, (uint64_t)(f2_z_ok & ((neg_mask >> 7) & 1u)));
    uint64_t g_act = wg_reduce_sum(smem, ltid, (uint64_t)active);
    uint64_t g_dig = wg_reduce_xor(smem, ltid, digest);

    if (ltid == 0u) {
        Beurling6GroupAgg rec;
        rec.w[0] = g0;
        rec.w[1] = g1;
        rec.w[2] = g2;
        rec.w[3] = g3;
        rec.w[4] = g4;
        rec.w[5] = g5;
        rec.w[6] = g6;
        rec.w[7] = g7;
        rec.w[8] = d0;
        rec.w[9] = d1;
        rec.w[10] = d2;
        rec.w[11] = d3;
        rec.w[12] = d4;
        rec.w[13] = d5;
        rec.w[14] = g_act;
        rec.w[15] = g_dig;
        out_groups[wg] = rec;
    }
}
