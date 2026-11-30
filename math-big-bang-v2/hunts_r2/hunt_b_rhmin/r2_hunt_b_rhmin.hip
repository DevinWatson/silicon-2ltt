// Round-2 Frontier Hunt B (`RH-Min`) Pure-Silicon Native GPU Harvester Kernel
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32, R2_ABI_V1, hunt_id = 2).
//
// Strict Pure-Silicon Guarantees:
//   - ZERO floating-point types, headers, literals, or AMDGCN FP instructions
//   - ZERO integer division/modulo by runtime divisors (exact binary restoring div only)
//   - ZERO scratch/stack spills (private_segment_fixed_size = 0, uses_dynamic_stack = false)
//   - Wave32, LDS <= 32768 B, VGPR <= 96
//   - 100% deterministic associative/commutative stats & LDS workgroup champion selection
//
// Three concurrent sub-tracks (assigned per workgroup -> zero warp divergence!):
//   kind_id = 1: Deep u128 Carry-Dictionary, F_2[x] clmul twins, Kummer conservation,
//                & qN = M^k + R extremal resonance scanner across k = 2..8
//   kind_id = 2: 16-Beurling-System simultaneous invariant falsifier up to k = 64
//                (Li linear, __int128 Hankel/Turan, 32-dim Weil quadratic, Schur ratios)
//   kind_id = 3: High-width N = 512..1024 dyadic Weil-Toeplitz Rayleigh-quotient descent
//                & exact fixed-point 128-bit Levinson-Durbin Verblunsky spike miner

#include "../native/r2_abi.h"

#define DEV static inline __attribute__((device))
#define LDS __attribute__((shared))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))

typedef unsigned __int128 uint128_t;
typedef __int128 int128_t;

// ---------------------------------------------------------------------------
// Frozen `HBCONST1` Binary Table Offsets (45,184 B, 64-byte aligned)
// ---------------------------------------------------------------------------

static constexpr uint64_t HB_CONST_MAGIC       = 0x3154534E4F434248ULL;
static constexpr uint64_t HB_CONST_TOTAL_BYTES = 45184ULL;

static constexpr uint32_t HB_OFF_LI            = 128u;    // li[18][64] + w32[18][32] + schur32[18][32]
static constexpr uint32_t HB_OFF_W512          = 18560u;  // int64_t[512]
static constexpr uint32_t HB_OFF_W1024         = 26752u;  // int64_t[1024]

// Persistent 64-byte per-slot state in `state_arena`
struct alignas(64) ArenaSlot {
    uint64_t s[8];
};
static_assert(sizeof(ArenaSlot) == 64u, "ArenaSlot must be 64 bytes");

// Ultra-compact register-resident winning witness (only 6 u64 + 2 u32 = 14 VGPRs, ZERO scratch!)
struct CompactWin {
    uint32_t found;
    uint32_t tag;
    int64_t  score_q16;
    uint64_t work_id;
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;
    uint64_t a3;
};

// ---------------------------------------------------------------------------
// Canonical Counter-PRNG: SplitMix64(BLAKE3_u64("SG3:RNG", seed||ep||kid||wid))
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

DEV uint64_t sg3_rng_seed(uint64_t seed, uint64_t epoch, uint64_t kernel_id, uint64_t work_id) {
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

DEV uint32_t popcount64(uint64_t x) {
    return (uint32_t)__builtin_popcountll(x);
}

// ---------------------------------------------------------------------------
// Pure-Integer 128-Bit Carried, Carry-Less (F_2[x]), Roots, & Restoring Div
// ---------------------------------------------------------------------------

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

DEV uint128_t clmul_pow_128(uint64_t base, uint32_t k) {
    uint64_t rlo = 1ULL;
    uint64_t rhi = 0ULL;
    uint64_t plo = base;
    uint64_t phi = 0ULL;
    uint32_t e = k;
    #pragma clang loop unroll(disable)
    while (e > 0u) {
        if ((e & 1u) != 0u) {
            uint64_t t00_lo = 0ULL, t00_hi = 0ULL;
            clmul64_wide(rlo, plo, t00_lo, t00_hi);
            uint64_t t01 = clmul64_lo(rlo, phi);
            uint64_t t10 = clmul64_lo(rhi, plo);
            rlo = t00_lo;
            rhi = t00_hi ^ t01 ^ t10;
        }
        e >>= 1;
        if (e > 0u) {
            uint64_t s00_lo = 0ULL, s00_hi = 0ULL;
            clmul64_wide(plo, plo, s00_lo, s00_hi);
            plo = s00_lo;
            phi = s00_hi;
        }
    }
    return ((uint128_t)rhi << 64) | (uint128_t)rlo;
}

DEV uint128_t ipow128(uint64_t m, uint32_t k) {
    uint128_t res = (uint128_t)1ULL;
    uint128_t base = (uint128_t)m;
    uint32_t e = k;
    #pragma clang loop unroll(disable)
    while (e > 0u) {
        if ((e & 1u) != 0u) {
            res *= base;
        }
        e >>= 1;
        if (e > 0u) {
            base *= base;
        }
    }
    return res;
}

DEV uint64_t iroot128_k(uint128_t x, uint32_t k) {
    uint32_t max_bits = 60u;
    if (k == 3u) max_bits = 38u;
    else if (k == 4u) max_bits = 30u;
    else if (k == 5u) max_bits = 24u;
    else if (k == 6u) max_bits = 20u;
    else if (k == 7u) max_bits = 17u;
    else if (k == 8u) max_bits = 15u;

    uint64_t lo = 0ULL;
    uint64_t hi = 1ULL << max_bits;
    #pragma clang loop unroll(disable)
    for (uint32_t step = 0u; step < max_bits; ++step) {
        uint64_t mid = (lo + hi) >> 1;
        uint128_t p = ipow128(mid, k);
        if (p <= x) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return lo;
}

DEV uint64_t udiv_frac_q(uint64_t num, uint64_t den, uint32_t shift) {
    uint64_t rem = num;
    uint64_t quo = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t b = 0u; b < shift; ++b) {
        rem <<= 1;
        quo <<= 1;
        if (rem >= den) {
            rem -= den;
            quo |= 1ULL;
        }
    }
    return quo;
}

DEV uint64_t udiv128_cap30(uint128_t num, uint64_t den) {
    uint128_t d128 = (uint128_t)den;
    uint64_t q = 0ULL;
    uint128_t rem = num;
    if (rem >= (d128 << 30)) {
        return 0x3FFFFFFFULL;
    }
    #pragma clang loop unroll(disable)
    for (int32_t b = 29; b >= 0; --b) {
        uint128_t sh = d128 << (uint32_t)b;
        if (rem >= sh) {
            rem -= sh;
            q |= (1ULL << (uint32_t)b);
        }
    }
    return q;
}

// ---------------------------------------------------------------------------
// Deterministic 256-Thread Workgroup LDS Tree Reductions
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

DEV uint64_t wg_reduce_or(uint64_t* smem, uint32_t ltid, uint64_t val) {
    smem[ltid] = val;
    __builtin_amdgcn_s_barrier();
    #pragma clang loop unroll(disable)
    for (uint32_t s = 128u; s > 0u; s >>= 1) {
        if (ltid < s) {
            smem[ltid] |= smem[ltid + s];
        }
        __builtin_amdgcn_s_barrier();
    }
    uint64_t out = smem[0];
    __builtin_amdgcn_s_barrier();
    return out;
}

DEV uint64_t wg_reduce_max(uint64_t* smem, uint32_t ltid, uint64_t val) {
    smem[ltid] = val;
    __builtin_amdgcn_s_barrier();
    #pragma clang loop unroll(disable)
    for (uint32_t s = 128u; s > 0u; s >>= 1) {
        if (ltid < s && smem[ltid + s] > smem[ltid]) {
            smem[ltid] = smem[ltid + s];
        }
        __builtin_amdgcn_s_barrier();
    }
    uint64_t out = smem[0];
    __builtin_amdgcn_s_barrier();
    return out;
}

DEV uint32_t wg_select_best_tid(uint64_t* smem, uint32_t ltid, uint32_t has_hit, int64_t score_q16) {
    uint64_t sc = (has_hit != 0u && score_q16 > 0LL) ? (uint64_t)score_q16 : 0ULL;
    if (sc > 0x0000FFFFFFFFFFFFULL) {
        sc = 0x0000FFFFFFFFFFFFULL;
    }
    uint64_t key = (has_hit != 0u)
        ? ((1ULL << 63) | (sc << 12) | (uint64_t)(255u - ltid))
        : 0ULL;
    uint64_t best_key = wg_reduce_max(smem, ltid, key);
    if ((best_key & (1ULL << 63)) == 0ULL) {
        return 0xFFFFFFFFu;
    }
    return 255u - (uint32_t)(best_key & 0xFFULL);
}

DEV void atomic_max_u64(uint64_t* addr, uint64_t val) {
    uint64_t cur = __atomic_load_n(addr, __ATOMIC_RELAXED);
    #pragma clang loop unroll(disable)
    while (val > cur) {
        if (__atomic_compare_exchange_n(addr, &cur, val, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
            break;
        }
    }
}

// ---------------------------------------------------------------------------
// Kernel 1: `r2_init_state` — Initialize Full Persistent `state_arena`
// ---------------------------------------------------------------------------

KERNEL void r2_init_state(
    uint8_t* state_arena,
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats
) {
    LDS uint64_t smem[256];
    uint32_t ltid = __builtin_amdgcn_workitem_id_x();
    uint32_t wg = __builtin_amdgcn_workgroup_id_x();
    uint32_t gid = wg * 256u + ltid;

    uint64_t err = 0ULL;
    if (cfg->abi_magic != R2_ABI_MAGIC) err |= 0x100ULL;
    if (cfg->hunt_id != R2_HUNT_ID_RHMIN) err |= 0x200ULL;
    if (cfg->block_threads != 256u) err |= 0x400ULL;
    if (cfg->arena_bytes < 65536ULL) err |= 0x800ULL;
    if (const_buf != nullptr && cfg->const_bytes == HB_CONST_TOTAL_BYTES) {
        uint64_t cmagic = *((const uint64_t*)const_buf);
        if (cmagic != HB_CONST_MAGIC) err |= 0x1000ULL;
    } else {
        err |= 0x2000ULL;
    }
    if (err != 0ULL) {
        if (ltid == 0u && wg == 0u) {
            __atomic_fetch_or(&stats->error_code, err, __ATOMIC_RELAXED);
        }
        return;
    }

    uint64_t num_slots = cfg->arena_bytes >> 6;
    uint64_t total_threads = (uint64_t)cfg->grid_blocks * 256ULL;
    ArenaSlot* slots = (ArenaSlot*)state_arena;

    uint64_t loc_evals = 0ULL;
    uint64_t loc_xlo = 0ULL;
    uint64_t loc_xhi = 0ULL;

    #pragma clang loop unroll(disable)
    for (uint64_t idx = (uint64_t)gid; idx < num_slots; idx += total_threads) {
        uint64_t st = sg3_rng_seed(cfg->seed_u64, 0ULL, (uint64_t)R2_HUNT_ID_RHMIN, idx);
        uint64_t s1 = sm64_next(st);
        uint64_t s2 = sm64_next(st);
        uint64_t s3 = sm64_next(st);
        uint64_t s4 = sm64_next(st);
        uint64_t s5 = sm64_next(st);
        ArenaSlot sl;
        sl.s[0] = st;
        sl.s[1] = 0xFFFFFFFFULL;
        sl.s[2] = s2;
        sl.s[3] = s3;
        sl.s[4] = s4;
        sl.s[5] = s5;
        sl.s[6] = 0x3FFFFFFFULL;
        sl.s[7] = s1 & 0xFFFFULL;
        slots[idx] = sl;

        loc_evals += 1ULL;
        loc_xlo ^= (st ^ s2 ^ s4);
        loc_xhi ^= (s1 ^ s3 ^ s5);
    }

    uint64_t g_evals = wg_reduce_sum(smem, ltid, loc_evals);
    uint64_t g_xlo = wg_reduce_xor(smem, ltid, loc_xlo);
    uint64_t g_xhi = wg_reduce_xor(smem, ltid, loc_xhi);
    if (ltid == 0u) {
        __atomic_fetch_add(&stats->evals_completed, g_evals, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_lo, g_xlo, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_hi, g_xhi, __ATOMIC_RELAXED);
    }
}

// ---------------------------------------------------------------------------
// Sub-Track 1 (`kind_id = 1`): Deep u128 Carry-Dictionary & qN = M^k + R (k=2..8)
// ---------------------------------------------------------------------------

DEV void run_kind1_carry_u128(
    ArenaSlot* slot_ptr,
    uint64_t batch_seq,
    uint32_t wg,
    uint64_t work_base,
    uint32_t inner_iters,
    uint64_t& out_evals,
    uint64_t& out_hits,
    uint64_t& out_xlo,
    uint64_t& out_xhi,
    uint64_t& out_err,
    CompactWin& win
) {
    uint64_t st = slot_ptr->s[0] ^ sm64_mix(batch_seq + 0xA5A5A5A55A5A5A5AULL);
    uint64_t best_carry_seen = slot_ptr->s[1] & 0xFFFFFFFFULL;
    uint32_t best_k1_sc = (uint32_t)(slot_ptr->s[7] >> 32);

    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint64_t xlo = 0ULL;
    uint64_t xhi = 0ULL;
    uint64_t err = 0ULL;

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < inner_iters; ++it) {
        uint64_t wid = work_base + (uint64_t)it;
        uint64_t a_lo = sm64_next(st);
        uint64_t b_lo = sm64_next(st);
        uint64_t c_lo = sm64_next(st);
        uint64_t raw_hi = sm64_next(st);

        // Eval A: Exact 128-bit Kummer Carry Conservation & Carried-vs-F_2[x]
        uint64_t ka = a_lo & 0x7FFFFFFFFFFFFFFFULL;
        uint64_t kb = b_lo & 0x7FFFFFFFFFFFFFFFULL;
        uint64_t ksum = ka + kb;
        uint32_t add_carries = popcount64(ksum ^ ka ^ kb);
        if ((popcount64(ka) + popcount64(kb)) != (popcount64(ksum) + add_carries)) {
            err |= 1ULL;
        }

        uint128_t prod_z = (uint128_t)a_lo * (uint128_t)b_lo;
        uint64_t m_lo = (uint64_t)prod_z;
        uint64_t m_hi = (uint64_t)(prod_z >> 64);
        uint64_t cl_lo = 0ULL, cl_hi = 0ULL;
        clmul64_wide(a_lo, b_lo, cl_lo, cl_hi);
        uint32_t mul_carry_bits = popcount64(m_lo ^ cl_lo) + popcount64(m_hi ^ cl_hi);
        uint32_t pop_a = popcount64(a_lo);
        uint32_t pop_b = popcount64(b_lo);

        // F_2[x] Frobenius linearity
        uint64_t fs_lo = 0ULL, fs_hi = 0ULL;
        uint64_t fa_lo = 0ULL, fa_hi = 0ULL;
        uint64_t fb_lo = 0ULL, fb_hi = 0ULL;
        clmul64_wide(a_lo ^ b_lo, a_lo ^ b_lo, fs_lo, fs_hi);
        clmul64_wide(a_lo, a_lo, fa_lo, fa_hi);
        clmul64_wide(b_lo, b_lo, fb_lo, fb_hi);
        if (((fs_lo ^ fa_lo ^ fb_lo) | (fs_hi ^ fa_hi ^ fb_hi)) != 0ULL) {
            err |= 2ULL;
        }

        // F_2[x] right-distributivity
        uint64_t d_lhs = clmul64_lo(a_lo, b_lo ^ c_lo);
        uint64_t d_ac = clmul64_lo(a_lo, c_lo);
        if ((d_lhs ^ cl_lo ^ d_ac) != 0ULL) {
            err |= 4ULL;
        }
        evals += 2ULL;
        xlo ^= (m_lo ^ cl_lo ^ d_lhs);
        xhi ^= (m_hi ^ cl_hi ^ (uint64_t)mul_carry_bits);

        if (pop_a >= 28u && pop_b >= 28u && mul_carry_bits <= 32u) {
            hits += 1ULL;
            int64_t sc = (1LL << 25) + ((int64_t)(128u - mul_carry_bits) << 16) + ((int64_t)(pop_a + pop_b) << 8);
            if ((uint64_t)mul_carry_bits < best_carry_seen) {
                best_carry_seen = (uint64_t)mul_carry_bits;
            }
            if (sc > (int64_t)best_k1_sc) {
                best_k1_sc = (uint32_t)sc;
                if (win.found == 0u || sc > win.score_q16) {
                    win.found = 1u;
                    win.tag = 2u | (mul_carry_bits << 8) | (add_carries << 16) | (pop_a << 24);
                    win.score_q16 = sc;
                    win.work_id = wid;
                    win.a0 = a_lo;
                    win.a1 = b_lo;
                    win.a2 = c_lo;
                    win.a3 = (uint64_t)pop_b;
                }
            }
        }

        // Eval B: Deep u128 `qN = M^k + R` Extremal Resonance Sweep across k = 2..8
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < 6u; ++j) {
            uint32_t k = 2u + ((it + j) & 7u);
            if (k > 8u) k = 3u;
            uint64_t q = 1ULL + (((raw_hi >> (j * 4u)) & 7ULL) << 1);
            uint64_t rn = sm64_next(st);
            uint64_t rh = sm64_next(st);

            uint128_t n_val = (uint128_t)0ULL;
            if (j < 4u) {
                uint32_t n_hi_bits = (k == 3u) ? 44u : 50u;
                uint64_t n_hi_mask = (1ULL << n_hi_bits) - 1ULL;
                n_val = (((uint128_t)(rh & n_hi_mask) << 64) | (uint128_t)(rn | 1ULL));
                if (n_val < (uint128_t)3ULL) n_val = (uint128_t)3ULL;
            } else {
                uint32_t mb = (k == 2u) ? 46u : ((k == 3u) ? 32u : ((k == 4u) ? 24u : ((k == 5u) ? 20u : ((k == 6u) ? 16u : ((k == 7u) ? 14u : 12u)))));
                uint64_t m_seed = (rn & ((1ULL << mb) - 1ULL)) | (1ULL << (mb - 2u)) | 1ULL;
                uint128_t mk = ipow128(m_seed, k);
                int64_t delta = (int64_t)(rh & 0x3FFULL) - 512LL;
                uint128_t qn_t = (delta >= 0LL)
                    ? (mk + (uint128_t)(uint64_t)delta)
                    : ((mk > (uint128_t)(uint64_t)(-delta)) ? (mk - (uint128_t)(uint64_t)(-delta)) : mk);
                q = 1ULL;
                n_val = qn_t | (uint128_t)1ULL;
            }

            uint128_t qn = (uint128_t)q * n_val;
            uint64_t m0 = iroot128_k(qn, k);
            uint64_t m1 = m0 + 1ULL;
            uint128_t p0 = ipow128(m0, k);
            uint128_t p1 = ipow128(m1, k);
            if (qn < p0 || qn >= p1) {
                err |= 8ULL;
            }
            uint128_t d0 = qn - p0;
            uint128_t d1 = p1 - qn;
            uint32_t r_sign = (d0 <= d1) ? 0u : 1u;
            uint64_t m_near = (r_sign == 0u) ? m0 : m1;
            uint128_t abs_r = (r_sign == 0u) ? d0 : d1;
            uint128_t gap = p1 - p0;
            if ((abs_r << 1) > gap) {
                err |= 16ULL;
            }
            evals += 1ULL;

            uint64_t abs_r_lo = (uint64_t)abs_r;
            uint64_t abs_r_hi = (uint64_t)(abs_r >> 64);
            xlo ^= ((uint64_t)qn ^ abs_r_lo ^ m_near);
            xhi ^= ((uint64_t)(qn >> 64) ^ abs_r_hi ^ ((uint64_t)k << 56));

            bool is_exact_zero = (abs_r_hi == 0ULL && abs_r_lo == 0ULL && k >= 3u);
            bool is_ultra_near = (abs_r_hi == 0ULL && abs_r_lo <= 8ULL && k >= 4u && m_near >= 1024ULL);
            if (is_exact_zero || is_ultra_near) {
                hits += 1ULL;
                uint32_t qn_pop = popcount64((uint64_t)qn) + popcount64((uint64_t)(qn >> 64));
                bool emit_ok = (j < 4u)
                            || (is_exact_zero && k >= 3u && k <= 6u && qn_pop <= 28u)
                            || (batch_seq == 0ULL && wg < 4u && is_exact_zero);
                if (emit_ok) {
                    uint32_t sp = (qn_pop < 128u) ? (128u - qn_pop) : 0u;
                    int64_t sc = ((j < 4u) ? (1LL << 26) : 0LL)
                               + ((int64_t)sp << 16)
                               + ((int64_t)k << 12)
                               + (int64_t)(m_near & 0xFFFULL);
                    if (sc > (int64_t)best_k1_sc) {
                        best_k1_sc = (uint32_t)sc;
                        if (win.found == 0u || sc > win.score_q16) {
                            win.found = 1u;
                            win.tag = (is_exact_zero ? 1u : 3u)
                                    | (k << 8)
                                    | ((uint32_t)q << 16)
                                    | (r_sign << 24)
                                    | (j << 26);
                            win.score_q16 = sc;
                            win.work_id = wid;
                            win.a0 = (uint64_t)n_val;
                            win.a1 = (uint64_t)(n_val >> 64);
                            win.a2 = m_near;
                            win.a3 = abs_r_lo;
                        }
                    }
                }
            }
        }
    }

    slot_ptr->s[0] = st;
    slot_ptr->s[1] = (slot_ptr->s[1] & 0xFFFFFFFF00000000ULL) | (best_carry_seen & 0xFFFFFFFFULL);
    slot_ptr->s[7] = ((uint64_t)best_k1_sc << 32) | ((slot_ptr->s[7] + (uint64_t)inner_iters) & 0xFFFFFFFFULL);
    out_evals = evals;
    out_hits = hits;
    out_xlo = xlo;
    out_xhi = xhi;
    out_err = err;
}

// ---------------------------------------------------------------------------
// Sub-Track 2 (`kind_id = 2`): 16-Beurling-System Simultaneous Falsifier (k=1..64)
// ---------------------------------------------------------------------------

DEV int128_t eval_weil32_8tap(const int64_t* w32_row, uint64_t p0, uint64_t p1) {
    int128_t acc = (int128_t)0;
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < 8u; ++a) {
        uint32_t ta = (uint32_t)(((a < 4u) ? (p0 >> (a * 16u)) : (p1 >> ((a - 4u) * 16u))) & 0xFFFFULL);
        uint32_t pa = ta & 31u;
        int32_t ca = (int32_t)((ta >> 5) & 31u) - 15;
        if (ca == 0) continue;
        acc += (int128_t)(ca * ca) * (int128_t)w32_row[0];
        #pragma clang loop unroll(disable)
        for (uint32_t b = a + 1u; b < 8u; ++b) {
            uint32_t tb = (uint32_t)(((b < 4u) ? (p0 >> (b * 16u)) : (p1 >> ((b - 4u) * 16u))) & 0xFFFFULL);
            uint32_t pb = tb & 31u;
            int32_t cb = (int32_t)((tb >> 5) & 31u) - 15;
            if (cb == 0) continue;
            uint32_t d = (pa >= pb) ? (pa - pb) : (pb - pa);
            acc += (int128_t)(2 * ca * cb) * (int128_t)w32_row[d];
        }
    }
    return acc;
}

DEV int128_t eval_beurling_inv_single(
    uint32_t fam,
    uint32_t sys_idx,
    const int64_t* lds_li,
    const int64_t* lds_w32,
    const int64_t* lds_schur32,
    uint64_t p0,
    uint64_t p1
) {
    if (fam == 0u) {
        const int64_t* li_s = lds_li + (sys_idx << 6);
        int128_t acc = (int128_t)0;
        #pragma clang loop unroll(disable)
        for (uint32_t t = 0u; t < 8u; ++t) {
            uint32_t lane = (uint32_t)(((t < 4u) ? (p0 >> (t * 16u)) : (p1 >> ((t - 4u) * 16u))) & 0xFFFFULL);
            uint32_t idx = lane & 63u;
            int32_t coef = (int32_t)((lane >> 6) & 31u) - 15;
            acc += (int128_t)coef * (int128_t)li_s[idx];
        }
        return acc;
    } else if (fam == 1u) {
        const int64_t* li_s = lds_li + (sys_idx << 6);
        int128_t acc = (int128_t)0;
        #pragma clang loop unroll(disable)
        for (uint32_t r = 0u; r < 3u; ++r) {
            uint32_t ia = (uint32_t)((p0 >> (r * 12u)) & 63ULL);
            uint32_t ib = (uint32_t)((p0 >> (r * 12u + 6u)) & 63ULL);
            if (r == 2u) {
                ia = (ia & 31u) | 32u;
                ib = (ib & 31u) | 32u;
            }
            int64_t cr = (int64_t)((p1 >> (r * 4u)) & 15ULL) - 7LL;
            if (r == 1u) cr = -cr;
            acc += (int128_t)(cr * (li_s[ia] >> 12)) * (int128_t)(li_s[ib] >> 12);
        }
        return acc;
    } else if (fam == 2u) {
        return eval_weil32_8tap(lds_w32 + (sys_idx << 5), p0, p1);
    } else {
        const int64_t* sc_s = lds_schur32 + (sys_idx << 5);
        int128_t acc = (int128_t)0;
        #pragma clang loop unroll(disable)
        for (uint32_t t = 0u; t < 6u; ++t) {
            uint32_t lane = (uint32_t)(((t < 3u) ? (p0 >> (t * 16u)) : (p1 >> ((t - 3u) * 16u))) & 0xFFFFULL);
            uint32_t idx = 8u + (lane & 23u);
            if (idx >= 32u) idx = 31u;
            int32_t coef = (int32_t)((lane >> 5) & 15u) - 3;
            acc += (int128_t)coef * (int128_t)sc_s[idx];
        }
        return acc;
    }
}

DEV void run_kind2_beurling16(
    ArenaSlot* slot_ptr,
    const int64_t* lds_li,
    const int64_t* lds_w32,
    const int64_t* lds_schur32,
    uint64_t batch_seq,
    uint32_t wg,
    uint64_t work_base,
    uint32_t inner_iters,
    uint64_t& out_evals,
    uint64_t& out_hits,
    uint64_t& out_xlo,
    uint64_t& out_xhi,
    CompactWin& win
) {
    uint64_t st = slot_ptr->s[0] ^ sm64_mix(batch_seq + 0x3C3C3C3CC3C3C3C3ULL);
    uint32_t best_k2_sc = (uint32_t)(slot_ptr->s[1] >> 32);
    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint64_t xlo = 0ULL;
    uint64_t xhi = 0ULL;

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < inner_iters; ++it) {
        #pragma clang loop unroll(disable)
        for (uint32_t fam = 0u; fam < 4u; ++fam) {
            uint64_t wid = work_base + ((uint64_t)it << 2) + (uint64_t)fam;
            uint64_t p0 = sm64_next(st);
            uint64_t p1 = sm64_next(st);
            if (fam == 0u) p1 |= (1ULL << 5);

            int128_t val_z = (int128_t)0;
            int128_t val_f2 = (int128_t)0;
            int128_t worst_beur = (int128_t)0;
            uint32_t leaks = 0u;
            uint32_t killed = 0u;

            #pragma clang loop unroll(disable)
            for (uint32_t step_s = 0u; step_s < 18u; ++step_s) {
                uint32_t s = (step_s == 0u) ? 1u : ((step_s == 1u) ? 0u : step_s);
                int128_t acc = eval_beurling_inv_single(fam, s, lds_li, lds_w32, lds_schur32, p0, p1);
                evals += 1ULL;
                if (step_s == 0u) {
                    val_z = acc;
                    if (val_z <= (int128_t)0) { leaks = 16u; break; }
                } else if (step_s == 1u) {
                    val_f2 = acc;
                    if (val_f2 <= (int128_t)0) { leaks = 16u; break; }
                } else {
                    if (acc >= (int128_t)0) { leaks += 1u; break; }
                    killed += 1u;
                    if (killed == 1u || acc > worst_beur) worst_beur = acc;
                }
            }

            xlo ^= ((uint64_t)val_z ^ p0 ^ ((uint64_t)killed << 40));
            xhi ^= ((uint64_t)val_f2 ^ p1 ^ ((uint64_t)leaks << 48));

            if (leaks == 0u && killed == 16u && val_z > (int128_t)0 && val_f2 > (int128_t)0) {
                hits += 1ULL;
                int128_t mm = (val_z < val_f2) ? val_z : val_f2;
                int128_t neg_wb = -worst_beur;
                if (neg_wb < mm) mm = neg_wb;
                bool emit_ok = (fam == 0u || fam == 2u)
                            || (fam == 1u && (mm >= (int128_t)110000000000000LL || (batch_seq == 0ULL && wg < 8u)))
                            || (fam == 3u && (mm >= (int128_t)705000000LL || (batch_seq == 0ULL && wg < 8u && mm >= (int128_t)400000000LL)));
                if (emit_ok) {
                    int64_t sc = 0LL;
                    if (fam == 2u) {
                        int128_t ms = mm >> 8;
                        uint64_t mv = (ms > (int128_t)0xFFFFFFLL) ? 0xFFFFFFULL : (uint64_t)ms;
                        sc = (1LL << 27) + (int64_t)mv;
                    } else if (fam == 0u) {
                        int128_t ms = mm >> 36;
                        uint64_t mv = (ms > (int128_t)0xFFFFFFLL) ? 0xFFFFFFULL : (uint64_t)ms;
                        sc = (1LL << 26) + (int64_t)mv;
                    } else if (fam == 1u) {
                        int128_t ms = mm >> 28;
                        uint64_t mv = (ms > (int128_t)0x7FFFFFLL) ? 0x7FFFFFULL : (uint64_t)ms;
                        sc = (1LL << 24) + (int64_t)mv;
                    } else {
                        int128_t ms = mm >> 10;
                        uint64_t mv = (ms > (int128_t)0x3FFFFFLL) ? 0x3FFFFFULL : (uint64_t)ms;
                        sc = (1LL << 20) + (int64_t)mv;
                    }
                    if (sc > (int64_t)best_k2_sc) {
                        best_k2_sc = (uint32_t)sc;
                        if (win.found == 0u || sc > win.score_q16) {
                            win.found = 1u;
                            win.tag = fam;
                            win.score_q16 = sc;
                            win.work_id = wid;
                            win.a0 = p0;
                            win.a1 = p1;
                            win.a2 = (uint64_t)val_z;
                            win.a3 = (uint64_t)worst_beur;
                        }
                    }
                }
            }
        }
    }

    slot_ptr->s[0] = st;
    slot_ptr->s[1] = ((uint64_t)best_k2_sc << 32) | (slot_ptr->s[1] & 0xFFFFFFFFULL);
    slot_ptr->s[7] = (slot_ptr->s[7] & 0xFFFFFFFF00000000ULL) | ((slot_ptr->s[7] + (uint64_t)inner_iters) & 0xFFFFFFFFULL);
    out_evals = evals;
    out_hits = hits;
    out_xlo = xlo;
    out_xhi = xhi;
}

// ---------------------------------------------------------------------------
// Sub-Track 3 (`kind_id = 3`): High-Width N = 512..1024 Weil-Toeplitz / Schur Miner
// ---------------------------------------------------------------------------

DEV void eval_weil_16tap(
    const int64_t* w_row,
    uint32_t n_mask,
    uint64_t v0,
    uint64_t v1,
    uint64_t v2,
    uint64_t v3,
    int128_t& out_num,
    uint64_t& out_den
) {
    int128_t acc = (int128_t)0;
    int64_t den_s = 0LL;
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < 16u; ++a) {
        uint64_t wa = (a < 4u) ? v0 : ((a < 8u) ? v1 : ((a < 12u) ? v2 : v3));
        uint32_t ta = (uint32_t)((wa >> ((a & 3u) * 16u)) & 0xFFFFULL);
        uint32_t pa = ta & n_mask;
        int32_t ca = (int32_t)((ta >> 10) & 63u) - 31;
        if (ca == 0) continue;
        int64_t ca2 = (int64_t)(ca * ca);
        den_s += ca2;
        acc += (int128_t)ca2 * (int128_t)w_row[0];
        #pragma clang loop unroll(disable)
        for (uint32_t b = a + 1u; b < 16u; ++b) {
            uint64_t wb = (b < 4u) ? v0 : ((b < 8u) ? v1 : ((b < 12u) ? v2 : v3));
            uint32_t tb = (uint32_t)((wb >> ((b & 3u) * 16u)) & 0xFFFFULL);
            uint32_t pb = tb & n_mask;
            int32_t cb = (int32_t)((tb >> 10) & 63u) - 31;
            if (cb == 0) continue;
            uint32_t d = (pa >= pb) ? (pa - pb) : (pb - pa);
            int64_t cross = (int64_t)(2 * ca * cb);
            if (d == 0u) den_s += cross;
            acc += (int128_t)cross * (int128_t)w_row[d];
        }
    }
    out_num = acc;
    out_den = (den_s > 0LL) ? (uint64_t)den_s : 0ULL;
}

DEV void run_levinson16_lds(
    const int64_t* w_row,
    uint32_t stride,
    int32_t* a_lds,
    uint32_t& out_all_pos,
    uint64_t& out_min_d_q28,
    uint64_t& out_max_k2_q28,
    uint32_t& out_max_k_idx
) {
    constexpr int64_t Q28 = 1LL << 28;
    a_lds[0] = (int32_t)Q28;
    int64_t d0 = w_row[0];
    int64_t d_cur = d0;
    uint32_t all_pos = (d0 > 0LL) ? 1u : 0u;
    uint64_t max_k2 = 0ULL;
    uint32_t max_k_idx = 0u;

    #pragma clang loop unroll(disable)
    for (uint32_t k = 1u; k < 16u; ++k) {
        if (all_pos == 0u) break;
        int128_t e_q28 = (int128_t)0;
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < k; ++j) {
            uint32_t lag = (k - j) * stride;
            e_q28 += (int128_t)a_lds[j] * (int128_t)w_row[lag];
        }
        int64_t e_val = (int64_t)(e_q28 >> 28);
        uint32_t neg = (e_val < 0LL) ? 0u : 1u;
        uint64_t abs_e = (e_val < 0LL) ? (uint64_t)(-e_val) : (uint64_t)e_val;
        if (abs_e >= (uint64_t)d_cur) {
            all_pos = 0u;
            d_cur = 0LL;
            break;
        }
        uint64_t abs_kap_q28 = udiv_frac_q(abs_e, (uint64_t)d_cur, 28u);
        int64_t kap_q28 = (neg != 0u) ? -(int64_t)abs_kap_q28 : (int64_t)abs_kap_q28;

        #pragma clang loop unroll(disable)
        for (uint32_t j = 1u; (j << 1) < k; ++j) {
            int64_t aj = (int64_t)a_lds[j];
            int64_t akj = (int64_t)a_lds[k - j];
            int64_t nj = aj + (int64_t)(((int128_t)kap_q28 * (int128_t)akj) >> 28);
            int64_t nkj = akj + (int64_t)(((int128_t)kap_q28 * (int128_t)aj) >> 28);
            a_lds[j] = (int32_t)nj;
            a_lds[k - j] = (int32_t)nkj;
        }
        if ((k & 1u) == 0u) {
            uint32_t mid = k >> 1;
            int64_t am = (int64_t)a_lds[mid];
            a_lds[mid] = (int32_t)(am + (int64_t)(((int128_t)kap_q28 * (int128_t)am) >> 28));
        }
        a_lds[k] = (int32_t)kap_q28;

        uint64_t k2_q28 = (uint64_t)(((uint128_t)abs_kap_q28 * (uint128_t)abs_kap_q28) >> 28);
        if (k2_q28 >= (uint64_t)Q28) {
            all_pos = 0u;
            d_cur = 0LL;
            break;
        }
        if (k >= 2u && k2_q28 > max_k2) {
            max_k2 = k2_q28;
            max_k_idx = k;
        }
        d_cur = (int64_t)(((int128_t)d_cur * (int128_t)(Q28 - (int64_t)k2_q28)) >> 28);
        if (d_cur <= 0LL) {
            all_pos = 0u;
            break;
        }
    }

    out_all_pos = all_pos;
    out_min_d_q28 = (all_pos != 0u && d_cur > 0LL && d_cur < d0)
        ? udiv_frac_q((uint64_t)d_cur, (uint64_t)d0, 28u)
        : ((all_pos != 0u) ? (uint64_t)Q28 : 0ULL);
    out_max_k2_q28 = max_k2;
    out_max_k_idx = max_k_idx;
}

DEV void run_kind3_weil_highwidth(
    ArenaSlot* slot_ptr,
    const int64_t* lds_w512,
    const int64_t* lds_w1024,
    int32_t* a_lds_row,
    uint64_t batch_seq,
    uint32_t wg,
    uint64_t work_base,
    uint32_t inner_iters,
    uint64_t& out_evals,
    uint64_t& out_hits,
    uint64_t& out_xlo,
    uint64_t& out_xhi,
    uint64_t& out_err,
    uint64_t& out_min_rq,
    CompactWin& win
) {
    uint64_t st = slot_ptr->s[0] ^ sm64_mix(batch_seq + 0x55AA55AAAA55AA55ULL);
    uint64_t s6_raw = slot_ptr->s[6];
    uint64_t best_rq_q30 = s6_raw & 0xFFFFFFFFULL;
    if (best_rq_q30 == 0ULL) best_rq_q30 = 0x3FFFFFFFULL;
    uint64_t emit_rq_ceil = s6_raw >> 32;
    uint64_t eff_ceil = (emit_rq_ceil != 0ULL) ? emit_rq_ceil : 8388608ULL;

    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint64_t xlo = 0ULL;
    uint64_t xhi = 0ULL;
    uint32_t err32 = 0u;

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < inner_iters; ++it) {
        uint64_t wid = work_base + (uint64_t)it;
        uint32_t use_1024 = (it & 1u);
        const int64_t* w_cur = (use_1024 != 0u) ? lds_w1024 : lds_w512;
        uint32_t n_mask = (use_1024 != 0u) ? 1023u : 511u;

        // Part A: Persistent Rayleigh Quotient Minimization (4 mutated probes / tick)
        #pragma clang loop unroll(disable)
        for (uint32_t m = 0u; m < 4u; ++m) {
            uint64_t r = sm64_next(st);
            uint64_t c0 = 0ULL, c1 = 0ULL, c2 = 0ULL, c3 = 0ULL;
            if ((r & 7ULL) == 0ULL) {
                uint32_t base_p = (uint32_t)((r >> 8) & (uint64_t)n_mask);
                uint32_t step_p = 1u + (uint32_t)((r >> 20) & 7u);
                #pragma clang loop unroll(disable)
                for (uint32_t t = 0u; t < 16u; ++t) {
                    uint32_t pt = (base_p + t * step_p) & n_mask;
                    int32_t mag = (t < 8u) ? (int32_t)(t + 1u) : (int32_t)(16u - t);
                    int32_t amp = ((t & 1u) != 0u) ? -mag : mag;
                    uint64_t enc = (uint64_t)(pt | ((uint32_t)(amp + 31) << 10));
                    uint32_t sh = (t & 3u) * 16u;
                    if (t < 4u) c0 |= (enc << sh);
                    else if (t < 8u) c1 |= (enc << sh);
                    else if (t < 12u) c2 |= (enc << sh);
                    else c3 |= (enc << sh);
                }
            } else {
                c0 = slot_ptr->s[2];
                c1 = slot_ptr->s[3];
                c2 = slot_ptr->s[4];
                c3 = slot_ptr->s[5];
                uint32_t tap = (uint32_t)((r >> 4) & 15ULL);
                uint32_t sh = (tap & 3u) * 16u;
                uint64_t new_lane = ((r >> 16) & 0xFFFFULL);
                uint64_t clr = ~(0xFFFFULL << sh);
                if (tap < 4u) c0 = (c0 & clr) | (new_lane << sh);
                else if (tap < 8u) c1 = (c1 & clr) | (new_lane << sh);
                else if (tap < 12u) c2 = (c2 & clr) | (new_lane << sh);
                else c3 = (c3 & clr) | (new_lane << sh);
            }

            int128_t num = (int128_t)0;
            uint64_t den = 0ULL;
            eval_weil_16tap(w_cur, n_mask, c0, c1, c2, c3, num, den);
            evals += 1ULL;

            if (den > 0ULL) {
                if (num <= (int128_t)0) {
                    err32 |= 32u;
                } else {
                    uint64_t denom_w0 = den * (uint64_t)w_cur[0];
                    uint64_t rq_q30 = udiv128_cap30((uint128_t)num << 30, denom_w0);
                    xlo ^= ((uint64_t)num ^ rq_q30);
                    xhi ^= (den ^ c0 ^ c2);

                    if (rq_q30 < best_rq_q30) {
                        best_rq_q30 = rq_q30;
                        slot_ptr->s[2] = c0;
                        slot_ptr->s[3] = c1;
                        slot_ptr->s[4] = c2;
                        slot_ptr->s[5] = c3;
                        if (rq_q30 < eff_ceil) {
                            uint64_t next_ceil = rq_q30 - (rq_q30 >> 3);
                            if (next_ceil == 0ULL) next_ceil = 1ULL;
                            emit_rq_ceil = next_ceil;
                            eff_ceil = next_ceil;
                            int64_t sc = (int64_t)((16777216ULL - rq_q30) << 2) + ((use_1024 != 0u) ? (1LL << 27) : (1LL << 26));
                            if (win.found == 0u || sc > win.score_q16) {
                                win.found = 1u;
                                win.tag = 1u | (use_1024 << 8);
                                win.score_q16 = sc;
                                win.work_id = wid;
                                win.a0 = c0;
                                win.a1 = c1;
                                win.a2 = c2;
                                win.a3 = c3;
                            }
                        }
                    }
                    if (rq_q30 < 16777216ULL) {
                        hits += 1ULL;
                    }
                }
            }
        }

        // Part B: Exact 16-Order Fixed-Point Levinson-Durbin Sweep on Strided W_512 / W_1024
        uint32_t stride = 1u + (uint32_t)((wid ^ (st >> 16)) & 31ULL);
        if (use_1024 != 0u) {
            stride = 1u + (uint32_t)((wid ^ (st >> 16)) & 63ULL);
        }
        uint32_t all_pos = 0u;
        uint64_t min_d_q28 = 0ULL;
        uint64_t max_k2_q28 = 0ULL;
        uint32_t max_k_idx = 0u;
        run_levinson16_lds(w_cur, stride, a_lds_row, all_pos, min_d_q28, max_k2_q28, max_k_idx);
        evals += 16ULL;
        if (all_pos == 0u) {
            err32 |= 64u;
        }
        xlo ^= (min_d_q28 ^ ((uint64_t)stride << 32));
        xhi ^= (max_k2_q28 ^ ((uint64_t)max_k_idx << 40));

        if (all_pos != 0u && max_k2_q28 >= 1048576ULL) {
            hits += 1ULL;
            if (batch_seq <= 1ULL && wg < 8u) {
                int64_t sc = (int64_t)(max_k2_q28 >> 4) + ((use_1024 != 0u) ? (1LL << 22) : 0LL);
                if (win.found == 0u || sc > win.score_q16) {
                    win.found = 1u;
                    win.tag = 2u | (use_1024 << 8) | (stride << 16) | (max_k_idx << 24);
                    win.score_q16 = sc;
                    win.work_id = wid;
                    win.a0 = max_k2_q28;
                    win.a1 = min_d_q28;
                    win.a2 = (uint64_t)(max_k_idx * stride);
                    win.a3 = 0ULL;
                }
            }
        }
    }

    slot_ptr->s[0] = st;
    slot_ptr->s[6] = (emit_rq_ceil << 32) | (best_rq_q30 & 0xFFFFFFFFULL);
    slot_ptr->s[7] = (slot_ptr->s[7] & 0xFFFFFFFF00000000ULL) | ((slot_ptr->s[7] + (uint64_t)inner_iters) & 0xFFFFFFFFULL);
    out_evals = evals;
    out_hits = hits;
    out_xlo = xlo;
    out_xhi = xhi;
    out_err = (uint64_t)err32;
    out_min_rq = best_rq_q30;
}

// ---------------------------------------------------------------------------
// Expand CompactWin directly into LDS `lds_champ` (only called by winning ltid!)
// ---------------------------------------------------------------------------

DEV void write_compact_to_lds(
    R2CandidateRecord& dst,
    const CompactWin& w,
    const int64_t* lds_pool,
    uint64_t seed_u64,
    uint64_t batch_seq,
    uint32_t kind_id
) {
    dst.seed_u64 = seed_u64;
    dst.batch_seq = batch_seq;
    dst.work_id = w.work_id;
    dst.hunt_id = R2_HUNT_ID_RHMIN;
    dst.kind_id = kind_id;
    dst.score_q16 = w.score_q16;
    dst.secondary_metric = 0LL;
    dst.sig_lo = w.a0;
    dst.sig_hi = w.a1;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < R2_PAYLOAD_U64_COUNT; ++i) {
        dst.payload_u64[i] = 0ULL;
    }

    if (kind_id == 1u) {
        uint32_t submode = w.tag & 0xFFu;
        dst.payload_u64[0] = (uint64_t)submode;
        if (submode == 2u) {
            uint64_t m_carry = (uint64_t)((w.tag >> 8) & 0xFFu);
            uint64_t a_carry = (uint64_t)((w.tag >> 16) & 0xFFu);
            uint64_t pop_a = (uint64_t)((w.tag >> 24) & 0xFFu);
            dst.secondary_metric = (int64_t)m_carry;
            dst.sig_lo = w.a0 ^ w.a1;
            dst.sig_hi = w.a2 ^ (m_carry << 48);
            dst.payload_u64[13] = w.a0;  // a_lo
            dst.payload_u64[14] = w.a1;  // b_lo
            dst.payload_u64[15] = w.a2;  // c_lo
            dst.payload_u64[16] = m_carry;
            dst.payload_u64[17] = a_carry;
            dst.payload_u64[18] = pop_a;
            dst.payload_u64[19] = w.a3;  // pop_b
        } else {
            uint32_t k = (w.tag >> 8) & 0xFFu;
            uint64_t q = (uint64_t)((w.tag >> 16) & 0xFFu);
            uint64_t r_sign = (uint64_t)((w.tag >> 24) & 3u);
            uint64_t j_idx = (uint64_t)((w.tag >> 26) & 0x3Fu);
            uint128_t n_v = ((uint128_t)w.a1 << 64) | (uint128_t)w.a0;
            uint128_t qn = (uint128_t)q * n_v;
            uint64_t cl_lo = 0ULL, cl_hi = 0ULL;
            clmul64_wide(q, w.a0, cl_lo, cl_hi);
            uint64_t cl_hi2 = clmul64_lo(q, w.a1);
            uint128_t cl_qn = ((uint128_t)(cl_hi ^ cl_hi2) << 64) | (uint128_t)cl_lo;
            uint128_t cl_mk = clmul_pow_128(w.a2, k);
            uint128_t rem_f2 = cl_qn ^ cl_mk;
            uint32_t f2_pop = popcount64((uint64_t)rem_f2) + popcount64((uint64_t)(rem_f2 >> 64));

            dst.secondary_metric = (int64_t)w.a3;
            dst.sig_lo = (uint64_t)qn ^ (uint64_t)rem_f2;
            dst.sig_hi = (uint64_t)(qn >> 64) ^ (uint64_t)(rem_f2 >> 64);
            dst.payload_u64[1] = (uint64_t)k;
            dst.payload_u64[2] = q;
            dst.payload_u64[3] = w.a0;   // n_lo
            dst.payload_u64[4] = w.a1;   // n_hi
            dst.payload_u64[5] = w.a2;   // m_near
            dst.payload_u64[6] = w.a3;   // abs_r_lo
            dst.payload_u64[7] = 0ULL;
            dst.payload_u64[8] = r_sign;
            dst.payload_u64[9] = (uint64_t)qn;
            dst.payload_u64[10] = (uint64_t)(qn >> 64);
            dst.payload_u64[11] = (uint64_t)rem_f2;
            dst.payload_u64[12] = (uint64_t)(rem_f2 >> 64);
            dst.payload_u64[16] = (uint64_t)f2_pop;
            dst.payload_u64[20] = j_idx;
        }
    } else if (kind_id == 2u) {
        uint32_t fam = w.tag;
        dst.secondary_metric = (int64_t)w.a3;
        dst.sig_lo = w.a0 ^ ((uint64_t)fam << 60);
        dst.sig_hi = w.a1 ^ w.a2;
        dst.payload_u64[0] = (uint64_t)fam;
        dst.payload_u64[1] = w.a0;  // p0
        dst.payload_u64[2] = w.a1;  // p1
        dst.payload_u64[3] = w.a2;  // val_z_lo
        dst.payload_u64[7] = w.a3;  // worst_beur_lo
        dst.payload_u64[9] = 16ULL;
        dst.payload_u64[10] = 0ULL;
    } else {
        uint32_t submode = w.tag & 0xFFu;
        uint32_t use_1024 = (w.tag >> 8) & 1u;
        uint64_t n_w = (use_1024 != 0u) ? 1024ULL : 512ULL;
        dst.payload_u64[0] = (uint64_t)submode;
        dst.payload_u64[1] = n_w;
        if (submode == 1u) {
            const int64_t* w_cur = (use_1024 != 0u) ? (lds_pool + 512) : lds_pool;
            uint32_t n_mask = (use_1024 != 0u) ? 1023u : 511u;
            int128_t num = (int128_t)0;
            uint64_t den = 0ULL;
            eval_weil_16tap(w_cur, n_mask, w.a0, w.a1, w.a2, w.a3, num, den);
            uint64_t rq_q30 = (den > 0ULL && num > (int128_t)0)
                ? udiv128_cap30((uint128_t)num << 30, den * (uint64_t)w_cur[0])
                : 0x3FFFFFFFULL;
            dst.secondary_metric = (int64_t)rq_q30;
            dst.sig_lo = w.a0 ^ w.a1;
            dst.sig_hi = w.a2 ^ w.a3 ^ (n_w << 48);
            dst.payload_u64[2] = w.a0;
            dst.payload_u64[3] = w.a1;
            dst.payload_u64[4] = w.a2;
            dst.payload_u64[5] = w.a3;
            dst.payload_u64[6] = (uint64_t)num;
            dst.payload_u64[7] = (uint64_t)(num >> 64);
            dst.payload_u64[8] = den;
            dst.payload_u64[9] = rq_q30;
            dst.payload_u64[10] = (uint64_t)w_cur[0];
        } else {
            uint64_t stride = (uint64_t)((w.tag >> 16) & 0xFFu);
            uint64_t k_idx = (uint64_t)((w.tag >> 24) & 0xFFu);
            dst.secondary_metric = (int64_t)w.a1;
            dst.sig_lo = (n_w << 32) | (stride << 16) | k_idx;
            dst.sig_hi = w.a0 ^ w.a1;
            dst.payload_u64[2] = stride;
            dst.payload_u64[3] = k_idx;
            dst.payload_u64[4] = w.a2;  // lag
            dst.payload_u64[5] = w.a0;  // max_k2_q28
            dst.payload_u64[6] = w.a1;  // min_d_q28
        }
    }
}

// ---------------------------------------------------------------------------
// Kernel 2: `r2_step_batch` — Unified 3-Track Persistent Batch Step
// ---------------------------------------------------------------------------

KERNEL void r2_step_batch(
    uint8_t* state_arena,
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records
) {
    LDS int64_t lds_pool[3584];
    LDS uint64_t smem[256];
    LDS R2CandidateRecord lds_champ;

    uint32_t ltid = __builtin_amdgcn_workitem_id_x();
    uint32_t wg = __builtin_amdgcn_workgroup_id_x();
    uint32_t gid = wg * 256u + ltid;

    uint64_t err = 0ULL;
    if (cfg->abi_magic != R2_ABI_MAGIC) err |= 0x100ULL;
    if (cfg->hunt_id != R2_HUNT_ID_RHMIN) err |= 0x200ULL;
    if (cfg->block_threads != 256u) err |= 0x400ULL;
    if (cfg->arena_bytes < 65536ULL) err |= 0x800ULL;
    if (const_buf != nullptr && cfg->const_bytes == HB_CONST_TOTAL_BYTES) {
        uint64_t cmagic = *((const uint64_t*)const_buf);
        if (cmagic != HB_CONST_MAGIC) err |= 0x1000ULL;
    } else {
        err |= 0x2000ULL;
    }
    if (err != 0ULL) {
        if (ltid == 0u && wg == 0u) {
            __atomic_fetch_or(&stats->error_code, err, __ATOMIC_RELAXED);
        }
        return;
    }

    uint32_t force_kind = (uint32_t)(cfg->aux_flags & 3ULL);
    uint32_t kind_id = (force_kind != 0u) ? force_kind : (((wg & 3u) < 2u) ? 1u : ((wg & 3u) == 2u ? 2u : 3u));

    if (kind_id == 2u) {
        const int64_t* src_li = (const int64_t*)(const_buf + HB_OFF_LI);
        #pragma clang loop unroll(disable)
        for (uint32_t idx = ltid; idx < 2304u; idx += 256u) {
            lds_pool[idx] = src_li[idx];
        }
        __builtin_amdgcn_s_barrier();
    } else if (kind_id == 3u) {
        const int64_t* src_w512 = (const int64_t*)(const_buf + HB_OFF_W512);
        const int64_t* src_w1024 = (const int64_t*)(const_buf + HB_OFF_W1024);
        #pragma clang loop unroll(disable)
        for (uint32_t idx = ltid; idx < 512u; idx += 256u) {
            lds_pool[idx] = src_w512[idx];
        }
        #pragma clang loop unroll(disable)
        for (uint32_t idx = ltid; idx < 1024u; idx += 256u) {
            lds_pool[512u + idx] = src_w1024[idx];
        }
        __builtin_amdgcn_s_barrier();
    }

    uint64_t num_slots = cfg->arena_bytes >> 6;
    uint32_t top_bit = 63u - (uint32_t)__builtin_clzll(num_slots);
    uint64_t pow2 = 1ULL << top_bit;
    uint64_t mask = pow2 - 1ULL;
    uint64_t batch_off = (cfg->batch_seq * 524288ULL) & mask;
    uint64_t gid_wrapped = ((uint64_t)gid) & mask;
    uint64_t bank_shift = ((cfg->batch_seq & 1ULL) != 0ULL) ? (num_slots - pow2) : 0ULL;
    uint64_t slot_idx = batch_off + gid_wrapped + bank_shift;
    if (slot_idx >= num_slots) slot_idx -= num_slots;
    if (slot_idx >= num_slots) slot_idx -= num_slots;

    ArenaSlot* slot_ptr = ((ArenaSlot*)state_arena) + slot_idx;

    uint32_t inner_iters = (cfg->inner_iters > 0u) ? cfg->inner_iters : 1u;
    uint64_t work_base = cfg->work_offset + ((uint64_t)gid * (uint64_t)inner_iters);

    uint64_t loc_evals = 0ULL;
    uint64_t loc_hits = 0ULL;
    uint64_t loc_xlo = 0ULL;
    uint64_t loc_xhi = 0ULL;
    uint64_t loc_err = 0ULL;
    uint64_t loc_metric_a = 0ULL;
    uint64_t loc_metric_b = 0ULL;

    CompactWin win;
    win.found = 0u;
    win.tag = 0u;
    win.score_q16 = 0LL;
    win.work_id = 0ULL;
    win.a0 = 0ULL;
    win.a1 = 0ULL;
    win.a2 = 0ULL;
    win.a3 = 0ULL;

    if (kind_id == 1u) {
        run_kind1_carry_u128(
            slot_ptr,
            cfg->batch_seq,
            wg,
            work_base,
            inner_iters,
            loc_evals,
            loc_hits,
            loc_xlo,
            loc_xhi,
            loc_err,
            win
        );
        loc_metric_a = loc_hits;
    } else if (kind_id == 2u) {
        run_kind2_beurling16(
            slot_ptr,
            lds_pool,
            lds_pool + 1152,
            lds_pool + 1728,
            cfg->batch_seq,
            wg,
            work_base,
            inner_iters,
            loc_evals,
            loc_hits,
            loc_xlo,
            loc_xhi,
            win
        );
        loc_metric_a = loc_hits;
    } else {
        int32_t* a_lds_base = (int32_t*)(lds_pool + 1536);
        int32_t* a_lds_row = a_lds_base + (ltid << 4);
        uint64_t loc_rq = 0x3FFFFFFFULL;
        run_kind3_weil_highwidth(
            slot_ptr,
            lds_pool,
            lds_pool + 512,
            a_lds_row,
            cfg->batch_seq,
            wg,
            work_base,
            inner_iters,
            loc_evals,
            loc_hits,
            loc_xlo,
            loc_xhi,
            loc_err,
            loc_rq,
            win
        );
        loc_metric_b = (loc_rq < 0x3FFFFFFFULL) ? (0x3FFFFFFFULL - loc_rq) : 0ULL;
    }

    uint64_t g_evals = wg_reduce_sum(smem, ltid, loc_evals);
    uint64_t g_hits  = wg_reduce_sum(smem, ltid, loc_hits);
    uint64_t g_xlo   = wg_reduce_xor(smem, ltid, loc_xlo);
    uint64_t g_xhi   = wg_reduce_xor(smem, ltid, loc_xhi);
    uint64_t g_err   = wg_reduce_or(smem, ltid, loc_err);
    uint64_t g_ma    = wg_reduce_sum(smem, ltid, loc_metric_a);
    uint64_t g_mb    = wg_reduce_max(smem, ltid, loc_metric_b);

    uint32_t win_tid = wg_select_best_tid(smem, ltid, win.found, win.score_q16);
    if (win_tid == ltid) {
        write_compact_to_lds(lds_champ, win, lds_pool, cfg->seed_u64, cfg->batch_seq, kind_id);
    }
    __builtin_amdgcn_s_barrier();

    if (ltid == 0u) {
        __atomic_fetch_add(&stats->evals_completed, g_evals, __ATOMIC_RELAXED);
        __atomic_fetch_add(&stats->hits_total, g_hits, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_lo, g_xlo, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_hi, g_xhi, __ATOMIC_RELAXED);
        if (g_err != 0ULL) {
            __atomic_fetch_or(&stats->error_code, g_err, __ATOMIC_RELAXED);
        }
        if (g_ma != 0ULL) {
            __atomic_fetch_add(&stats->metric_a, g_ma, __ATOMIC_RELAXED);
        }
        if (g_mb != 0ULL) {
            atomic_max_u64(&stats->metric_b, g_mb);
        }

        if (win_tid != 0xFFFFFFFFu && out_records != nullptr && cfg->max_out_records > 0u) {
            uint64_t cur = __atomic_load_n(&stats->records_emitted, __ATOMIC_RELAXED);
            #pragma clang loop unroll(disable)
            while (cur < (uint64_t)cfg->max_out_records) {
                if (__atomic_compare_exchange_n(
                        &stats->records_emitted, &cur, cur + 1ULL, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED
                    )) {
                    out_records[cur] = lds_champ;
                    break;
                }
            }
        }
    }
}
