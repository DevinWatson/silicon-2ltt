// ============================================================================
// Round-4 Slot-1 Characteristic-0 (Z Bounded {-3..+3} & F_3)
// Matrix-Multiplication Tensor-Rank Open World-Record Harvester (`r3-tensor-z`)
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32, R2_ABI_V1, hunt_id = 2).
//
// Round-4 Architecture Upgrades:
//   * Mode-isolated const buffer v3 (98,752 B, 48 seeds = 12 (shape, mode) x 4):
//       - MODE_Z (50% WGs): Strictly exact-Z seeds (re-seeded with Round-3.5
//         <3,4,4> rank-39 max|c|=2 champion + conjugates, <3,4,5> rank-51 via
//         r39+col; ZERO non-Z F_3 leakage!), exact Z in {-3..+3} (-4 forbidden)
//       - MODE_F3 (50% WGs): Strictly {-1,0,+1} unit seeds (re-seeded with
//         BOTH r35z_t2_f3_r39 AND r35z_t2_z_r39 reduced mod 3!)
//       - seed_idx = 3 schoolbook calibration intact across all 12 (shape, mode)
//   * Deeper +2/+3 chained `plus`/split tunneling (slack_lim up to best_rank + 4,
//     capped at MAX_RANK - 1 = 83) + mixing cooldown & beam pullback
//   * Overflow-safe SL(n, Z) / GL(n, F_3) shear + signed-swap diversity (100%
//     success rate even on dense max|c|=2/3 Z schemes!) + square cyclic shift
//   * Hot-loop SGPR hoisting + single-load Wave32 flip scan (eliminates >65% of
//     inner-loop LDS reads while keeping VGPR <= 96, LDS = 26,816 B, 0 spills!)
//   * arena_mb = 1536 per stream compatible (393,214 persistent 4 KiB walkers/stream)
//   * Strictly ZERO FP/BF16, ZERO v_div/v_rcp, ZERO scratch spills, 100% bit-exact!
// ============================================================================

#include "../../hunts_r2/native/r2_abi.h"

#define DEV static inline __attribute__((device))
#define SHARED __attribute__((shared))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))

// ----------------------------------------------------------------------------
// Constants Matching `build_const_r3_z.py` (v3) & `replay_r3_z.py` Bit-for-Bit
// ----------------------------------------------------------------------------

static constexpr uint64_t R3Z_CONST_MAGIC       = 0x5A335254534E4303ULL;
static constexpr uint32_t R3Z_CONST_VERSION     = 3u;
static constexpr uint32_t R3Z_NUM_SHAPES        = 6u;
static constexpr uint32_t R3Z_NUM_MODES         = 2u;
static constexpr uint32_t R3Z_NUM_SM            = 12u;  // 6 shapes * 2 modes
static constexpr uint32_t R3Z_SEEDS_PER_SHAPE   = 4u;
static constexpr uint32_t R3Z_MAX_RANK          = 84u;
static constexpr uint32_t R3Z_LDS_SLOTS         = 86u;  // [0..83] active, [84..85] lookahead scratch
static constexpr uint32_t R3Z_AX_STRIDE         = 258u; // 3 * 86 uint32_t per axis (b0, b1, b2)
static constexpr uint32_t R3Z_OFF_WM            = 774u; // 3 * 258 = 774
static constexpr uint32_t R3Z_WARP_LDS_STRIDE   = 838u; // 774 + 64 = 838 uint32_t = 3,352 B/warp -> 26,816 B/WG!
static constexpr uint64_t R3Z_CONST_TOTAL_BYTES = 98752ULL; // 64 + 384 + 48 * 2048

static constexpr uint32_t R3Z_HUNT_ID           = 2u;   // Slot 1 in R2_ABI_V1
static constexpr uint32_t R3Z_MODE_Z            = 0u;   // Exact Z {-3..+3}
static constexpr uint32_t R3Z_MODE_F3           = 1u;   // Exact F_3 {-1,0,+1}

static constexpr uint32_t R3Z_WARPS_PER_WG      = 8u;
static constexpr uint32_t R3Z_BEAM_BUCKETS      = 32u;  // 32 diverse elite buckets per (shape, mode)
static constexpr uint32_t R3Z_TRIPLES_PER_CHUNK = 7u;   // 7 * 3 = 21 uint64_t in payload_u64[2..22]
static constexpr uint32_t R3Z_STEPS_PER_ITER    = 2u;   // Calibrated for ~300ms @ inner_iters=320
static constexpr uint32_t R3Z_NON_WR_REC_CAP    = 512u; // Leaves 512..max_out exclusively for WR breakthroughs!

static constexpr uint32_t R3Z_ARENA_INIT_MAGIC  = 0x52335A32u;
static constexpr uint64_t R3Z_NO_CHAMP_KEY      = 0xFFFFFFFFFFFFFFFFULL;
static constexpr uint32_t R3Z_MASK20            = 0x000FFFFFu;

static constexpr uint64_t R3Z_ERR_BAD_MAGIC     = 1ULL;
static constexpr uint64_t R3Z_ERR_BAD_HUNT_ID   = 2ULL;
static constexpr uint64_t R3Z_ERR_BAD_ARENA     = 3ULL;
static constexpr uint64_t R3Z_ERR_BAD_CONST     = 4ULL;
static constexpr uint64_t R3Z_ERR_BAD_BLOCK     = 5ULL;
static constexpr uint64_t R3Z_ERR_INVARIANT     = 6ULL;

static constexpr uint64_t SM64_INC              = 0x9E3779B97F4A7C15ULL;

// ----------------------------------------------------------------------------
// Constant Buffer Structures (49,600 B exact, matches build_const_r3_z.py)
// ----------------------------------------------------------------------------

struct R3ZConstHeader {
    uint64_t magic;
    uint32_t version;
    uint32_t num_shapes;
    uint32_t seeds_per_shape;
    uint32_t max_rank;
    uint64_t total_bytes;
    uint64_t reserved[4];
};
static_assert(sizeof(R3ZConstHeader) == 64u, "R3ZConstHeader must be 64 B");

struct R3ZShapeSpec {
    uint32_t tidx;
    uint32_t n;
    uint32_t m;
    uint32_t p;
    uint32_t dim_a;
    uint32_t dim_b;
    uint32_t dim_c;
    uint32_t schoolbook_rank;
    uint32_t world_record_z;
    uint32_t best_seed_rank;
    uint32_t plus_max_rank;
    uint32_t weight_slots;
    uint32_t seed_ranks[4];
};
static_assert(sizeof(R3ZShapeSpec) == 64u, "R3ZShapeSpec must be 64 B");

struct R3ZSeedScheme {
    uint32_t tidx;
    uint32_t seed_idx;
    uint32_t seed_rank;
    uint32_t flags;
    uint64_t seed_sig_lo;
    uint64_t seed_sig_hi;
    uint64_t U[R3Z_MAX_RANK];
    uint64_t V[R3Z_MAX_RANK];
    uint64_t W[R3Z_MAX_RANK];
};
static_assert(sizeof(R3ZSeedScheme) == 2048u, "R3ZSeedScheme must be 2048 B");

struct R3ZConstBuf {
    R3ZConstHeader hdr;
    R3ZShapeSpec   shapes[R3Z_NUM_SHAPES];
    R3ZSeedScheme  seeds[R3Z_NUM_SM * R3Z_SEEDS_PER_SHAPE];
};
static_assert(sizeof(R3ZConstBuf) == R3Z_CONST_TOTAL_BYTES, "R3ZConstBuf size mismatch");

// ----------------------------------------------------------------------------
// Persistent Arena Layout (8,192 B global ping-pong header + 4,096 B/walker)
// ----------------------------------------------------------------------------

struct alignas(64) R3ZArenaGlobalHeader {
    uint32_t best_even[R3Z_NUM_SM];
    uint32_t best_odd[R3Z_NUM_SM];
    uint32_t init_magic;
    uint32_t pad_align;
    uint64_t bank_seq[2];
    uint32_t pad0[10];
    uint64_t champ_even[R3Z_NUM_SM * R3Z_BEAM_BUCKETS];
    uint64_t champ_odd[R3Z_NUM_SM * R3Z_BEAM_BUCKETS];
    uint32_t tail_pad[2048u - 1576u];
};
static_assert(sizeof(R3ZArenaGlobalHeader) == 8192u, "R3ZArenaGlobalHeader must be 8192 B");

struct alignas(64) R3ZWalkerSlot {
    uint64_t rng_state;
    uint64_t best_sig_lo;
    uint64_t best_sig_hi;
    uint64_t meta0;
    uint64_t meta1;
    uint64_t meta2;
    uint64_t pad0;
    uint64_t pad1;
    uint64_t U[R3Z_MAX_RANK];
    uint64_t V[R3Z_MAX_RANK];
    uint64_t W[R3Z_MAX_RANK];
    uint64_t best_U[R3Z_MAX_RANK];
    uint64_t best_V[R3Z_MAX_RANK];
    uint64_t best_W[R3Z_MAX_RANK];
};
static_assert(sizeof(R3ZWalkerSlot) == 4096u, "R3ZWalkerSlot must be 4096 B");

// ----------------------------------------------------------------------------
// Canonical BLAKE3_u64("SG3:RNG"), SplitMix64, & Zero-Division Helpers
// ----------------------------------------------------------------------------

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

#define B3_ROUND(m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15) \
    do {                                                                \
        B3_G(v0, v4, v8,  v12, m0,  m1);                                \
        B3_G(v1, v5, v9,  v13, m2,  m3);                                \
        B3_G(v2, v6, v10, v14, m4,  m5);                                \
        B3_G(v3, v7, v11, v15, m6,  m7);                                \
        B3_G(v0, v5, v10, v15, m8,  m9);                                \
        B3_G(v1, v6, v11, v12, m10, m11);                               \
        B3_G(v2, v7, v8,  v13, m12, m13);                               \
        B3_G(v3, v4, v9,  v14, m14, m15);                               \
    } while (0)

DEV uint64_t sg3_rng_seed(uint64_t seed, uint64_t epoch, uint64_t kid, uint64_t wid) {
    uint32_t v0  = 0xb0bb084du;
    uint32_t v1  = 0x18ff7d38u;
    uint32_t v2  = 0x2cd78624u;
    uint32_t v3  = 0x0b2c4d4du;
    uint32_t v4  = 0xdb3cb07du;
    uint32_t v5  = 0x3be5b9a6u;
    uint32_t v6  = 0xed9143b9u;
    uint32_t v7  = 0xb6e75813u;
    uint32_t v8  = 0x6A09E667u;
    uint32_t v9  = 0xBB67AE85u;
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
    uint32_t w4 = (uint32_t)(kid & 0xFFFFFFFFULL);
    uint32_t w5 = (uint32_t)(kid >> 32);
    uint32_t w6 = (uint32_t)(wid & 0xFFFFFFFFULL);
    uint32_t w7 = (uint32_t)(wid >> 32);
    uint32_t z  = 0u;

    B3_ROUND(w0, w1, w2, w3, w4, w5, w6, w7, z , z , z , z , z , z , z , z );
    B3_ROUND(w2, w6, w3, z , w7, w0, w4, z , w1, z , z , w5, z , z , z , z );
    B3_ROUND(w3, w4, z , z , z , w2, w7, z , w6, w5, z , w0, z , z , z , w1);
    B3_ROUND(z , w7, z , z , z , w3, z , z , w4, w0, z , w2, w5, z , w1, w6);
    B3_ROUND(z , z , z , z , z , z , z , z , w7, w2, w5, w3, w0, w1, w6, w4);
    B3_ROUND(z , z , z , w5, z , z , z , w1, z , w3, w0, z , w2, w6, w4, w7);
    B3_ROUND(z , z , w5, w0, w1, z , z , w6, z , z , w2, z , w3, w4, w7, z );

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
    st += SM64_INC;
    return sm64_mix(st);
}

DEV uint32_t mod_u10(uint32_t x, uint32_t m) {
    if (m <= 1u) return 0u;
    uint32_t r = x & 1023u;
    #pragma clang loop unroll(disable)
    for (int32_t bit = 9; bit >= 0; bit--) {
        uint32_t sub = m << (uint32_t)bit;
        if (r >= sub) r -= sub;
    }
    return r;
}

DEV uint64_t mod_u64(uint64_t x, uint64_t m) {
    if (m <= 1ULL) return 0ULL;
    if (x < m) return x;
    uint32_t lz_x = (uint32_t)__builtin_clzll(x);
    uint32_t lz_m = (uint32_t)__builtin_clzll(m);
    uint32_t diff = (lz_m > lz_x) ? (lz_m - lz_x) : 0u;
    uint64_t r = x;
    #pragma clang loop unroll(disable)
    for (int32_t b = (int32_t)diff; b >= 0; b--) {
        uint64_t sub = m << (uint32_t)b;
        if (r >= sub) r -= sub;
    }
    return r;
}

DEV uint32_t ceil_div_7(uint32_t r) {
    uint32_t q = 0u;
    uint32_t rem = r;
    #pragma clang loop unroll(disable)
    while (rem > R3Z_TRIPLES_PER_CHUNK) {
        rem -= R3Z_TRIPLES_PER_CHUNK;
        q += 1u;
    }
    return q + 1u;
}

DEV void wave_lds_fence() {
    __builtin_amdgcn_wave_barrier();
    asm volatile("" ::: "memory");
}

DEV uint32_t select_nth_bit32(uint32_t word, uint32_t rem) {
    uint32_t pos = 0u;
    uint32_t c = (uint32_t)__builtin_popcount(word & 0x0000FFFFu);
    if (rem >= c) { rem -= c; word >>= 16u; pos += 16u; }
    c = (uint32_t)__builtin_popcount(word & 0x00FFu);
    if (rem >= c) { rem -= c; word >>= 8u;  pos += 8u; }
    c = (uint32_t)__builtin_popcount(word & 0x0Fu);
    if (rem >= c) { rem -= c; word >>= 4u;  pos += 4u; }
    c = (uint32_t)__builtin_popcount(word & 0x3u);
    if (rem >= c) { rem -= c; word >>= 2u;  pos += 2u; }
    if (rem >= (word & 1u)) { pos += 1u; }
    return pos;
}

DEV uint32_t select_from_3words(const uint32_t* s_lds, uint32_t off, uint32_t rem) {
    uint32_t w0 = s_lds[off + 0u];
    uint32_t c0 = (uint32_t)__builtin_popcount(w0);
    if (rem < c0) return select_nth_bit32(w0, rem);
    rem -= c0;
    uint32_t w1 = s_lds[off + 1u];
    uint32_t c1 = (uint32_t)__builtin_popcount(w1);
    if (rem < c1) return 32u + select_nth_bit32(w1, rem);
    rem -= c1;
    return 64u + select_nth_bit32(s_lds[off + 2u], rem);
}

DEV uint32_t pick_from_mask32(uint32_t mask, uint32_t rot) {
    uint32_t r = rot & 31u;
    uint32_t shifted = (r == 0u) ? mask : ((mask >> r) | (mask << (32u - r)));
    uint32_t idx = (uint32_t)__builtin_ctz(shifted);
    return (idx + r) & 31u;
}

// ----------------------------------------------------------------------------
// Unified 3-Bit Two's-Complement Bit-Sliced Arithmetic on Flat LDS
// ----------------------------------------------------------------------------

DEV uint64_t pack_vec60(uint32_t b0, uint32_t b1, uint32_t b2) {
    return (uint64_t)(b0 & R3Z_MASK20)
         | ((uint64_t)(b1 & R3Z_MASK20) << 20)
         | ((uint64_t)(b2 & R3Z_MASK20) << 40);
}

DEV void unpack_vec60(uint64_t w, uint32_t& b0, uint32_t& b1, uint32_t& b2) {
    b0 = (uint32_t)(w & (uint64_t)R3Z_MASK20);
    b1 = (uint32_t)((w >> 20) & (uint64_t)R3Z_MASK20);
    b2 = (uint32_t)((w >> 40) & (uint64_t)R3Z_MASK20);
}

DEV void vec3_neg(uint32_t a0, uint32_t a1, uint32_t a2, uint32_t& r0, uint32_t& r1, uint32_t& r2) {
    r0 = a0;
    r1 = a1 ^ a0;
    r2 = a2 ^ (a0 | a1);
}

DEV uint32_t vec3_is_unit(uint32_t a0, uint32_t a1, uint32_t a2) {
    return (((a1 ^ a2) | (a2 & (~a0))) == 0u) ? 1u : 0u;
}

DEV uint32_t vec3_big_count(uint32_t a0, uint32_t a1, uint32_t a2) {
    return (uint32_t)__builtin_popcount((a1 ^ a2) | (a2 & (~a0)));
}

DEV uint32_t vec3_add(
    uint32_t mode,
    uint32_t a0, uint32_t a1, uint32_t a2,
    uint32_t b0, uint32_t b1, uint32_t b2,
    uint32_t& r0, uint32_t& r1, uint32_t& r2
) {
    if (mode == R3Z_MODE_F3) {
        uint32_t ab = a0 & b0;
        r0 = (a0 | b0) & (~(ab & (a1 ^ b1)));
        r1 = ((a1 | b1) ^ ab) & r0;
        r2 = r1;
        return 1u;
    }
    uint32_t s0  = a0 ^ b0;
    uint32_t c0  = a0 & b0;
    uint32_t ab1 = a1 ^ b1;
    uint32_t s1  = ab1 ^ c0;
    uint32_t c1  = (a1 & b1) | (c0 & ab1);
    uint32_t ab2 = a2 ^ b2;
    uint32_t s2  = ab2 ^ c1;
    uint32_t c2  = (a2 & b2) | (c1 & ab2);
    uint32_t ovf = (c1 ^ c2) | (s2 & (~s1) & (~s0));
    r0 = s0;
    r1 = s1;
    r2 = s2;
    return (ovf == 0u) ? 1u : 0u;
}

// Branchless flat-LDS axis indexing: base = wbase + ax * 258 + idx!
DEV uint32_t ax_ptr(uint32_t wbase, uint32_t ax, uint32_t idx) {
    return wbase + ax * R3Z_AX_STRIDE + idx;
}

DEV void lds_get(const uint32_t* s_lds, uint32_t p, uint32_t& b0, uint32_t& b1, uint32_t& b2) {
    b0 = s_lds[p];
    b1 = s_lds[p + R3Z_LDS_SLOTS];
    b2 = s_lds[p + 2u * R3Z_LDS_SLOTS];
}

DEV void lds_set(uint32_t* s_lds, uint32_t p, uint32_t b0, uint32_t b1, uint32_t b2) {
    s_lds[p]                       = b0;
    s_lds[p + R3Z_LDS_SLOTS]       = b1;
    s_lds[p + 2u * R3Z_LDS_SLOTS]  = b2;
}

DEV uint32_t lds_eq(const uint32_t* s_lds, uint32_t wbase, uint32_t ax, uint32_t i, uint32_t j) {
    uint32_t pi = ax_ptr(wbase, ax, i);
    uint32_t pj = ax_ptr(wbase, ax, j);
    return (s_lds[pi] == s_lds[pj]
         && s_lds[pi + R3Z_LDS_SLOTS] == s_lds[pj + R3Z_LDS_SLOTS]
         && s_lds[pi + 2u * R3Z_LDS_SLOTS] == s_lds[pj + 2u * R3Z_LDS_SLOTS]) ? 1u : 0u;
}

DEV void canonicalize_slot_lds(uint32_t* s_lds, uint32_t wbase, uint32_t idx, uint32_t mode) {
    uint32_t pu = ax_ptr(wbase, 0u, idx);
    uint32_t pv = ax_ptr(wbase, 1u, idx);
    uint32_t pw = ax_ptr(wbase, 2u, idx);
    uint32_t u0, u1, u2, v0, v1, v2, w0, w1, w2;
    lds_get(s_lds, pu, u0, u1, u2);
    lds_get(s_lds, pv, v0, v1, v2);
    lds_get(s_lds, pw, w0, w1, w2);

    uint32_t um = u0 | u1 | u2;
    uint32_t vm = v0 | v1 | v2;
    uint32_t wm_v = w0 | w1 | w2;

    if (mode == R3Z_MODE_Z && um != 0u && vm != 0u && wm_v != 0u) {
        if (vec3_is_unit(w0, w1, w2)) {
            if (u0 == 0u) {
                u0 = u1; u1 = u2;
                w1 = w0; w0 = 0u;
            } else if (((u0 ^ (u1 ^ u2)) | (u1 & u2)) == 0u) {
                u1 = u2;
                w1 = w0 & (~w2);
            }
        }
        if (vec3_is_unit(w0, w1, w2)) {
            if (v0 == 0u) {
                v0 = v1; v1 = v2;
                w1 = w0; w0 = 0u;
            } else if (((v0 ^ (v1 ^ v2)) | (v1 & v2)) == 0u) {
                v1 = v2;
                w1 = w0 & (~w2);
            }
        }
    }

    um = u0 | u1 | u2;
    if (um != 0u && ((u2 >> (uint32_t)__builtin_ctz(um)) & 1u) != 0u) {
        vec3_neg(u0, u1, u2, u0, u1, u2);
        vec3_neg(w0, w1, w2, w0, w1, w2);
    }
    vm = v0 | v1 | v2;
    if (vm != 0u && ((v2 >> (uint32_t)__builtin_ctz(vm)) & 1u) != 0u) {
        vec3_neg(v0, v1, v2, v0, v1, v2);
        vec3_neg(w0, w1, w2, w0, w1, w2);
    }
    lds_set(s_lds, pu, u0, u1, u2);
    lds_set(s_lds, pv, v0, v1, v2);
    lds_set(s_lds, pw, w0, w1, w2);
}

DEV void copy_triple_lds(uint32_t* s_lds, uint32_t wbase, uint32_t dst, uint32_t src) {
    #pragma clang loop unroll(disable)
    for (uint32_t ax = 0u; ax < 3u; ax++) {
        uint32_t pd = ax_ptr(wbase, ax, dst);
        uint32_t ps = ax_ptr(wbase, ax, src);
        s_lds[pd]                      = s_lds[ps];
        s_lds[pd + R3Z_LDS_SLOTS]      = s_lds[ps + R3Z_LDS_SLOTS];
        s_lds[pd + 2u * R3Z_LDS_SLOTS] = s_lds[ps + 2u * R3Z_LDS_SLOTS];
    }
}

DEV void zero_triple_lds(uint32_t* s_lds, uint32_t wbase, uint32_t idx) {
    #pragma clang loop unroll(disable)
    for (uint32_t ax = 0u; ax < 3u; ax++) {
        uint32_t p = ax_ptr(wbase, ax, idx);
        s_lds[p]                      = 0u;
        s_lds[p + R3Z_LDS_SLOTS]      = 0u;
        s_lds[p + 2u * R3Z_LDS_SLOTS] = 0u;
    }
}

DEV uint32_t compute_scheme_digest_lane0(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t rank,
    uint32_t mode,
    uint64_t& out_lo,
    uint64_t& out_hi
) {
    uint64_t h_lo = 0x52335A54454E5302ULL ^ ((uint64_t)rank * SM64_INC);
    uint64_t h_hi = SM64_INC ^ (((uint64_t)rank << 32) | (uint64_t)rank);
    uint32_t pop = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t t = 0u; t < rank; t++) {
        canonicalize_slot_lds(s_lds, wbase, t, mode);
        uint32_t pu = ax_ptr(wbase, 0u, t);
        uint32_t pv = ax_ptr(wbase, 1u, t);
        uint32_t pw = ax_ptr(wbase, 2u, t);
        uint32_t u0 = s_lds[pu], u1 = s_lds[pu + R3Z_LDS_SLOTS], u2 = s_lds[pu + 2u * R3Z_LDS_SLOTS];
        uint32_t v0 = s_lds[pv], v1 = s_lds[pv + R3Z_LDS_SLOTS], v2 = s_lds[pv + 2u * R3Z_LDS_SLOTS];
        uint32_t w0 = s_lds[pw], w1 = s_lds[pw + R3Z_LDS_SLOTS], w2 = s_lds[pw + 2u * R3Z_LDS_SLOTS];
        pop += (uint32_t)__builtin_popcount(u0 | u1 | u2)
             + (uint32_t)__builtin_popcount(v0 | v1 | v2)
             + (uint32_t)__builtin_popcount(w0 | w1 | w2);
        uint64_t k0 = pack_vec60(u0, u1, u2);
        uint64_t k1 = pack_vec60(v0, v1, v2);
        uint64_t k2 = pack_vec60(w0, w1, w2);
        uint64_t t_lo = sm64_mix(k0 ^ sm64_mix(k1 ^ 0xA0761D6478BD642FULL) ^ sm64_mix(k2 ^ 0xE7037ED1A0B428DBULL));
        uint64_t t_hi = sm64_mix(k2 ^ sm64_mix(k0 ^ 0x8EBC6AF09C88C6E3ULL) ^ sm64_mix(k1 ^ 0x589965CC75374CC3ULL));
        h_lo ^= t_lo;
        h_hi += t_hi;
    }
    out_lo = sm64_mix(h_lo ^ (uint64_t)rank);
    out_hi = sm64_mix(h_hi ^ ((uint64_t)rank << 16));
    return pop;
}

DEV void load_packed_to_lds(
    uint32_t* s_lds,
    uint32_t wbase,
    const uint64_t* src_u,
    const uint64_t* src_v,
    const uint64_t* src_w,
    uint32_t rank,
    uint32_t lane
) {
    #pragma clang loop unroll(disable)
    for (uint32_t k = lane; k < R3Z_MAX_RANK; k += 32u) {
        if (k < rank) {
            uint32_t a0, a1, a2;
            unpack_vec60(src_u[k], a0, a1, a2); lds_set(s_lds, ax_ptr(wbase, 0u, k), a0, a1, a2);
            unpack_vec60(src_v[k], a0, a1, a2); lds_set(s_lds, ax_ptr(wbase, 1u, k), a0, a1, a2);
            unpack_vec60(src_w[k], a0, a1, a2); lds_set(s_lds, ax_ptr(wbase, 2u, k), a0, a1, a2);
        } else {
            zero_triple_lds(s_lds, wbase, k);
        }
    }
    wave_lds_fence();
}

DEV void store_lds_to_packed(
    uint64_t* dst_u,
    uint64_t* dst_v,
    uint64_t* dst_w,
    const uint32_t* s_lds,
    uint32_t wbase,
    uint32_t rank,
    uint32_t lane
) {
    wave_lds_fence();
    #pragma clang loop unroll(disable)
    for (uint32_t k = lane; k < R3Z_MAX_RANK; k += 32u) {
        if (k < rank) {
            uint32_t pu = ax_ptr(wbase, 0u, k);
            uint32_t pv = ax_ptr(wbase, 1u, k);
            uint32_t pw = ax_ptr(wbase, 2u, k);
            dst_u[k] = pack_vec60(s_lds[pu], s_lds[pu + R3Z_LDS_SLOTS], s_lds[pu + 2u * R3Z_LDS_SLOTS]);
            dst_v[k] = pack_vec60(s_lds[pv], s_lds[pv + R3Z_LDS_SLOTS], s_lds[pv + 2u * R3Z_LDS_SLOTS]);
            dst_w[k] = pack_vec60(s_lds[pw], s_lds[pw + R3Z_LDS_SLOTS], s_lds[pw + 2u * R3Z_LDS_SLOTS]);
        } else {
            dst_u[k] = 0ULL;
            dst_v[k] = 0ULL;
            dst_w[k] = 0ULL;
        }
    }
}

// ----------------------------------------------------------------------------
// Ultra-Low-VGPR Pair Mergeability & Cascading Reduction Queue
// ----------------------------------------------------------------------------

DEV uint32_t can_merge_lds(const uint32_t* s_lds, uint32_t wbase, uint32_t mode, uint32_t idxA, uint32_t idxK) {
    uint32_t u_eq = lds_eq(s_lds, wbase, 0u, idxA, idxK);
    uint32_t v_eq = lds_eq(s_lds, wbase, 1u, idxA, idxK);
    if (u_eq && v_eq) {
        if (mode == R3Z_MODE_F3) return 1u;
        uint32_t a0, a1, a2, b0, b1, b2, t0, t1, t2;
        lds_get(s_lds, ax_ptr(wbase, 2u, idxA), a0, a1, a2);
        lds_get(s_lds, ax_ptr(wbase, 2u, idxK), b0, b1, b2);
        return vec3_add(mode, a0, a1, a2, b0, b1, b2, t0, t1, t2);
    }
    if (!u_eq && !v_eq) return 0u;

    uint32_t wA0, wA1, wA2, wK0, wK1, wK2, nw0, nw1, nw2;
    lds_get(s_lds, ax_ptr(wbase, 2u, idxA), wA0, wA1, wA2);
    lds_get(s_lds, ax_ptr(wbase, 2u, idxK), wK0, wK1, wK2);
    uint32_t w_pos = (wA0 == wK0 && wA1 == wK1 && wA2 == wK2) ? 1u : 0u;
    vec3_neg(wK0, wK1, wK2, nw0, nw1, nw2);
    uint32_t w_neg = (wA0 == nw0 && wA1 == nw1 && wA2 == nw2) ? 1u : 0u;
    if (!w_pos && !w_neg) return 0u;
    if (mode == R3Z_MODE_F3) return 1u;

    uint32_t ax_add = u_eq ? 1u : 0u;
    uint32_t a0, a1, a2, b0, b1, b2, t0, t1, t2;
    lds_get(s_lds, ax_ptr(wbase, ax_add, idxA), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax_add, idxK), b0, b1, b2);
    if (w_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    return vec3_add(mode, a0, a1, a2, b0, b1, b2, t0, t1, t2);
}

DEV void warp_drain_reduce_queue(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t& rank,
    uint32_t lane
) {
    uint32_t wm = wbase + R3Z_OFF_WM;
    #pragma clang loop unroll(disable)
    for (uint32_t q = 0u; q < 3u; q++) {
        uint32_t p = s_lds[wm + 9u + q];
        if (p >= rank || rank <= 1u) continue;

        #pragma clang loop unroll(disable)
        for (uint32_t chain = 0u; chain < 6u; chain++) {
            if (p >= rank || rank <= 1u) break;
            wave_lds_fence();
            uint32_t last = rank - 1u;

            uint32_t is_zero = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t ax = 0u; ax < 3u; ax++) {
                uint32_t ap = ax_ptr(wbase, ax, p);
                if ((s_lds[ap] | s_lds[ap + R3Z_LDS_SLOTS] | s_lds[ap + 2u * R3Z_LDS_SLOTS]) == 0u) is_zero = 1u;
            }
            if (is_zero != 0u) {
                if (lane == 0u) {
                    if (p != last) copy_triple_lds(s_lds, wbase, p, last);
                    zero_triple_lds(s_lds, wbase, last);
                    #pragma clang loop unroll(disable)
                    for (uint32_t t = q + 1u; t < 3u; t++) {
                        uint32_t idx = s_lds[wm + 9u + t];
                        if (idx == p) s_lds[wm + 9u + t] = 0xFFFFFFFFu;
                        else if (p != last && idx == last) s_lds[wm + 9u + t] = p;
                    }
                }
                wave_lds_fence();
                rank = last;
                break;
            }

            uint32_t hit = 0xFFFFFFFFu;
            uint32_t chunks = (rank + 31u) >> 5;
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < chunks; ch++) {
                uint32_t k = (ch << 5) + lane;
                uint32_t ok = (k < rank && k != p) ? can_merge_lds(s_lds, wbase, mode, p, k) : 0u;
                uint32_t bm = (uint32_t)__builtin_amdgcn_ballot_w32(ok != 0u);
                if (bm != 0u) {
                    hit = (ch << 5) + (uint32_t)__builtin_ctz(bm);
                    break;
                }
            }
            if (hit == 0xFFFFFFFFu) break;

            if (lane == 0u) {
                uint32_t u_eq  = lds_eq(s_lds, wbase, 0u, p, hit);
                uint32_t v_eq  = lds_eq(s_lds, wbase, 1u, p, hit);
                uint32_t w_pos = lds_eq(s_lds, wbase, 2u, p, hit);
                uint32_t ax_add = (u_eq && v_eq) ? 2u : (u_eq ? 1u : 0u);
                uint32_t a0, a1, a2, b0, b1, b2, r0, r1, r2;
                lds_get(s_lds, ax_ptr(wbase, ax_add, hit), a0, a1, a2);
                lds_get(s_lds, ax_ptr(wbase, ax_add, p),   b0, b1, b2);
                if (ax_add < 2u && !w_pos) vec3_neg(b0, b1, b2, b0, b1, b2);
                vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2);
                lds_set(s_lds, ax_ptr(wbase, ax_add, hit), r0, r1, r2);
                if ((r0 | r1 | r2) != 0u) canonicalize_slot_lds(s_lds, wbase, hit, mode);

                if (p != last) copy_triple_lds(s_lds, wbase, p, last);
                zero_triple_lds(s_lds, wbase, last);
                #pragma clang loop unroll(disable)
                for (uint32_t t = q + 1u; t < 3u; t++) {
                    uint32_t idx = s_lds[wm + 9u + t];
                    if (idx == p) s_lds[wm + 9u + t] = 0xFFFFFFFFu;
                    else if (p != last && idx == last) s_lds[wm + 9u + t] = p;
                }
            }
            wave_lds_fence();
            if (p != last && hit == last) hit = p;
            rank = last;
            p = hit;
        }
    }
}

// ----------------------------------------------------------------------------
// Flip Variant Evaluator & LDS Staging to Scratch Slots [84, 85]
// ----------------------------------------------------------------------------

DEV uint32_t eval_flip_lds(
    const uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t ax,
    uint32_t eps_neg,
    uint32_t w_neg,
    uint32_t i,
    uint32_t j,
    uint32_t& out_big
) {
    uint32_t ax1 = (ax == 0u) ? 1u : 0u;
    uint32_t ax2 = (ax == 2u) ? 1u : 2u;
    uint32_t neg1 = (ax == 2u) ? (eps_neg ^ w_neg) : eps_neg;
    uint32_t neg2 = eps_neg ^ 1u;

    uint32_t a0, a1, a2, b0, b1, b2, r0, r1, r2;
    lds_get(s_lds, ax_ptr(wbase, ax1, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax1, j), b0, b1, b2);
    if (neg1) vec3_neg(b0, b1, b2, b0, b1, b2);
    if (!vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2)) return 0u;
    uint32_t z1 = ((r0 | r1 | r2) == 0u) ? 1u : 0u;
    uint32_t bc = (mode == R3Z_MODE_Z) ? vec3_big_count(r0, r1, r2) : 0u;

    lds_get(s_lds, ax_ptr(wbase, ax2, j), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax2, i), b0, b1, b2);
    if (neg2) vec3_neg(b0, b1, b2, b0, b1, b2);
    if (!vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2)) return 0u;
    uint32_t z2 = ((r0 | r1 | r2) == 0u) ? 1u : 0u;
    bc += (mode == R3Z_MODE_Z) ? vec3_big_count(r0, r1, r2) : 0u;
    out_big = bc;
    return (z1 || z2) ? 2u : 1u;
}

DEV void write_flip_lds_lane0(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t ax,
    uint32_t dr,
    uint32_t eps_neg,
    uint32_t w_neg,
    uint32_t src_i,
    uint32_t src_j,
    uint32_t dst_i,
    uint32_t dst_j
) {
    uint32_t ax1 = (ax == 0u) ? 1u : 0u;
    uint32_t ax2 = (ax == 2u) ? 1u : 2u;
    uint32_t neg1 = (ax == 2u) ? (eps_neg ^ w_neg) : eps_neg;
    uint32_t neg2 = eps_neg ^ 1u;

    uint32_t s_a = (dr == 0u) ? src_i : src_j;
    uint32_t s_b = (dr == 0u) ? src_j : src_i;
    uint32_t d_a = (dr == 0u) ? dst_i : dst_j;
    uint32_t d_b = (dr == 0u) ? dst_j : dst_i;

    uint32_t a0, a1, a2, b0, b1, b2, r10, r11, r12, r20, r21, r22;
    lds_get(s_lds, ax_ptr(wbase, ax1, s_a), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax1, s_b), b0, b1, b2);
    if (neg1) vec3_neg(b0, b1, b2, b0, b1, b2);
    vec3_add(mode, a0, a1, a2, b0, b1, b2, r10, r11, r12);

    lds_get(s_lds, ax_ptr(wbase, ax2, s_b), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax2, s_a), b0, b1, b2);
    if (neg2) vec3_neg(b0, b1, b2, b0, b1, b2);
    vec3_add(mode, a0, a1, a2, b0, b1, b2, r20, r21, r22);

    if (dst_i != src_i) copy_triple_lds(s_lds, wbase, dst_i, src_i);
    if (dst_j != src_j) copy_triple_lds(s_lds, wbase, dst_j, src_j);
    lds_set(s_lds, ax_ptr(wbase, ax1, d_a), r10, r11, r12);
    lds_set(s_lds, ax_ptr(wbase, ax2, d_b), r20, r21, r22);
    canonicalize_slot_lds(s_lds, wbase, dst_i, mode);
    canonicalize_slot_lds(s_lds, wbase, dst_j, mode);
}

// ----------------------------------------------------------------------------
// Wave32 Collaborative Flip + FULL 1-Step Flip-to-Reduce Lookahead
// ----------------------------------------------------------------------------

DEV uint32_t lds_eq_ax_signed(const uint32_t* s_lds, uint32_t wbase, uint32_t ax, uint32_t i, uint32_t j) {
    if (lds_eq(s_lds, wbase, ax, i, j)) return 1u;
    if (ax < 2u) return 0u;
    uint32_t wj0, wj1, wj2, nw0, nw1, nw2;
    lds_get(s_lds, ax_ptr(wbase, 2u, j), wj0, wj1, wj2);
    vec3_neg(wj0, wj1, wj2, nw0, nw1, nw2);
    uint32_t pi = ax_ptr(wbase, 2u, i);
    return (s_lds[pi] == nw0
         && s_lds[pi + R3Z_LDS_SLOTS] == nw1
         && s_lds[pi + 2u * R3Z_LDS_SLOTS] == nw2) ? 1u : 0u;
}

DEV uint32_t warp_check_1step_fast(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t rank,
    uint32_t chunks,
    uint32_t ax,
    uint32_t eps_n,
    uint32_t w_neg,
    uint32_t i,
    uint32_t j,
    uint32_t lane,
    uint32_t& out_dr
) {
    uint32_t ax1 = (ax == 0u) ? 1u : 0u;
    uint32_t ax2 = (ax == 2u) ? 1u : 2u;
    uint32_t neg1 = (ax == 2u) ? (eps_n ^ w_neg) : eps_n;
    uint32_t neg2 = eps_n ^ 1u;

    uint32_t a0, a1, a2, b0, b1, b2, r10, r11, r12, r20, r21, r22;
    lds_get(s_lds, ax_ptr(wbase, ax1, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax1, j), b0, b1, b2);
    if (neg1) vec3_neg(b0, b1, b2, b0, b1, b2);
    if (!vec3_add(mode, a0, a1, a2, b0, b1, b2, r10, r11, r12)) return 0u;
    uint32_t m1_s = r10 | r11 | r12;
    if (m1_s == 0u) { out_dr = 0u; return 1u; }
    if (((r12 >> (uint32_t)__builtin_ctz(m1_s)) & 1u) != 0u) vec3_neg(r10, r11, r12, r10, r11, r12);

    lds_get(s_lds, ax_ptr(wbase, ax2, j), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax2, i), b0, b1, b2);
    if (neg2) vec3_neg(b0, b1, b2, b0, b1, b2);
    if (!vec3_add(mode, a0, a1, a2, b0, b1, b2, r20, r21, r22)) return 0u;
    uint32_t m2_s = r20 | r21 | r22;
    if (m2_s == 0u) { out_dr = 0u; return 1u; }
    if (ax2 < 2u && ((r22 >> (uint32_t)__builtin_ctz(m2_s)) & 1u) != 0u) vec3_neg(r20, r21, r22, r20, r21, r22);

    uint32_t nr20 = r20, nr21 = r21, nr22 = r22;
    if (ax2 == 2u) vec3_neg(r20, r21, r22, nr20, nr21, nr22);

    // Hoist warp-uniform lookahead targets to SGPRs to reduce VGPR pressure!
    r10  = __builtin_amdgcn_readfirstlane(r10);
    r11  = __builtin_amdgcn_readfirstlane(r11);
    r12  = __builtin_amdgcn_readfirstlane(r12);
    r20  = __builtin_amdgcn_readfirstlane(r20);
    r21  = __builtin_amdgcn_readfirstlane(r21);
    r22  = __builtin_amdgcn_readfirstlane(r22);
    nr20 = __builtin_amdgcn_readfirstlane(nr20);
    nr21 = __builtin_amdgcn_readfirstlane(nr21);
    nr22 = __builtin_amdgcn_readfirstlane(nr22);

    uint32_t hit0 = 0u, hit1 = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t ck = 0u; ck < chunks; ck++) {
        uint32_t k = (ck << 5) + lane;
        uint32_t h0 = 0u, h1 = 0u;
        if (k < rank && k != i && k != j) {
            uint32_t p1 = ax_ptr(wbase, ax1, k);
            uint32_t m1 = (s_lds[p1] == r10
                        && s_lds[p1 + R3Z_LDS_SLOTS] == r11
                        && s_lds[p1 + 2u * R3Z_LDS_SLOTS] == r12) ? 1u : 0u;
            uint32_t p2 = ax_ptr(wbase, ax2, k);
            uint32_t k20 = s_lds[p2], k21 = s_lds[p2 + R3Z_LDS_SLOTS], k22 = s_lds[p2 + 2u * R3Z_LDS_SLOTS];
            uint32_t m2 = ((k20 == r20 && k21 == r21 && k22 == r22)
                        || (ax2 == 2u && k20 == nr20 && k21 == nr21 && k22 == nr22)) ? 1u : 0u;
            if (m1 != 0u || m2 != 0u) {
                uint32_t eq_ax = lds_eq_ax_signed(s_lds, wbase, ax, k, i);
                if (m1 != 0u) {
                    if (eq_ax != 0u) { h0 = 1u; h1 = 1u; }
                    else {
                        if (lds_eq_ax_signed(s_lds, wbase, ax2, k, i)) h0 = 1u;
                        if (lds_eq_ax_signed(s_lds, wbase, ax2, k, j)) h1 = 1u;
                    }
                }
                if (m2 != 0u) {
                    if (eq_ax != 0u) { h0 = 1u; h1 = 1u; }
                    else {
                        if (lds_eq(s_lds, wbase, ax1, k, j)) h0 = 1u;
                        if (lds_eq(s_lds, wbase, ax1, k, i)) h1 = 1u;
                    }
                }
            }
        }
        uint32_t bm0 = (uint32_t)__builtin_amdgcn_ballot_w32(h0 != 0u);
        uint32_t bm1 = (uint32_t)__builtin_amdgcn_ballot_w32(h1 != 0u);
        if (bm0 != 0u) { hit0 = 1u; if (mode == R3Z_MODE_F3) break; }
        if (bm1 != 0u) { hit1 = 1u; if (mode == R3Z_MODE_F3 && hit0 != 0u) break; }
    }

    if (hit0 == 0u && hit1 == 0u) return 0u;
    if (mode == R3Z_MODE_F3) {
        out_dr = (hit0 != 0u) ? 0u : 1u;
        return 1u;
    }

    // MODE_Z exact non-overflow confirmation on the rare (<0.1%) match!
    #pragma clang loop unroll(disable)
    for (uint32_t dr_try = 0u; dr_try < 2u; dr_try++) {
        if ((dr_try == 0u && hit0 == 0u) || (dr_try == 1u && hit1 == 0u)) continue;
        if (lane == 0u) {
            write_flip_lds_lane0(s_lds, wbase, mode, ax, dr_try, eps_n, w_neg, i, j, 84u, 85u);
        }
        wave_lds_fence();
        #pragma clang loop unroll(disable)
        for (uint32_t ck = 0u; ck < chunks; ck++) {
            uint32_t k = (ck << 5) + lane;
            uint32_t hk = (k < rank && k != i && k != j
                && (can_merge_lds(s_lds, wbase, mode, 84u, k) || can_merge_lds(s_lds, wbase, mode, 85u, k))) ? 1u : 0u;
            if (__builtin_amdgcn_ballot_w32(hk != 0u) != 0u) {
                out_dr = dr_try;
                return 1u;
            }
        }
    }
    return 0u;
}

DEV uint32_t warp_flip_step(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t walker_mode,
    uint32_t rank,
    uint32_t best_rank,
    uint32_t lane,
    uint64_t d0,
    uint64_t d1
) {
    if (rank <= 1u) return 0u;
    uint32_t wm = wbase + R3Z_OFF_WM;
    uint32_t chunks = (rank + 31u) >> 5;
    uint32_t cool_now = s_lds[wm + 61u];
    uint32_t i_base = (cool_now > 0u && (cool_now & 1u) == 0u) ? (rank - 1u) : mod_u10((uint32_t)d0, rank);
    uint32_t i_stride = 1u + mod_u10((uint32_t)(d0 >> 40), rank - 1u);
    uint32_t ax_pref = mod_u10((uint32_t)(d0 >> 16), 3u);
    uint32_t eps_pref = (uint32_t)(d1 & 1ULL);
    uint32_t dr_pref = (uint32_t)((d1 >> 1) & 1ULL);

    uint32_t chosen_i = i_base;
    uint32_t cnt_u = 0u, cnt_v = 0u, cnt_w = 0u;
    uint32_t direct_red = 0u;

    #pragma clang loop unroll(disable)
    for (uint32_t attempt = 0u; attempt < 8u; attempt++) {
        if (attempt > 0u) {
            chosen_i += i_stride;
            if (chosen_i >= rank) chosen_i -= rank;
        }

        cnt_u = 0u; cnt_v = 0u; cnt_w = 0u;
        if (lane < 9u) s_lds[wm + lane] = 0u;
        wave_lds_fence();
        direct_red = 0u;

        // Hoist warp-uniform chosen_i vectors into SGPRs ONCE (eliminates >65% of inner-loop LDS reads!)
        uint32_t ci_u = __builtin_amdgcn_readfirstlane(chosen_i);
        uint32_t ui0, ui1, ui2, vi0, vi1, vi2, wi0, wi1, wi2, nwi0, nwi1, nwi2;
        lds_get(s_lds, ax_ptr(wbase, 0u, ci_u), ui0, ui1, ui2);
        lds_get(s_lds, ax_ptr(wbase, 1u, ci_u), vi0, vi1, vi2);
        lds_get(s_lds, ax_ptr(wbase, 2u, ci_u), wi0, wi1, wi2);
        ui0 = __builtin_amdgcn_readfirstlane(ui0);
        ui1 = __builtin_amdgcn_readfirstlane(ui1);
        ui2 = __builtin_amdgcn_readfirstlane(ui2);
        vi0 = __builtin_amdgcn_readfirstlane(vi0);
        vi1 = __builtin_amdgcn_readfirstlane(vi1);
        vi2 = __builtin_amdgcn_readfirstlane(vi2);
        wi0 = __builtin_amdgcn_readfirstlane(wi0);
        wi1 = __builtin_amdgcn_readfirstlane(wi1);
        wi2 = __builtin_amdgcn_readfirstlane(wi2);
        vec3_neg(wi0, wi1, wi2, nwi0, nwi1, nwi2);

        #pragma clang loop unroll(disable)
        for (uint32_t ch = 0u; ch < chunks; ch++) {
            uint32_t j = (ch << 5) + lane;
            uint32_t d_red = 0u, fu = 0u, fv = 0u, fw = 0u;
            if (j < rank && j != ci_u) {
                uint32_t uj0, uj1, uj2, vj0, vj1, vj2, wj0, wj1, wj2;
                lds_get(s_lds, ax_ptr(wbase, 0u, j), uj0, uj1, uj2);
                uint32_t u_eq = (uj0 == ui0 && uj1 == ui1 && uj2 == ui2) ? 1u : 0u;
                lds_get(s_lds, ax_ptr(wbase, 1u, j), vj0, vj1, vj2);
                uint32_t v_eq = (vj0 == vi0 && vj1 == vi1 && vj2 == vi2) ? 1u : 0u;
                lds_get(s_lds, ax_ptr(wbase, 2u, j), wj0, wj1, wj2);
                uint32_t w_pos = (wj0 == wi0 && wj1 == wi1 && wj2 == wi2) ? 1u : 0u;
                uint32_t w_neg = (wj0 == nwi0 && wj1 == nwi1 && wj2 == nwi2) ? 1u : 0u;

                uint32_t t0, t1, t2;
                if (u_eq && v_eq) {
                    d_red = (mode == R3Z_MODE_F3) ? 1u : vec3_add(mode, wi0, wi1, wi2, wj0, wj1, wj2, t0, t1, t2);
                } else if ((u_eq || v_eq) && (w_pos || w_neg)) {
                    if (mode == R3Z_MODE_F3) {
                        d_red = 1u;
                    } else if (u_eq) {
                        uint32_t b0 = vj0, b1 = vj1, b2 = vj2;
                        if (w_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
                        d_red = vec3_add(mode, vi0, vi1, vi2, b0, b1, b2, t0, t1, t2);
                    } else {
                        uint32_t b0 = uj0, b1 = uj1, b2 = uj2;
                        if (w_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
                        d_red = vec3_add(mode, ui0, ui1, ui2, b0, b1, b2, t0, t1, t2);
                    }
                }

                if (d_red == 0u) {
                    if (mode == R3Z_MODE_F3) {
                        fu = u_eq;
                        fv = v_eq;
                        fw = (w_pos | w_neg);
                    } else {
                        uint32_t dummy = 0u;
                        if (u_eq) {
                            if (eval_flip_lds(s_lds, wbase, mode, 0u, 0u, 0u, ci_u, j, dummy) != 0u
                                || eval_flip_lds(s_lds, wbase, mode, 0u, 1u, 0u, ci_u, j, dummy) != 0u) fu = 1u;
                        }
                        if (v_eq) {
                            if (eval_flip_lds(s_lds, wbase, mode, 1u, 0u, 0u, ci_u, j, dummy) != 0u
                                || eval_flip_lds(s_lds, wbase, mode, 1u, 1u, 0u, ci_u, j, dummy) != 0u) fv = 1u;
                        }
                        if (w_pos || w_neg) {
                            if (eval_flip_lds(s_lds, wbase, mode, 2u, 0u, w_neg, ci_u, j, dummy) != 0u
                                || eval_flip_lds(s_lds, wbase, mode, 2u, 1u, w_neg, ci_u, j, dummy) != 0u) fw = 1u;
                        }
                    }
                }
            }
            if (__builtin_amdgcn_ballot_w32(d_red != 0u) != 0u) {
                direct_red = 1u;
                break;
            }
            uint32_t bu = (uint32_t)__builtin_amdgcn_ballot_w32(fu != 0u);
            uint32_t bv = (uint32_t)__builtin_amdgcn_ballot_w32(fv != 0u);
            uint32_t bw = (uint32_t)__builtin_amdgcn_ballot_w32(fw != 0u);
            if (lane == 0u) {
                s_lds[wm + 0u + ch] = bu;
                s_lds[wm + 3u + ch] = bv;
                s_lds[wm + 6u + ch] = bw;
            }
            cnt_u += (uint32_t)__builtin_popcount(bu);
            cnt_v += (uint32_t)__builtin_popcount(bv);
            cnt_w += (uint32_t)__builtin_popcount(bw);
        }
        wave_lds_fence();
        if (direct_red != 0u || (cnt_u + cnt_v + cnt_w) > 0u) break;
    }

    if (direct_red != 0u) {
        if (lane == 0u) {
            s_lds[wm + 9u] = chosen_i;
            s_lds[wm + 18u] += 1u;
        }
        wave_lds_fence();
        return 1u;
    }

    uint32_t total_p = cnt_u + cnt_v + cnt_w;
    if (total_p == 0u) return 0u;

    uint32_t c_ax = 0u, c_j = 0u, c_dr = 0u, c_eps = 0u, found = 0u;

    // Fast single-pass cooldown-gated 1-step flip-to-reduce lookahead (up to 6 partners!)
    if (cool_now == 0u || rank <= best_rank) {
        uint32_t checked = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t ak = 0u; ak < 3u && found == 0u && checked < 6u; ak++) {
            uint32_t ax = ax_pref + ak;
            if (ax >= 3u) ax -= 3u;
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < chunks && found == 0u && checked < 6u; ch++) {
                uint32_t mask = s_lds[wm + ax * 3u + ch];
                #pragma clang loop unroll(disable)
                while (mask != 0u && checked < 6u) {
                    uint32_t j = (ch << 5) + (uint32_t)__builtin_ctz(mask);
                    mask &= (mask - 1u);
                    uint32_t w_neg = (ax == 2u && !lds_eq(s_lds, wbase, 2u, chosen_i, j)) ? 1u : 0u;

                    #pragma clang loop unroll(disable)
                    for (uint32_t ek = 0u; ek < 2u; ek++) {
                        uint32_t eps_n = eps_pref ^ ek;
                        uint32_t hit_dr = 0u;
                        if (warp_check_1step_fast(s_lds, wbase, mode, rank, chunks, ax, eps_n, w_neg, chosen_i, j, lane, hit_dr)) {
                            c_ax = ax; c_j = j; c_dr = hit_dr; c_eps = eps_n; found = 1u;
                            break;
                        }
                    }
                    checked += 1u;
                    if (found != 0u) break;
                }
            }
        }
    }

    if (found == 0u) {
        uint32_t pick = mod_u10((uint32_t)(d0 >> 24), total_p);
        if (pick < cnt_u) {
            c_ax = 0u; c_j = select_from_3words(s_lds, wm + 0u, pick);
        } else if (pick < cnt_u + cnt_v) {
            c_ax = 1u; c_j = select_from_3words(s_lds, wm + 3u, pick - cnt_u);
        } else {
            c_ax = 2u; c_j = select_from_3words(s_lds, wm + 6u, pick - cnt_u - cnt_v);
        }
        c_dr = dr_pref;
        c_eps = eps_pref;
    }

    if (lane == 0u) {
        uint32_t w_neg = (c_ax == 2u && !lds_eq(s_lds, wbase, 2u, chosen_i, c_j)) ? 1u : 0u;
        uint32_t pick_eps = c_eps;
        if (found == 0u) {
            uint32_t b0 = 0u, b1 = 0u;
            uint32_t s0 = eval_flip_lds(s_lds, wbase, mode, c_ax, eps_pref, w_neg, chosen_i, c_j, b0);
            uint32_t s1 = eval_flip_lds(s_lds, wbase, mode, c_ax, eps_pref ^ 1u, w_neg, chosen_i, c_j, b1);
            if (s0 == 0u) {
                pick_eps = eps_pref ^ 1u;
            } else if (s1 != 0u && mode == R3Z_MODE_Z) {
                // Ternary-biased walkers (50%) prefer smaller big_count always; full {-3..+3} walkers cap big explosion!
                if ((((walker_mode & 4u) != 0u) && b1 < b0) || (b0 > 2u && b1 < b0)) {
                    pick_eps = eps_pref ^ 1u;
                }
            }
        }
        write_flip_lds_lane0(s_lds, wbase, mode, c_ax, c_dr, pick_eps, w_neg, chosen_i, c_j, chosen_i, c_j);
        s_lds[wm + 9u]  = chosen_i;
        s_lds[wm + 10u] = c_j;
        s_lds[wm + 18u] += 1u;
        if (cool_now > 0u) s_lds[wm + 61u] = cool_now - 1u;
    }
    wave_lds_fence();
    return 1u;
}

// ----------------------------------------------------------------------------
// Kauers-Moosbauer PLUS & Smart Partner/Support SPLIT
// ----------------------------------------------------------------------------

DEV uint32_t check_plus_lds(
    const uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t ax,
    uint32_t a_neg,
    uint32_t b_neg,
    uint32_t i,
    uint32_t j
) {
    uint32_t ax1 = (ax == 0u) ? 1u : 0u;
    uint32_t ax2 = (ax == 2u) ? 1u : 2u;
    uint32_t a0, a1, a2, b0, b1, b2, r0, r1, r2;

    lds_get(s_lds, ax_ptr(wbase, ax1, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax1, j), b0, b1, b2);
    if (a_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    if (!vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2) || (r0 | r1 | r2) == 0u) return 0u;

    lds_get(s_lds, ax_ptr(wbase, ax2, j), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax2, i), b0, b1, b2);
    if (b_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    if (!vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2) || (r0 | r1 | r2) == 0u) return 0u;

    lds_get(s_lds, ax_ptr(wbase, ax, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax, j), b0, b1, b2);
    if (!a_neg) vec3_neg(a0, a1, a2, a0, a1, a2);
    if (!b_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    if (!vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2) || (r0 | r1 | r2) == 0u) return 0u;
    return 1u;
}

DEV void commit_plus_lds_lane0(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t ax,
    uint32_t a_neg,
    uint32_t b_neg,
    uint32_t i,
    uint32_t j,
    uint32_t new_slot
) {
    uint32_t ax1 = (ax == 0u) ? 1u : 0u;
    uint32_t ax2 = (ax == 2u) ? 1u : 2u;
    uint32_t a0, a1, a2, b0, b1, b2, r0, r1, r2;

    lds_get(s_lds, ax_ptr(wbase, ax1, j), a0, a1, a2);
    lds_set(s_lds, ax_ptr(wbase, ax1, new_slot), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax2, i), a0, a1, a2);
    lds_set(s_lds, ax_ptr(wbase, ax2, new_slot), a0, a1, a2);

    lds_get(s_lds, ax_ptr(wbase, ax, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax, j), b0, b1, b2);
    if (!a_neg) vec3_neg(a0, a1, a2, a0, a1, a2);
    if (!b_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2);
    lds_set(s_lds, ax_ptr(wbase, ax, new_slot), r0, r1, r2);

    lds_get(s_lds, ax_ptr(wbase, ax1, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax1, j), b0, b1, b2);
    if (a_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2);
    lds_set(s_lds, ax_ptr(wbase, ax1, i), r0, r1, r2);

    lds_get(s_lds, ax_ptr(wbase, ax2, j), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax2, i), b0, b1, b2);
    if (b_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2);
    lds_set(s_lds, ax_ptr(wbase, ax2, j), r0, r1, r2);

    canonicalize_slot_lds(s_lds, wbase, i, mode);
    canonicalize_slot_lds(s_lds, wbase, j, mode);
    canonicalize_slot_lds(s_lds, wbase, new_slot, mode);
}

DEV uint32_t supp_mask_lds(const uint32_t* s_lds, uint32_t wbase, uint32_t ax, uint32_t idx) {
    uint32_t p = ax_ptr(wbase, ax, idx);
    return s_lds[p] | s_lds[p + R3Z_LDS_SLOTS] | s_lds[p + 2u * R3Z_LDS_SLOTS];
}

DEV void stage_plus_vecs_slot84_lane0(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t ax,
    uint32_t a_neg,
    uint32_t b_neg,
    uint32_t i,
    uint32_t j
) {
    uint32_t ax1 = (ax == 0u) ? 1u : 0u;
    uint32_t ax2 = (ax == 2u) ? 1u : 2u;
    uint32_t a0, a1, a2, b0, b1, b2, r0, r1, r2;

    lds_get(s_lds, ax_ptr(wbase, ax, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax, j), b0, b1, b2);
    if (!a_neg) vec3_neg(a0, a1, a2, a0, a1, a2);
    if (!b_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2);
    if (ax < 2u && (r0 | r1 | r2) != 0u && ((r2 >> (uint32_t)__builtin_ctz(r0 | r1 | r2)) & 1u) != 0u) {
        vec3_neg(r0, r1, r2, r0, r1, r2);
    }
    lds_set(s_lds, ax_ptr(wbase, ax, 84u), r0, r1, r2);

    lds_get(s_lds, ax_ptr(wbase, ax1, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax1, j), b0, b1, b2);
    if (a_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2);
    if (ax1 < 2u && (r0 | r1 | r2) != 0u && ((r2 >> (uint32_t)__builtin_ctz(r0 | r1 | r2)) & 1u) != 0u) {
        vec3_neg(r0, r1, r2, r0, r1, r2);
    }
    lds_set(s_lds, ax_ptr(wbase, ax1, 84u), r0, r1, r2);

    lds_get(s_lds, ax_ptr(wbase, ax2, j), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax2, i), b0, b1, b2);
    if (b_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2);
    if (ax2 < 2u && (r0 | r1 | r2) != 0u && ((r2 >> (uint32_t)__builtin_ctz(r0 | r1 | r2)) & 1u) != 0u) {
        vec3_neg(r0, r1, r2, r0, r1, r2);
    }
    lds_set(s_lds, ax_ptr(wbase, ax2, 84u), r0, r1, r2);
}

DEV uint32_t check_split_flip_lds(
    const uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t ax,
    uint32_t s_neg,
    uint32_t e_neg,
    uint32_t i,
    uint32_t j,
    uint32_t& out_da_pop
) {
    uint32_t ax1 = (ax == 0u) ? 1u : 0u;
    uint32_t ax2 = (ax == 2u) ? 1u : 2u;
    uint32_t a0, a1, a2, b0, b1, b2, r0, r1, r2;

    // d_a = a_i - s * a_j
    lds_get(s_lds, ax_ptr(wbase, ax, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax, j), b0, b1, b2);
    if (!s_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    if (!vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2) || (r0 | r1 | r2) == 0u) return 0u;
    out_da_pop = (uint32_t)__builtin_popcount(r0 | r1 | r2);

    // d_b = s * b_i + e * b_j
    lds_get(s_lds, ax_ptr(wbase, ax1, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax1, j), b0, b1, b2);
    if (s_neg) vec3_neg(a0, a1, a2, a0, a1, a2);
    if (e_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    if (!vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2) || (r0 | r1 | r2) == 0u) return 0u;

    // d_c = c_j - e * c_i
    lds_get(s_lds, ax_ptr(wbase, ax2, j), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax2, i), b0, b1, b2);
    if (!e_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    if (!vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2) || (r0 | r1 | r2) == 0u) return 0u;
    return 1u;
}

DEV void commit_split_flip_lds_lane0(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t ax,
    uint32_t s_neg,
    uint32_t e_neg,
    uint32_t i,
    uint32_t j,
    uint32_t new_slot
) {
    uint32_t ax1 = (ax == 0u) ? 1u : 0u;
    uint32_t ax2 = (ax == 2u) ? 1u : 2u;
    uint32_t a0, a1, a2, b0, b1, b2, r0, r1, r2;

    // new_slot gets (a_j, s*b_i + e*b_j, c_i)
    lds_get(s_lds, ax_ptr(wbase, ax, j), a0, a1, a2);
    lds_set(s_lds, ax_ptr(wbase, ax, new_slot), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax2, i), a0, a1, a2);
    lds_set(s_lds, ax_ptr(wbase, ax2, new_slot), a0, a1, a2);

    lds_get(s_lds, ax_ptr(wbase, ax1, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax1, j), b0, b1, b2);
    if (s_neg) vec3_neg(a0, a1, a2, a0, a1, a2);
    if (e_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2);
    lds_set(s_lds, ax_ptr(wbase, ax1, new_slot), r0, r1, r2);

    // i gets a_i - s * a_j (keeping b_i, c_i)
    lds_get(s_lds, ax_ptr(wbase, ax, i), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax, j), b0, b1, b2);
    if (!s_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2);
    lds_set(s_lds, ax_ptr(wbase, ax, i), r0, r1, r2);

    // j gets c_j - e * c_i (keeping a_j, b_j)
    lds_get(s_lds, ax_ptr(wbase, ax2, j), a0, a1, a2);
    lds_get(s_lds, ax_ptr(wbase, ax2, i), b0, b1, b2);
    if (!e_neg) vec3_neg(b0, b1, b2, b0, b1, b2);
    vec3_add(mode, a0, a1, a2, b0, b1, b2, r0, r1, r2);
    lds_set(s_lds, ax_ptr(wbase, ax2, j), r0, r1, r2);

    canonicalize_slot_lds(s_lds, wbase, i, mode);
    canonicalize_slot_lds(s_lds, wbase, j, mode);
    canonicalize_slot_lds(s_lds, wbase, new_slot, mode);
}

DEV uint32_t warp_plus_or_split_step(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t walker_mode,
    uint32_t& rank,
    uint32_t slack_lim,
    uint32_t lane,
    uint64_t d0,
    uint64_t d1
) {
    if (rank >= slack_lim || rank >= R3Z_MAX_RANK || rank <= 1u) return 0u;

    uint32_t wm = wbase + R3Z_OFF_WM;
    uint32_t idx_i = mod_u10((uint32_t)d0, rank);
    uint32_t ax_p = mod_u10((uint32_t)(d0 >> 16), 3u);
    uint32_t j_rot = (uint32_t)((d0 >> 24) & 31u);
    uint32_t ab_start = (uint32_t)(d1 & 3ULL);
    uint32_t chunks = (rank + 31u) >> 5;
    uint32_t new_slot = rank;
    uint32_t move_kind = (uint32_t)((d0 >> 56) & 3ULL);

    if (move_kind == 0u) {
        // ---- Exact Signed Partner-Guided `split` + Immediate Flip (NEVER self-destructs!) ----
        // Picks j minimizing weight(a_i - s*a_j), preferring strict submask overlap, then splits & flips!
        uint32_t am_i = supp_mask_lds(s_lds, wbase, ax_p, idx_i);
        uint32_t my_sc = 127u;
        uint32_t my_j = 0xFFFFFFFFu;
        uint32_t my_se = ab_start;
        #pragma clang loop unroll(disable)
        for (uint32_t ch = 0u; ch < chunks; ch++) {
            uint32_t j = (ch << 5) + lane;
            if (j < rank && j != idx_i) {
                uint32_t am_j = supp_mask_lds(s_lds, wbase, ax_p, j);
                if (am_j == am_i) continue;
                uint32_t is_sub = ((am_i & am_j) == am_j) ? 1u : 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t dk = 0u; dk < 4u; dk++) {
                    uint32_t se = (ab_start + dk) & 3u;
                    uint32_t da_pop = 20u;
                    if (check_split_flip_lds(s_lds, wbase, mode, ax_p, se & 1u, (se >> 1) & 1u, idx_i, j, da_pop)) {
                        uint32_t sc = is_sub ? da_pop : (32u + da_pop);
                        if (sc > 126u) sc = 126u;
                        if (sc < my_sc) { my_sc = sc; my_j = j; my_se = se; }
                    }
                }
            }
        }
        uint32_t valid_m = (uint32_t)__builtin_amdgcn_ballot_w32(my_j != 0xFFFFFFFFu);
        if (valid_m != 0u) {
            uint32_t active = valid_m;
            #pragma clang loop unroll(disable)
            for (int32_t b = 6; b >= 0; b--) {
                uint32_t bit = 1u << (uint32_t)b;
                uint32_t m = (uint32_t)__builtin_amdgcn_ballot_w32((my_sc & bit) == 0u) & active;
                if (m != 0u) active = m;
            }
            uint32_t wlane = (uint32_t)__builtin_ctz(active);
            uint32_t sp_j = __builtin_amdgcn_readlane(my_j, wlane);
            uint32_t sp_se = __builtin_amdgcn_readlane(my_se, wlane);
            if (lane == 0u) {
                commit_split_flip_lds_lane0(
                    s_lds, wbase, mode, ax_p, sp_se & 1u, (sp_se >> 1) & 1u, idx_i, sp_j, new_slot
                );
                s_lds[wm + 9u]  = new_slot;
                s_lds[wm + 10u] = sp_j;
                s_lds[wm + 11u] = idx_i;
                s_lds[wm + 19u] += 1u;
            }
            wave_lds_fence();
            rank += 1u;
            return 1u;
        }
    }

    uint32_t chosen_j = 0xFFFFFFFFu;
    uint32_t chosen_ab = ab_start;

    if (move_kind == 1u) {
        // ---- External-Edge-Closure PLUS: maximize external 1-axis matches among 5 candidate partners! ----
        uint32_t best_j = 0xFFFFFFFFu;
        uint32_t best_ab = ab_start;
        uint32_t best_sc = 0u;
        uint32_t seed_c = (uint32_t)(d0 >> 10);

        #pragma clang loop unroll(disable)
        for (uint32_t pr = 0u; pr < 5u; pr++) {
            uint32_t cr = mod_u10(seed_c + pr * 19u, rank - 1u);
            uint32_t cand = (cr >= idx_i) ? (cr + 1u) : cr;

            uint32_t found_ab = 4u;
            #pragma clang loop unroll(disable)
            for (uint32_t dk = 0u; dk < 4u; dk++) {
                uint32_t ab = (ab_start + dk) & 3u;
                if (check_plus_lds(s_lds, wbase, mode, ax_p, ab & 1u, (ab >> 1) & 1u, idx_i, cand)) {
                    found_ab = ab;
                    break;
                }
            }
            if (found_ab >= 4u) continue;

            if (lane == 0u) {
                stage_plus_vecs_slot84_lane0(s_lds, wbase, mode, ax_p, found_ab & 1u, (found_ab >> 1) & 1u, idx_i, cand);
            }
            wave_lds_fence();

            uint32_t hu = 0u, hv = 0u, hw = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < chunks; ch++) {
                uint32_t k = (ch << 5) + lane;
                uint32_t mu = 0u, mv = 0u, mw = 0u;
                if (k < rank && k != idx_i && k != cand) {
                    mu = lds_eq(s_lds, wbase, 0u, 84u, k);
                    mv = lds_eq(s_lds, wbase, 1u, 84u, k);
                    if (lds_eq(s_lds, wbase, 2u, 84u, k)) {
                        mw = 1u;
                    } else {
                        uint32_t wk0, wk1, wk2, nw0, nw1, nw2;
                        lds_get(s_lds, ax_ptr(wbase, 2u, k), wk0, wk1, wk2);
                        vec3_neg(wk0, wk1, wk2, nw0, nw1, nw2);
                        uint32_t p84 = ax_ptr(wbase, 2u, 84u);
                        if (s_lds[p84] == nw0 && s_lds[p84 + R3Z_LDS_SLOTS] == nw1
                            && s_lds[p84 + 2u * R3Z_LDS_SLOTS] == nw2) mw = 1u;
                    }
                }
                hu |= (uint32_t)__builtin_amdgcn_ballot_w32(mu != 0u);
                hv |= (uint32_t)__builtin_amdgcn_ballot_w32(mv != 0u);
                hw |= (uint32_t)__builtin_amdgcn_ballot_w32(mw != 0u);
            }
            uint32_t sc = ((hu != 0u) ? 1u : 0u) + ((hv != 0u) ? 1u : 0u) + ((hw != 0u) ? 1u : 0u);
            if (best_j == 0xFFFFFFFFu || sc > best_sc) {
                best_j = cand;
                best_ab = found_ab;
                best_sc = sc;
                if (best_sc >= 2u) break;
            }
        }
        chosen_j = best_j;
        chosen_ab = best_ab;
    }

    if (chosen_j == 0xFFFFFFFFu && (move_kind == 2u || ((walker_mode & 1u) != 0u && move_kind != 3u))) {
        // ---- Min-Hamming-Overlap PLUS (keeps sparse vectors & Z entries inside {-3..+3}) ----
        uint32_t um_i = supp_mask_lds(s_lds, wbase, 0u, idx_i);
        uint32_t vm_i = supp_mask_lds(s_lds, wbase, 1u, idx_i);
        uint32_t wm_i = supp_mask_lds(s_lds, wbase, 2u, idx_i);
        uint32_t my_h = 127u;
        uint32_t my_j = 0xFFFFFFFFu;
        uint32_t my_ab = ab_start;
        #pragma clang loop unroll(disable)
        for (uint32_t ch = 0u; ch < chunks; ch++) {
            uint32_t j = (ch << 5) + lane;
            if (j < rank && j != idx_i) {
                uint32_t ok_ab = 4u;
                #pragma clang loop unroll(disable)
                for (uint32_t dk = 0u; dk < 4u; dk++) {
                    uint32_t ab = (ab_start + dk) & 3u;
                    if (check_plus_lds(s_lds, wbase, mode, ax_p, ab & 1u, (ab >> 1) & 1u, idx_i, j)) {
                        ok_ab = ab;
                        break;
                    }
                }
                if (ok_ab < 4u) {
                    uint32_t h = (uint32_t)__builtin_popcount(supp_mask_lds(s_lds, wbase, 0u, j) ^ um_i)
                               + (uint32_t)__builtin_popcount(supp_mask_lds(s_lds, wbase, 1u, j) ^ vm_i)
                               + (uint32_t)__builtin_popcount(supp_mask_lds(s_lds, wbase, 2u, j) ^ wm_i);
                    if (h > 126u) h = 126u;
                    if (h < my_h) { my_h = h; my_j = j; my_ab = ok_ab; }
                }
            }
        }
        uint32_t valid_m = (uint32_t)__builtin_amdgcn_ballot_w32(my_j != 0xFFFFFFFFu);
        if (valid_m != 0u) {
            uint32_t active = valid_m;
            #pragma clang loop unroll(disable)
            for (int32_t b = 6; b >= 0; b--) {
                uint32_t bit = 1u << (uint32_t)b;
                uint32_t m = (uint32_t)__builtin_amdgcn_ballot_w32((my_h & bit) == 0u) & active;
                if (m != 0u) active = m;
            }
            uint32_t wlane = (uint32_t)__builtin_ctz(active);
            chosen_j = __builtin_amdgcn_readlane(my_j, wlane);
            chosen_ab = __builtin_amdgcn_readlane(my_ab, wlane);
        }
    }

    if (chosen_j == 0xFFFFFFFFu) {
        // ---- Fast Random Legal PLUS (guaranteed escape from deg-0 rigid local minima!) ----
        uint32_t ch_start = mod_u10((uint32_t)(d0 >> 32), chunks);
        #pragma clang loop unroll(disable)
        for (uint32_t c = 0u; c < chunks; c++) {
            uint32_t ch = ch_start + c;
            if (ch >= chunks) ch -= chunks;
            uint32_t j = (ch << 5) + lane;
            uint32_t ok_ab = 4u;
            if (j < rank && j != idx_i) {
                #pragma clang loop unroll(disable)
                for (uint32_t dk = 0u; dk < 4u; dk++) {
                    uint32_t ab = (ab_start + dk) & 3u;
                    if (check_plus_lds(s_lds, wbase, mode, ax_p, ab & 1u, (ab >> 1) & 1u, idx_i, j)) {
                        ok_ab = ab;
                        break;
                    }
                }
            }
            uint32_t bm = (uint32_t)__builtin_amdgcn_ballot_w32(ok_ab < 4u);
            if (bm != 0u) {
                uint32_t wlane = pick_from_mask32(bm, j_rot);
                chosen_j = (ch << 5) + wlane;
                chosen_ab = __builtin_amdgcn_readlane(ok_ab, wlane);
                break;
            }
        }
    }

    if (chosen_j == 0xFFFFFFFFu) return 0u;

    if (lane == 0u) {
        commit_plus_lds_lane0(s_lds, wbase, mode, ax_p, chosen_ab & 1u, (chosen_ab >> 1) & 1u, idx_i, chosen_j, new_slot);
        s_lds[wm + 9u]  = new_slot;
        s_lds[wm + 10u] = chosen_j;
        s_lds[wm + 11u] = idx_i;
        s_lds[wm + 19u] += 1u;
    }
    wave_lds_fence();
    rank += 1u;
    return 1u;
}

// ----------------------------------------------------------------------------
// Wave32 Exact Symmetry Moves: Cyclic Shift (Square) & Elementary GL Shear
// ----------------------------------------------------------------------------

DEV uint32_t transpose_mask_sq(uint32_t x, uint32_t n) {
    uint32_t out = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n; i++) {
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < n; j++) {
            if ((x >> (i * n + j)) & 1u) out |= (1u << (j * n + i));
        }
    }
    return out;
}

DEV void warp_cyclic_shift_sq(uint32_t* s_lds, uint32_t wbase, uint32_t mode, uint32_t rank, uint32_t n, uint32_t lane) {
    uint32_t chunks = (rank + 31u) >> 5;
    #pragma clang loop unroll(disable)
    for (uint32_t ch = 0u; ch < chunks; ch++) {
        uint32_t k = (ch << 5) + lane;
        if (k < rank) {
            uint32_t u0, u1, u2, v0, v1, v2, w0, w1, w2;
            lds_get(s_lds, ax_ptr(wbase, 0u, k), u0, u1, u2);
            lds_get(s_lds, ax_ptr(wbase, 1u, k), v0, v1, v2);
            lds_get(s_lds, ax_ptr(wbase, 2u, k), w0, w1, w2);
            lds_set(s_lds, ax_ptr(wbase, 0u, k), v0, v1, v2);
            lds_set(s_lds, ax_ptr(wbase, 1u, k), transpose_mask_sq(w0, n), transpose_mask_sq(w1, n), transpose_mask_sq(w2, n));
            lds_set(s_lds, ax_ptr(wbase, 2u, k), transpose_mask_sq(u0, n), transpose_mask_sq(u1, n), transpose_mask_sq(u2, n));
            canonicalize_slot_lds(s_lds, wbase, k, mode);
        }
    }
    wave_lds_fence();
}

DEV uint32_t apply_vec_shear(
    uint32_t mode,
    uint32_t is_row,
    uint32_t mask,
    uint32_t src_pos,
    uint32_t dst_pos,
    uint32_t neg_s,
    uint32_t& b0, uint32_t& b1, uint32_t& b2
) {
    uint32_t x0, x1, x2;
    if (is_row != 0u) {
        x0 = ((b0 >> src_pos) & mask) << dst_pos;
        x1 = ((b1 >> src_pos) & mask) << dst_pos;
        x2 = ((b2 >> src_pos) & mask) << dst_pos;
    } else if (dst_pos > src_pos) {
        uint32_t sh = dst_pos - src_pos;
        x0 = (b0 & mask) << sh;
        x1 = (b1 & mask) << sh;
        x2 = (b2 & mask) << sh;
    } else {
        uint32_t sh = src_pos - dst_pos;
        x0 = (b0 & mask) >> sh;
        x1 = (b1 & mask) >> sh;
        x2 = (b2 & mask) >> sh;
    }
    if (neg_s != 0u) vec3_neg(x0, x1, x2, x0, x1, x2);
    return vec3_add(mode, b0, b1, b2, x0, x1, x2, b0, b1, b2);
}

DEV void apply_vec_signed_swap(
    uint32_t is_row,
    uint32_t mask_a,
    uint32_t mask_b,
    uint32_t pos_a,
    uint32_t pos_b,
    uint32_t neg_b,
    uint32_t& b0, uint32_t& b1, uint32_t& b2
) {
    if (is_row != 0u) {
        uint32_t a0 = (b0 >> pos_a) & mask_a;
        uint32_t a1 = (b1 >> pos_a) & mask_a;
        uint32_t a2 = (b2 >> pos_a) & mask_a;
        uint32_t c0 = (b0 >> pos_b) & mask_a;
        uint32_t c1 = (b1 >> pos_b) & mask_a;
        uint32_t c2 = (b2 >> pos_b) & mask_a;
        uint32_t clr = ~((mask_a << pos_a) | (mask_a << pos_b));
        b0 &= clr; b1 &= clr; b2 &= clr;
        if (neg_b == 0u) vec3_neg(a0, a1, a2, a0, a1, a2);
        else             vec3_neg(c0, c1, c2, c0, c1, c2);
        b0 |= (a0 << pos_b) | (c0 << pos_a);
        b1 |= (a1 << pos_b) | (c1 << pos_a);
        b2 |= (a2 << pos_b) | (c2 << pos_a);
    } else {
        uint32_t a0 = b0 & mask_a, a1 = b1 & mask_a, a2 = b2 & mask_a;
        uint32_t c0 = b0 & mask_b, c1 = b1 & mask_b, c2 = b2 & mask_b;
        uint32_t clr = ~(mask_a | mask_b);
        b0 &= clr; b1 &= clr; b2 &= clr;
        if (neg_b == 0u) vec3_neg(a0, a1, a2, a0, a1, a2);
        else             vec3_neg(c0, c1, c2, c0, c1, c2);
        if (pos_b > pos_a) {
            uint32_t sh = pos_b - pos_a;
            b0 |= (a0 << sh) | (c0 >> sh);
            b1 |= (a1 << sh) | (c1 >> sh);
            b2 |= (a2 << sh) | (c2 >> sh);
        } else {
            uint32_t sh = pos_a - pos_b;
            b0 |= (a0 >> sh) | (c0 << sh);
            b1 |= (a1 >> sh) | (c1 << sh);
            b2 |= (a2 >> sh) | (c2 << sh);
        }
    }
}

DEV void warp_gl_shear(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t mode,
    uint32_t rank,
    uint32_t n,
    uint32_t m,
    uint32_t p,
    uint32_t lane,
    uint64_t d0
) {
    uint32_t sh_ax = mod_u10((uint32_t)(d0 >> 40), 3u);
    uint32_t dim_len = (sh_ax == 0u) ? n : ((sh_ax == 1u) ? m : p);
    if (dim_len < 2u) return;
    uint32_t idx_a = mod_u10((uint32_t)(d0 >> 48), dim_len);
    uint32_t off_b = 1u + mod_u10((uint32_t)(d0 >> 52), dim_len - 1u);
    uint32_t idx_b = idx_a + off_b;
    if (idx_b >= dim_len) idx_b -= dim_len;
    uint32_t s_neg = (uint32_t)((d0 >> 56) & 1ULL);
    uint32_t want_swap = (uint32_t)((d0 >> 57) & 1ULL);

    uint32_t ax1, ax2, is_row1, is_row2;
    uint32_t pa1, pb1, pa2, pb2, src1, dst1, src2, dst2, neg1, neg2;
    uint32_t ma1 = 0u, mb1 = 0u, ma2 = 0u, mb2 = 0u, mask1 = 0u, mask2 = 0u;
    if (sh_ax == 0u) {
        ax1 = 0u; is_row1 = 1u; ma1 = (1u << m) - 1u; mb1 = ma1; pa1 = idx_a * m; pb1 = idx_b * m;
        src1 = pa1; dst1 = pb1; mask1 = ma1; neg1 = s_neg ^ 1u;
        ax2 = 2u; is_row2 = 1u; ma2 = (1u << p) - 1u; mb2 = ma2; pa2 = idx_a * p; pb2 = idx_b * p;
        src2 = pb2; dst2 = pa2; mask2 = ma2; neg2 = s_neg;
    } else if (sh_ax == 1u) {
        ax1 = 0u; is_row1 = 0u; pa1 = idx_a; pb1 = idx_b;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < n; i++) {
            ma1 |= (1u << (i * m + idx_a));
            mb1 |= (1u << (i * m + idx_b));
        }
        src1 = pb1; dst1 = pa1; mask1 = mb1; neg1 = s_neg;
        ax2 = 1u; is_row2 = 1u; ma2 = (1u << p) - 1u; mb2 = ma2; pa2 = idx_a * p; pb2 = idx_b * p;
        src2 = pa2; dst2 = pb2; mask2 = ma2; neg2 = s_neg ^ 1u;
    } else {
        ax1 = 1u; is_row1 = 0u; pa1 = idx_a; pb1 = idx_b;
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < m; j++) {
            ma1 |= (1u << (j * p + idx_a));
            mb1 |= (1u << (j * p + idx_b));
        }
        src1 = pb1; dst1 = pa1; mask1 = mb1; neg1 = s_neg ^ 1u;
        ax2 = 2u; is_row2 = 0u; pa2 = idx_a; pb2 = idx_b;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < n; i++) {
            ma2 |= (1u << (i * p + idx_a));
            mb2 |= (1u << (i * p + idx_b));
        }
        src2 = pa2; dst2 = pb2; mask2 = ma2; neg2 = s_neg;
    }

    uint32_t chunks = (rank + 31u) >> 5;
    if (want_swap == 0u && mode == R3Z_MODE_Z) {
        uint32_t ok_shear = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t try_s = 0u; try_s < 2u; try_s++) {
            uint32_t n1 = neg1 ^ try_s;
            uint32_t n2 = neg2 ^ try_s;
            uint32_t any_ovf = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < chunks; ch++) {
                uint32_t k = (ch << 5) + lane;
                uint32_t ovf = 0u;
                if (k < rank) {
                    uint32_t b0, b1, b2;
                    lds_get(s_lds, ax_ptr(wbase, ax1, k), b0, b1, b2);
                    if (!apply_vec_shear(mode, is_row1, mask1, src1, dst1, n1, b0, b1, b2)) ovf = 1u;
                    lds_get(s_lds, ax_ptr(wbase, ax2, k), b0, b1, b2);
                    if (!apply_vec_shear(mode, is_row2, mask2, src2, dst2, n2, b0, b1, b2)) ovf = 1u;
                }
                if (__builtin_amdgcn_ballot_w32(ovf != 0u) != 0u) { any_ovf = 1u; break; }
            }
            if (any_ovf == 0u) {
                neg1 = n1;
                neg2 = n2;
                ok_shear = 1u;
                break;
            }
        }
        // Fallback to guaranteed 0-overflow SL(d, Z) signed swap if both shear signs overflow {-3..+3}!
        if (ok_shear == 0u) want_swap = 1u;
    }

    #pragma clang loop unroll(disable)
    for (uint32_t ch = 0u; ch < chunks; ch++) {
        uint32_t k = (ch << 5) + lane;
        if (k < rank) {
            uint32_t b0, b1, b2;
            uint32_t p1 = ax_ptr(wbase, ax1, k);
            uint32_t p2 = ax_ptr(wbase, ax2, k);
            if (want_swap == 0u) {
                lds_get(s_lds, p1, b0, b1, b2);
                apply_vec_shear(mode, is_row1, mask1, src1, dst1, neg1, b0, b1, b2);
                lds_set(s_lds, p1, b0, b1, b2);
                lds_get(s_lds, p2, b0, b1, b2);
                apply_vec_shear(mode, is_row2, mask2, src2, dst2, neg2, b0, b1, b2);
                lds_set(s_lds, p2, b0, b1, b2);
            } else {
                lds_get(s_lds, p1, b0, b1, b2);
                apply_vec_signed_swap(is_row1, ma1, mb1, pa1, pb1, s_neg, b0, b1, b2);
                lds_set(s_lds, p1, b0, b1, b2);
                lds_get(s_lds, p2, b0, b1, b2);
                apply_vec_signed_swap(is_row2, ma2, mb2, pa2, pb2, s_neg, b0, b1, b2);
                lds_set(s_lds, p2, b0, b1, b2);
            }
            canonicalize_slot_lds(s_lds, wbase, k, mode);
        }
    }
    wave_lds_fence();
}

// ----------------------------------------------------------------------------
// Deterministic Target/Seed Assignment, Config Validation, & Block Reduction
// ----------------------------------------------------------------------------

DEV uint32_t choose_seed_for_epoch(uint64_t widx, uint64_t epoch, uint64_t aux_flags) {
    if ((aux_flags & 0x10ULL) != 0ULL) return 3u;
    if (epoch == 0ULL) {
        if (widx < 12ULL) return 0u;
        return (uint32_t)((widx >> 5) & 3ULL);
    }
    uint32_t h = (uint32_t)(sm64_mix(widx ^ (epoch * SM64_INC)) & 7ULL);
    if (h == 7u) return 3u;
    return mod_u10(h, 3u);
}

DEV void assign_slot_target(
    uint64_t widx,
    uint64_t aux_flags,
    uint32_t& out_tidx,
    uint32_t& out_mode,
    uint32_t& out_seed_idx
) {
    uint32_t focus = (uint32_t)(aux_flags & 0xFULL);
    out_mode = (uint32_t)(widx & 1ULL);
    if (focus >= 1u && focus <= R3Z_NUM_SHAPES) {
        out_tidx = focus - 1u;
    } else if (widx < 12ULL) {
        out_tidx = (uint32_t)(widx >> 1);
    } else {
        uint32_t w = (uint32_t)((widx >> 1) & 15ULL);
        if (w < 1u) out_tidx = 0u;
        else if (w < 4u) out_tidx = 1u;
        else if (w < 8u) out_tidx = 2u;
        else if (w < 10u) out_tidx = 3u;
        else if (w < 13u) out_tidx = 4u;
        else out_tidx = 5u;
    }
    out_seed_idx = choose_seed_for_epoch(widx, 0ULL, aux_flags);
}

DEV uint64_t validate_cfg_and_const(const uint8_t* const_buf, const R2DispatchConfig* cfg) {
    if (cfg == nullptr || cfg->abi_magic != R2_ABI_MAGIC) return R3Z_ERR_BAD_MAGIC;
    if (cfg->hunt_id != R3Z_HUNT_ID) return R3Z_ERR_BAD_HUNT_ID;
    if (cfg->arena_bytes < 16384ULL) return R3Z_ERR_BAD_ARENA;
    if (cfg->block_threads != 256u) return R3Z_ERR_BAD_BLOCK;
    if (const_buf == nullptr || cfg->const_bytes != R3Z_CONST_TOTAL_BYTES) return R3Z_ERR_BAD_CONST;
    const R3ZConstBuf* cb = reinterpret_cast<const R3ZConstBuf*>(const_buf);
    if (cb->hdr.magic != R3Z_CONST_MAGIC || cb->hdr.version != R3Z_CONST_VERSION ||
        cb->hdr.num_shapes != R3Z_NUM_SHAPES || cb->hdr.seeds_per_shape != R3Z_SEEDS_PER_SHAPE ||
        cb->hdr.max_rank != R3Z_MAX_RANK || cb->hdr.total_bytes != R3Z_CONST_TOTAL_BYTES ||
        cb->hdr.reserved[0] != (uint64_t)R3Z_NUM_MODES) {
        return R3Z_ERR_BAD_CONST;
    }
    return 0ULL;
}

DEV uint32_t claim_out_slots(uint64_t* counter, uint32_t count, uint32_t max_out) {
    uint64_t old = __atomic_load_n(counter, __ATOMIC_RELAXED);
    while (old + (uint64_t)count <= (uint64_t)max_out) {
        if (__atomic_compare_exchange_n(
                counter, &old, old + (uint64_t)count, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
            return (uint32_t)old;
        }
    }
    return 0xFFFFFFFFu;
}

DEV void emit_packed_chunks_lane0(
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    const R3ZShapeSpec* sp,
    uint64_t widx,
    uint32_t tidx,
    uint32_t mode,
    uint32_t rank,
    uint32_t seed_idx,
    uint32_t init_seed_rk,
    uint32_t walker_mode,
    uint32_t ep_step,
    uint32_t ep_id,
    uint32_t plus_done,
    uint32_t rec_flags,
    uint64_t sig_lo,
    uint64_t sig_hi,
    const uint64_t* src_u,
    const uint64_t* src_v,
    const uint64_t* src_w
) {
    if (out_records == nullptr || cfg->max_out_records == 0u || rank == 0u || rank > R3Z_MAX_RANK) return;
    uint32_t wr_z = sp->world_record_z;
    uint32_t beats_wr = (rank < wr_z) ? 1u : 0u;
    uint32_t n_chunks = ceil_div_7(rank);
    uint32_t rec_cap = (beats_wr != 0u) ? cfg->max_out_records
                     : ((cfg->max_out_records < R3Z_NON_WR_REC_CAP) ? cfg->max_out_records : R3Z_NON_WR_REC_CAP);
    uint32_t base_os = claim_out_slots(&stats->records_emitted, n_chunks, rec_cap);
    if (base_os == 0xFFFFFFFFu) return;

    uint64_t z_bonus = (mode == R3Z_MODE_Z) ? 1ULL : 0ULL;
    uint64_t score = (((uint64_t)beats_wr) << 40)
                   | (((uint64_t)(256u - rank)) << 16)
                   | (z_bonus << 12)
                   | ((uint64_t)tidx << 4)
                   | (uint64_t)(seed_idx & 7u);
    uint64_t shape_word = (uint64_t)sp->n
                        | ((uint64_t)sp->m << 8)
                        | ((uint64_t)sp->p << 16)
                        | ((uint64_t)init_seed_rk << 24)
                        | ((uint64_t)sp->schoolbook_rank << 32)
                        | ((uint64_t)walker_mode << 40)
                        | ((uint64_t)(plus_done & 0xFFFFu) << 48);

    #pragma clang loop unroll(disable)
    for (uint32_t c = 0u; c < n_chunks; c++) {
        R2CandidateRecord* r = &out_records[base_os + c];
        r->seed_u64         = cfg->seed_u64;
        r->batch_seq        = cfg->batch_seq;
        r->work_id          = widx;
        r->hunt_id          = R3Z_HUNT_ID;
        r->kind_id          = (mode == R3Z_MODE_Z) ? 1u : 2u;
        r->score_q16        = (int64_t)score;
        r->secondary_metric = ((int64_t)tidx << 40)
                            | ((int64_t)mode << 32)
                            | ((int64_t)wr_z << 16)
                            | (int64_t)rank;
        r->sig_lo           = sig_lo;
        r->sig_hi           = sig_hi;
        r->payload_u64[0]   = (uint64_t)tidx
                            | ((uint64_t)mode << 8)
                            | ((uint64_t)rank << 16)
                            | ((uint64_t)c << 24)
                            | ((uint64_t)n_chunks << 32)
                            | ((uint64_t)seed_idx << 40)
                            | ((uint64_t)wr_z << 48)
                            | ((uint64_t)(rec_flags & 0xFFu) << 56);
        r->payload_u64[1]   = (uint64_t)ep_step | ((uint64_t)ep_id << 32);

        uint32_t t0 = c * R3Z_TRIPLES_PER_CHUNK;
        #pragma clang loop unroll(disable)
        for (uint32_t g = 0u; g < R3Z_TRIPLES_PER_CHUNK; g++) {
            uint32_t k = t0 + g;
            r->payload_u64[2u + g * 3u + 0u] = (k < rank) ? src_u[k] : 0ULL;
            r->payload_u64[2u + g * 3u + 1u] = (k < rank) ? src_v[k] : 0ULL;
            r->payload_u64[2u + g * 3u + 2u] = (k < rank) ? src_w[k] : 0ULL;
        }
        r->payload_u64[23] = shape_word;
    }
}

DEV void reduce_block_warps(
    uint32_t warp_id,
    uint32_t lane,
    uint32_t* s_red,
    uint64_t w_evals,
    uint64_t w_hits,
    uint64_t w_xlo,
    uint64_t w_xhi,
    uint64_t w_ma,
    uint64_t w_mb,
    uint64_t w_err,
    R2BatchStats* stats
) {
    __builtin_amdgcn_s_barrier();
    if (lane == 0u) {
        s_red[0u * 8u + warp_id]  = (uint32_t)(w_evals & 0xFFFFFFFFULL);
        s_red[1u * 8u + warp_id]  = (uint32_t)(w_evals >> 32);
        s_red[2u * 8u + warp_id]  = (uint32_t)(w_hits & 0xFFFFFFFFULL);
        s_red[3u * 8u + warp_id]  = (uint32_t)(w_hits >> 32);
        s_red[4u * 8u + warp_id]  = (uint32_t)(w_xlo & 0xFFFFFFFFULL);
        s_red[5u * 8u + warp_id]  = (uint32_t)(w_xlo >> 32);
        s_red[6u * 8u + warp_id]  = (uint32_t)(w_xhi & 0xFFFFFFFFULL);
        s_red[7u * 8u + warp_id]  = (uint32_t)(w_xhi >> 32);
        s_red[8u * 8u + warp_id]  = (uint32_t)(w_ma & 0xFFFFFFFFULL);
        s_red[9u * 8u + warp_id]  = (uint32_t)(w_ma >> 32);
        s_red[10u * 8u + warp_id] = (uint32_t)(w_mb & 0xFFFFFFFFULL);
        s_red[11u * 8u + warp_id] = (uint32_t)(w_mb >> 32);
        s_red[12u * 8u + warp_id] = (uint32_t)(w_err & 0xFFFFFFFFULL);
        s_red[13u * 8u + warp_id] = (uint32_t)(w_err >> 32);
    }
    __builtin_amdgcn_s_barrier();

    if (warp_id == 0u && lane == 0u) {
        uint64_t sum_ev = 0ULL, sum_ht = 0ULL, xor_lo = 0ULL, xor_hi = 0ULL;
        uint64_t max_a = 0ULL, max_b = 0ULL, max_err = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t w = 0u; w < R3Z_WARPS_PER_WG; w++) {
            uint64_t ev = (uint64_t)s_red[0u * 8u + w]  | ((uint64_t)s_red[1u * 8u + w] << 32);
            uint64_t ht = (uint64_t)s_red[2u * 8u + w]  | ((uint64_t)s_red[3u * 8u + w] << 32);
            uint64_t xl = (uint64_t)s_red[4u * 8u + w]  | ((uint64_t)s_red[5u * 8u + w] << 32);
            uint64_t xh = (uint64_t)s_red[6u * 8u + w]  | ((uint64_t)s_red[7u * 8u + w] << 32);
            uint64_t ma = (uint64_t)s_red[8u * 8u + w]  | ((uint64_t)s_red[9u * 8u + w] << 32);
            uint64_t mb = (uint64_t)s_red[10u * 8u + w] | ((uint64_t)s_red[11u * 8u + w] << 32);
            uint64_t er = (uint64_t)s_red[12u * 8u + w] | ((uint64_t)s_red[13u * 8u + w] << 32);
            sum_ev += ev;
            sum_ht += ht;
            xor_lo ^= xl;
            xor_hi ^= xh;
            if (ma > max_a) max_a = ma;
            if (mb > max_b) max_b = mb;
            if (er > max_err) max_err = er;
        }
        if (sum_ev)  __atomic_fetch_add(&stats->evals_completed, sum_ev, __ATOMIC_RELAXED);
        if (sum_ht)  __atomic_fetch_add(&stats->hits_total, sum_ht, __ATOMIC_RELAXED);
        if (xor_lo)  __atomic_fetch_xor(&stats->digest_xor_lo, xor_lo, __ATOMIC_RELAXED);
        if (xor_hi)  __atomic_fetch_xor(&stats->digest_xor_hi, xor_hi, __ATOMIC_RELAXED);
        if (max_a)   __atomic_fetch_max(&stats->metric_a, max_a, __ATOMIC_RELAXED);
        if (max_b)   __atomic_fetch_max(&stats->metric_b, max_b, __ATOMIC_RELAXED);
        if (max_err) __atomic_fetch_max(&stats->error_code, max_err, __ATOMIC_RELAXED);
    }
}

// ============================================================================
// Kernel 1: r2_init_state — Fast Persistent 4 KiB Arena & Beam Header Init
// ============================================================================

KERNEL void r2_init_state(
    uint8_t* state_arena,
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats
) {
    SHARED uint32_t s_red[14u * 8u];

    uint32_t lid = __builtin_amdgcn_workitem_id_x();
    uint32_t wgid = __builtin_amdgcn_workgroup_id_x();
    uint64_t cfg_err = validate_cfg_and_const(const_buf, cfg);
    if (cfg_err != 0ULL) {
        if (wgid == 0u && lid == 0u) {
            __atomic_fetch_max(&stats->error_code, cfg_err, __ATOMIC_RELAXED);
        }
        return;
    }

    uint32_t warp_id = __builtin_amdgcn_readfirstlane(lid >> 5);
    uint32_t lane = lid & 31u;

    const R3ZConstBuf* cb = reinterpret_cast<const R3ZConstBuf*>(const_buf);
    R3ZArenaGlobalHeader* ghdr = reinterpret_cast<R3ZArenaGlobalHeader*>(state_arena);
    R3ZWalkerSlot* slots = reinterpret_cast<R3ZWalkerSlot*>(state_arena + 8192u);
    uint64_t num_walkers = (cfg->arena_bytes >> 12) - 2ULL;
    uint64_t gwarp = (uint64_t)wgid * (uint64_t)R3Z_WARPS_PER_WG + (uint64_t)warp_id;
    uint64_t total_warps = (uint64_t)cfg->grid_blocks * (uint64_t)R3Z_WARPS_PER_WG;

    if (wgid == 0u && lid == 0u) {
        uint32_t force_sb = ((cfg->aux_flags & 0x10ULL) != 0ULL) ? 1u : 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t sm = 0u; sm < R3Z_NUM_SM; sm++) {
            uint32_t tidx = sm >> 1;
            uint32_t init_r = force_sb ? cb->shapes[tidx].schoolbook_rank : cb->shapes[tidx].best_seed_rank;
            ghdr->best_even[sm] = init_r;
            ghdr->best_odd[sm]  = init_r;
            #pragma clang loop unroll(disable)
            for (uint32_t b = 0u; b < R3Z_BEAM_BUCKETS; b++) {
                ghdr->champ_even[sm * R3Z_BEAM_BUCKETS + b] = R3Z_NO_CHAMP_KEY;
                ghdr->champ_odd[sm * R3Z_BEAM_BUCKETS + b]  = R3Z_NO_CHAMP_KEY;
            }
        }
        ghdr->init_magic = R3Z_ARENA_INIT_MAGIC;
        ghdr->pad_align = 0u;
        ghdr->bank_seq[0] = 0ULL;
        ghdr->bank_seq[1] = 0ULL;
    }

    uint64_t w_evals = 0ULL;
    uint64_t w_xlo = 0ULL;
    uint64_t w_xhi = 0ULL;
    uint64_t w_err = 0ULL;

    if (lane == 0u) {
        #pragma clang loop unroll(disable)
        for (uint64_t w = gwarp; w < num_walkers; w += total_warps) {
            uint32_t tidx = 0u, mode = 0u, sidx = 0u;
            assign_slot_target(w, cfg->aux_flags, tidx, mode, sidx);
            uint32_t sm = (tidx << 1) | mode;
            const R3ZSeedScheme* sd = &cb->seeds[sm * R3Z_SEEDS_PER_SHAPE + sidx];
            uint32_t req_ok = (mode == R3Z_MODE_Z)
                ? (((sd->flags & 1u) != 0u && ((sd->flags >> 8) & 1u) == 0u) ? 1u : 0u)
                : (((sd->flags & 2u) != 0u && ((sd->flags >> 8) & 1u) == 1u) ? 1u : 0u);
            if (req_ok == 0u) {
                w_err = R3Z_ERR_BAD_CONST;
                break;
            }
            uint32_t srk = sd->seed_rank;
            uint64_t traj_seed = sg3_rng_seed(cfg->seed_u64, 0ULL, (uint64_t)sm, w);
            uint32_t wmode = (uint32_t)((traj_seed >> 40) & 0xFFULL);
            uint32_t ep_len = 2048u << ((wmode >> 6) & 3u);

            R3ZWalkerSlot* sl = &slots[w];
            sl->rng_state   = traj_seed;
            sl->best_sig_lo = sd->seed_sig_lo;
            sl->best_sig_hi = sd->seed_sig_hi;
            sl->meta0 = ((uint64_t)tidx)
                      | ((uint64_t)mode << 4)
                      | ((uint64_t)sidx << 5)
                      | ((uint64_t)srk << 8)
                      | ((uint64_t)srk << 16)
                      | ((uint64_t)0u << 24)
                      | ((uint64_t)srk << 32)
                      | ((uint64_t)srk << 40)
                      | ((uint64_t)wmode << 48)
                      | ((uint64_t)srk << 56);
            sl->meta1 = ((uint64_t)0u)
                      | ((uint64_t)ep_len << 16);
            sl->meta2 = 0ULL;
            sl->pad0  = 0ULL;
            sl->pad1  = 0ULL;

            w_evals += 1ULL;
            w_xlo ^= sd->seed_sig_lo ^ ((uint64_t)sm << 56);
            w_xhi ^= sm64_mix(traj_seed ^ w);
        }
    }

    reduce_block_warps(warp_id, lane, s_red, w_evals, 0ULL, w_xlo, w_xhi, 0ULL, 0ULL, w_err, stats);
}

// ============================================================================
// Kernel 2: r2_step_batch — Persistent Beam Wave32 Dual-Mode Z / F_3 Engine
// ============================================================================

KERNEL void r2_step_batch(
    uint8_t* state_arena,
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records
) {
    SHARED uint32_t s_lds[R3Z_WARPS_PER_WG * R3Z_WARP_LDS_STRIDE];

    uint32_t lid = __builtin_amdgcn_workitem_id_x();
    uint32_t wgid = __builtin_amdgcn_workgroup_id_x();
    uint64_t cfg_err = validate_cfg_and_const(const_buf, cfg);
    if (cfg_err != 0ULL) {
        if (wgid == 0u && lid == 0u) {
            __atomic_fetch_max(&stats->error_code, cfg_err, __ATOMIC_RELAXED);
        }
        return;
    }

    uint32_t warp_id = __builtin_amdgcn_readfirstlane(lid >> 5);
    uint32_t lane = lid & 31u;
    uint32_t wbase = warp_id * R3Z_WARP_LDS_STRIDE;
    uint32_t wm = wbase + R3Z_OFF_WM;

    const R3ZConstBuf* cb = reinterpret_cast<const R3ZConstBuf*>(const_buf);
    R3ZArenaGlobalHeader* ghdr = reinterpret_cast<R3ZArenaGlobalHeader*>(state_arena);
    R3ZWalkerSlot* slots = reinterpret_cast<R3ZWalkerSlot*>(state_arena + 8192u);
    uint64_t num_walkers = (cfg->arena_bytes >> 12) - 2ULL;
    uint64_t gwarp = (uint64_t)wgid * (uint64_t)R3Z_WARPS_PER_WG + (uint64_t)warp_id;

    uint64_t w_evals = 0ULL;
    uint64_t w_hits  = 0ULL;
    uint64_t w_xlo   = 0ULL;
    uint64_t w_xhi   = 0ULL;
    uint64_t w_ma    = 0ULL;
    uint64_t w_mb    = 0ULL;
    uint64_t w_err   = 0ULL;

    if (gwarp < num_walkers) {
        uint64_t widx = mod_u64((cfg->work_offset >> 5) + gwarp, num_walkers);
        R3ZWalkerSlot* sl = &slots[widx];

        uint64_t rng = sl->rng_state;
        uint64_t m0  = sl->meta0;
        uint64_t m1  = sl->meta1;
        uint64_t m2  = sl->meta2;

        uint32_t tidx        = __builtin_amdgcn_readfirstlane((uint32_t)(m0 & 15ULL));
        uint32_t mode        = __builtin_amdgcn_readfirstlane((uint32_t)((m0 >> 4) & 1ULL));
        uint32_t r           = __builtin_amdgcn_readfirstlane((uint32_t)((m0 >> 8) & 255ULL));
        uint32_t best_rank   = __builtin_amdgcn_readfirstlane((uint32_t)((m0 >> 16) & 255ULL));
        uint32_t walker_mode = __builtin_amdgcn_readfirstlane((uint32_t)((m0 >> 48) & 255ULL));
        uint32_t ep_step     = __builtin_amdgcn_readfirstlane((uint32_t)(m1 & 65535ULL));
        uint32_t stagnation  = __builtin_amdgcn_readfirstlane((uint32_t)((m1 >> 32) & 65535ULL));

        if (tidx >= R3Z_NUM_SHAPES || r == 0u || r > R3Z_MAX_RANK) {
            w_err = R3Z_ERR_INVARIANT;
        } else {
            if (lane == 0u) {
                uint32_t sm = (tidx << 1) | mode;
                uint32_t my_b = (uint32_t)((widx >> 5) & (uint64_t)(R3Z_BEAM_BUCKETS - 1u));
                uint64_t stamp = cfg->batch_seq + 1ULL;
                uint64_t s0 = __atomic_load_n(&ghdr->bank_seq[0], __ATOMIC_RELAXED);
                uint64_t s1 = __atomic_load_n(&ghdr->bank_seq[1], __ATOMIC_RELAXED);
                uint32_t wr_bank = (s0 == stamp) ? 0u : ((s1 == stamp) ? 1u : ((s1 > s0) ? 0u : 1u));
                uint32_t rd_bank = 1u - wr_bank;
                uint32_t* rd_best = (rd_bank == 0u) ? ghdr->best_even : ghdr->best_odd;
                uint32_t* wr_best = (wr_bank == 0u) ? ghdr->best_even : ghdr->best_odd;
                uint64_t* rd_ch   = (rd_bank == 0u) ? ghdr->champ_even : ghdr->champ_odd;
                uint64_t* wr_ch   = (wr_bank == 0u) ? ghdr->champ_even : ghdr->champ_odd;
                s_lds[wm + 59u] = wr_bank;

                uint32_t prev_gb = rd_best[sm];
                __atomic_fetch_min(&wr_best[sm], prev_gb, __ATOMIC_RELAXED);

                uint64_t my_ckey = rd_ch[sm * R3Z_BEAM_BUCKETS + my_b];
                if (my_ckey != R3Z_NO_CHAMP_KEY) {
                    __atomic_fetch_min(&wr_ch[sm * R3Z_BEAM_BUCKETS + my_b], my_ckey, __ATOMIC_RELAXED);
                }
                uint32_t is_pinned = (my_ckey != R3Z_NO_CHAMP_KEY && (my_ckey & 0xFFFFFFFFFFULL) == widx) ? 1u : 0u;

                uint32_t min_c_rk = 255u;
                #pragma clang loop unroll(disable)
                for (uint32_t b = 0u; b < R3Z_BEAM_BUCKETS; b++) {
                    uint64_t ck = rd_ch[sm * R3Z_BEAM_BUCKETS + b];
                    if (ck != R3Z_NO_CHAMP_KEY) {
                        uint32_t cr = (uint32_t)(ck >> 40);
                        if (cr < min_c_rk) min_c_rk = cr;
                    }
                }
                uint64_t picked_ck = R3Z_NO_CHAMP_KEY;
                if (min_c_rk < 255u) {
                    uint32_t start_b = (uint32_t)((widx ^ cfg->batch_seq) & (uint64_t)(R3Z_BEAM_BUCKETS - 1u));
                    #pragma clang loop unroll(disable)
                    for (uint32_t k = 0u; k < R3Z_BEAM_BUCKETS; k++) {
                        uint32_t b = (start_b + k) & (R3Z_BEAM_BUCKETS - 1u);
                        uint64_t ck = rd_ch[sm * R3Z_BEAM_BUCKETS + b];
                        if (ck != R3Z_NO_CHAMP_KEY && (uint32_t)(ck >> 40) <= min_c_rk + 1u) {
                            picked_ck = ck;
                            break;
                        }
                    }
                }

                uint32_t rd_c_rk  = (picked_ck != R3Z_NO_CHAMP_KEY) ? (uint32_t)(picked_ck >> 40) : 255u;
                uint64_t rd_c_idx = (picked_ck != R3Z_NO_CHAMP_KEY) ? (picked_ck & 0xFFFFFFFFFFULL) : R3Z_NO_CHAMP_KEY;

                const R3ZShapeSpec* sp = &cb->shapes[tidx];
                uint64_t bsl = sl->best_sig_lo;
                uint64_t bsh = sl->best_sig_hi;

                s_lds[wm + 12u] = tidx;
                s_lds[wm + 13u] = mode;
                s_lds[wm + 14u] = (uint32_t)((m0 >> 5) & 7ULL);
                s_lds[wm + 15u] = (uint32_t)((m0 >> 56) & 255ULL);
                s_lds[wm + 16u] = (uint32_t)((m1 >> 48) & 65535ULL);
                s_lds[wm + 17u] = (uint32_t)((m1 >> 16) & 65535ULL);
                s_lds[wm + 18u] = (uint32_t)((m2 >> 48) & 65535ULL);
                s_lds[wm + 19u] = (uint32_t)((m2 >> 32) & 65535ULL);
                s_lds[wm + 20u] = (uint32_t)((m0 >> 32) & 255ULL);
                s_lds[wm + 21u] = (uint32_t)((m0 >> 40) & 255ULL);
                s_lds[wm + 22u] = (uint32_t)((m0 >> 24) & 255ULL);
                s_lds[wm + 23u] = is_pinned;
                s_lds[wm + 24u] = rd_c_rk;
                s_lds[wm + 25u] = (uint32_t)rd_c_idx;
                s_lds[wm + 26u] = (uint32_t)(rd_c_idx >> 32);
                s_lds[wm + 27u] = prev_gb;
                s_lds[wm + 28u] = sp->world_record_z;
                s_lds[wm + 29u] = sp->best_seed_rank;
                s_lds[wm + 30u] = sp->schoolbook_rank;
                s_lds[wm + 31u] = sp->plus_max_rank;
                s_lds[wm + 32u] = sp->n;
                s_lds[wm + 33u] = sp->m;
                s_lds[wm + 34u] = sp->p;
                s_lds[wm + 35u] = (uint32_t)widx;
                s_lds[wm + 36u] = (uint32_t)(widx >> 32);
                s_lds[wm + 37u] = (uint32_t)(m2 & 0xFFFFFFFFULL);
                s_lds[wm + 38u] = (uint32_t)bsl; s_lds[wm + 39u] = (uint32_t)(bsl >> 32);
                s_lds[wm + 40u] = (uint32_t)bsh; s_lds[wm + 41u] = (uint32_t)(bsh >> 32);
                s_lds[wm + 42u] = 0u;
                s_lds[wm + 43u] = 255u;
                s_lds[wm + 52u] = 0u;
                s_lds[wm + 53u] = 0u;
                s_lds[wm + 54u] = (num_walkers <= 128ULL) ? 1u : 0u;
                s_lds[wm + 55u] = ((widx & 15ULL) == (cfg->batch_seq & 15ULL)) ? 1u : 0u;
                s_lds[wm + 56u] = ((widx & 63ULL) == (cfg->batch_seq & 63ULL)) ? 1u : 0u;
                s_lds[wm + 57u] = 0u; s_lds[wm + 58u] = 0u;
                s_lds[wm + 60u] = 0u;
                uint64_t p0_in = sl->pad0;
                s_lds[wm + 61u] = (uint32_t)(p0_in & 255ULL);
                s_lds[wm + 62u] = (uint32_t)((p0_in >> 8) & 255ULL);
                s_lds[wm + 63u] = (uint32_t)((p0_in >> 16) & 65535ULL);
            }
            wave_lds_fence();

            uint32_t rd_c_rk = s_lds[wm + 24u];
            uint32_t is_pinned = s_lds[wm + 23u];
            uint32_t want_clone = 0u;
            if (rd_c_rk < 255u) {
                uint32_t clone_gate = (((widx ^ cfg->batch_seq) & 3ULL) != 0ULL) ? 1u : 0u;
                uint32_t deferred_clone = (ep_step == 0u && s_lds[wm + 14u] == 4u) ? 1u : 0u;
                if (deferred_clone != 0u || (clone_gate != 0u && (rd_c_rk < best_rank || (ep_step == 0u && rd_c_rk <= best_rank)))) {
                    want_clone = 1u;
                }
            }

            if (want_clone != 0u) {
                uint64_t cidx = (uint64_t)s_lds[wm + 25u] | ((uint64_t)s_lds[wm + 26u] << 32);
                const R3ZWalkerSlot* csl = &slots[cidx];
                r = rd_c_rk;
                best_rank = rd_c_rk;
                ep_step = 0u;
                stagnation = 0u;
                load_packed_to_lds(s_lds, wbase, csl->best_U, csl->best_V, csl->best_W, r, lane);
                if (lane == 0u) {
                    s_lds[wm + 14u] = 4u;
                    s_lds[wm + 16u] = 0u;
                    s_lds[wm + 18u] = 0u;
                    s_lds[wm + 19u] = 0u;
                    s_lds[wm + 21u] = rd_c_rk;
                    s_lds[wm + 61u] = 0u;
                    s_lds[wm + 62u] = 0u;
                    if (rd_c_rk < s_lds[wm + 20u]) s_lds[wm + 20u] = rd_c_rk;
                    uint32_t need_champ_emit = (rd_c_rk < s_lds[wm + 27u] && is_pinned == 0u) ? 1u : 0u;
                    s_lds[wm + 53u] = need_champ_emit;
                    if (need_champ_emit != 0u) {
                        uint64_t slo = 0ULL, shi = 0ULL;
                        uint32_t pop = compute_scheme_digest_lane0(s_lds, wbase, r, mode, slo, shi);
                        s_lds[wm + 63u] = pop;
                        s_lds[wm + 22u] = r;
                        s_lds[wm + 52u] = 1u;
                        s_lds[wm + 42u] = 1u;
                        s_lds[wm + 43u] = r;
                        s_lds[wm + 44u] = 4u;
                        s_lds[wm + 45u] = 0u;
                        s_lds[wm + 46u] = s_lds[wm + 37u];
                        s_lds[wm + 47u] = walker_mode;
                        s_lds[wm + 48u] = (uint32_t)slo; s_lds[wm + 49u] = (uint32_t)(slo >> 32);
                        s_lds[wm + 50u] = (uint32_t)shi; s_lds[wm + 51u] = (uint32_t)(shi >> 32);
                        s_lds[wm + 60u] = (r < s_lds[wm + 28u] ? 1u : 0u) | (r == s_lds[wm + 28u] ? 4u : 0u) | 8u;
                    }
                }
                wave_lds_fence();
                if (s_lds[wm + 53u] != 0u && is_pinned == 0u) {
                    store_lds_to_packed(sl->best_U, sl->best_V, sl->best_W, s_lds, wbase, r, lane);
                }
            } else if (ep_step == 0u) {
                uint32_t sidx = ((cfg->aux_flags & 0x10ULL) != 0ULL) ? 3u : (s_lds[wm + 14u] & 3u);
                uint32_t sm_ld = (tidx << 1) | mode;
                const R3ZSeedScheme* sd = &cb->seeds[sm_ld * R3Z_SEEDS_PER_SHAPE + sidx];
                r = sd->seed_rank;
                best_rank = r;
                if (lane == 0u) {
                    s_lds[wm + 14u] = sidx;
                    s_lds[wm + 61u] = 0u;
                    s_lds[wm + 62u] = 0u;
                }
                load_packed_to_lds(s_lds, wbase, sd->U, sd->V, sd->W, r, lane);
                if (cfg->batch_seq <= 1ULL && cfg->work_offset == 0ULL && widx < 12ULL && is_pinned == 0u) {
                    store_lds_to_packed(sl->best_U, sl->best_V, sl->best_W, s_lds, wbase, r, lane);
                    if (lane == 0u) {
                        uint64_t slo = 0ULL, shi = 0ULL;
                        uint32_t pop = compute_scheme_digest_lane0(s_lds, wbase, r, mode, slo, shi);
                        s_lds[wm + 63u] = pop;
                        s_lds[wm + 22u] = r;
                        s_lds[wm + 52u] = 1u;
                        s_lds[wm + 42u] = 1u;
                        s_lds[wm + 43u] = r;
                        s_lds[wm + 44u] = sidx;
                        s_lds[wm + 45u] = 0u;
                        s_lds[wm + 46u] = s_lds[wm + 37u];
                        s_lds[wm + 47u] = walker_mode;
                        s_lds[wm + 48u] = (uint32_t)slo; s_lds[wm + 49u] = (uint32_t)(slo >> 32);
                        s_lds[wm + 50u] = (uint32_t)shi; s_lds[wm + 51u] = (uint32_t)(shi >> 32);
                        s_lds[wm + 60u] = 2u | ((r == s_lds[wm + 28u]) ? 4u : 0u);
                        uint64_t hh = ((uint64_t)s_lds[wm + 57u] | ((uint64_t)s_lds[wm + 58u] << 32)) + 1ULL;
                        s_lds[wm + 57u] = (uint32_t)hh; s_lds[wm + 58u] = (uint32_t)(hh >> 32);
                    }
                    wave_lds_fence();
                }
            } else {
                load_packed_to_lds(s_lds, wbase, sl->U, sl->V, sl->W, r, lane);
            }

            uint32_t steps_this_batch = cfg->inner_iters * R3Z_STEPS_PER_ITER;
            if (steps_this_batch == 0u) steps_this_batch = 1u;

            #pragma clang loop unroll(disable)
            for (uint32_t s_it = 0u; s_it < steps_this_batch; s_it++) {
                if (r == 0u || r > R3Z_MAX_RANK) {
                    w_err = R3Z_ERR_INVARIANT;
                    break;
                }

                if (lane == 0u) {
                    s_lds[wm + 9u]  = 0xFFFFFFFFu;
                    s_lds[wm + 10u] = 0xFFFFFFFFu;
                    s_lds[wm + 11u] = 0xFFFFFFFFu;
                }
                wave_lds_fence();

                uint32_t prev_rank = r;
                uint32_t smode = ((walker_mode >> 1) & 1u) | (((walker_mode >> 5) & 1u) << 1);
                uint32_t max_slack = (smode == 0u) ? 2u : ((smode == 1u) ? 3u : 4u); // {2, 3, 4} -> supports +2/+3 tunneling!
                uint32_t p_plus = 48u << (((walker_mode >> 3) & 3u) << 1); // {48, 192, 768, 3072}
                uint32_t slack_lim = best_rank + max_slack;
                if (slack_lim > s_lds[wm + 31u]) slack_lim = s_lds[wm + 31u];
                if (slack_lim > R3Z_MAX_RANK - 1u) slack_lim = R3Z_MAX_RANK - 1u;

                if (stagnation >= 48u && ((ep_step + 1u) & 127u) == 0u) {
                    // ---- Path A: Periodic Exact Cyclic-Shift / Signed SL(n,Z) & GL(n,F_3) Shear + Swap ----
                    uint64_t d0 = sm64_next(rng);
                    uint32_t dn = s_lds[wm + 32u], dm = s_lds[wm + 33u], dp = s_lds[wm + 34u];
                    if (dn == dm && dm == dp && ((d0 >> 44) & 1ULL) == 0ULL) {
                        warp_cyclic_shift_sq(s_lds, wbase, mode, r, dn, lane);
                    } else {
                        warp_gl_shear(s_lds, wbase, mode, r, dn, dm, dp, lane, d0);
                    }
                } else if (r >= slack_lim && stagnation >= (p_plus << 2)) {
                    // ---- Path B: Pullback to Cross-Walker Beam / Best Snapshot after Stalled Tunnel ----
                    uint32_t cur_rd_rk = s_lds[wm + 24u];
                    uint32_t cur_bst_rk = s_lds[wm + 22u];
                    if (cur_rd_rk < 255u && cur_rd_rk <= best_rank) {
                        uint64_t cidx = (uint64_t)s_lds[wm + 25u] | ((uint64_t)s_lds[wm + 26u] << 32);
                        const R3ZWalkerSlot* csl = &slots[cidx];
                        r = cur_rd_rk;
                        best_rank = cur_rd_rk;
                        load_packed_to_lds(s_lds, wbase, csl->best_U, csl->best_V, csl->best_W, r, lane);
                    } else if (cur_bst_rk > 0u && cur_bst_rk <= best_rank) {
                        uint64_t widx_p = (uint64_t)s_lds[wm + 35u] | ((uint64_t)s_lds[wm + 36u] << 32);
                        const R3ZWalkerSlot* sl_p = &slots[widx_p];
                        r = cur_bst_rk;
                        best_rank = cur_bst_rk;
                        load_packed_to_lds(s_lds, wbase, sl_p->best_U, sl_p->best_V, sl_p->best_W, r, lane);
                    } else if (cur_rd_rk < 255u) {
                        uint64_t cidx = (uint64_t)s_lds[wm + 25u] | ((uint64_t)s_lds[wm + 26u] << 32);
                        const R3ZWalkerSlot* csl = &slots[cidx];
                        r = cur_rd_rk;
                        if (cur_rd_rk < best_rank) best_rank = cur_rd_rk;
                        load_packed_to_lds(s_lds, wbase, csl->best_U, csl->best_V, csl->best_W, r, lane);
                    } else {
                        uint32_t sidx_p = ((cfg->aux_flags & 0x10ULL) != 0ULL) ? 3u : (s_lds[wm + 14u] & 3u);
                        uint32_t sm_p = (tidx << 1) | mode;
                        const R3ZSeedScheme* sd_p = &cb->seeds[sm_p * R3Z_SEEDS_PER_SHAPE + sidx_p];
                        r = sd_p->seed_rank;
                        if (r < best_rank) best_rank = r;
                        load_packed_to_lds(s_lds, wbase, sd_p->U, sd_p->V, sd_p->W, r, lane);
                    }
                    if (lane == 0u) {
                        s_lds[wm + 61u] = 0u;
                        s_lds[wm + 62u] = 0u;
                    }
                    wave_lds_fence();
                    stagnation = 0u;
                } else if (stagnation >= p_plus && r >= 2u && r < slack_lim) {
                    // ---- Path C: +1, +2 AND +3 Chained `plus`/split Tunneling + Mixing Cooldown ----
                    uint32_t n_jumps = 1u;
                    if (r == best_rank) {
                        if (smode == 3u && (r + 3u) <= slack_lim) n_jumps = 3u;
                        else if (smode >= 1u && (r + 2u) <= slack_lim) n_jumps = 2u;
                    } else if (smode == 3u && (r + 2u) <= slack_lim) {
                        n_jumps = 2u;
                    }
                    #pragma clang loop unroll(disable)
                    for (uint32_t jp = 0u; jp < n_jumps; jp++) {
                        if (r < 2u || r >= slack_lim || r >= R3Z_MAX_RANK) break;
                        if (lane == 0u) {
                            s_lds[wm + 9u]  = 0xFFFFFFFFu;
                            s_lds[wm + 10u] = 0xFFFFFFFFu;
                            s_lds[wm + 11u] = 0xFFFFFFFFu;
                        }
                        wave_lds_fence();
                        uint64_t d0 = sm64_next(rng);
                        uint64_t d1 = sm64_next(rng);
                        uint32_t pm = warp_plus_or_split_step(s_lds, wbase, mode, walker_mode, r, slack_lim, lane, d0, d1);
                        if (pm != 0u) warp_drain_reduce_queue(s_lds, wbase, mode, r, lane);
                    }
                    if (lane == 0u) {
                        s_lds[wm + 61u] = 8u + ((walker_mode & 3u) << 4); // Mixing cooldown {8, 24, 40, 56}
                        s_lds[wm + 62u] = 1u; // Mark tunneled for sideways equal-rank basin capture
                    }
                    wave_lds_fence();
                    stagnation = 0u;
                } else {
                    // ---- Path D: Wave32 8-Probe Flip + Cooldown-Gated 1-Step Lookahead + Merge ----
                    uint64_t d0 = sm64_next(rng);
                    uint64_t d1 = sm64_next(rng);
                    uint32_t moved = warp_flip_step(s_lds, wbase, mode, walker_mode, r, best_rank, lane, d0, d1);
                    if (moved != 0u) {
                        warp_drain_reduce_queue(s_lds, wbase, mode, r, lane);
                    } else {
                        // Degree-0 / rigid basin (e.g. Laderman-23 / Strassen-49): fast-forward to trigger +1/+2 plus!
                        if (stagnation + 16u < 65535u) stagnation += 16u;
                    }
                }

                ep_step += 1u;
                w_evals += 1ULL;

                if (r < prev_rank) {
                    stagnation = 0u;
                } else if (stagnation < 65535u) {
                    stagnation += 1u;
                }

                if (r < best_rank) {
                    best_rank = r;
                    stagnation = 0u;
                    uint32_t cur_stored = s_lds[wm + 22u];
                    uint32_t should_save = (is_pinned == 0u && (cur_stored == 0u || r < cur_stored)) ? 1u : 0u;

                    if (lane == 0u) {
                        uint64_t slo = 0ULL, shi = 0ULL;
                        uint32_t pop = compute_scheme_digest_lane0(s_lds, wbase, r, mode, slo, shi);
                        s_lds[wm + 61u] = 0u;
                        s_lds[wm + 62u] = 0u;
                        s_lds[wm + 63u] = pop;
                        s_lds[wm + 16u] = ep_step;
                        s_lds[wm + 38u] = (uint32_t)slo; s_lds[wm + 39u] = (uint32_t)(slo >> 32);
                        s_lds[wm + 40u] = (uint32_t)shi; s_lds[wm + 41u] = (uint32_t)(shi >> 32);
                        if (r < s_lds[wm + 20u]) s_lds[wm + 20u] = r;

                        uint32_t wr_z = s_lds[wm + 28u];
                        uint32_t pgb  = s_lds[wm + 27u];
                        uint64_t hh = ((uint64_t)s_lds[wm + 57u] | ((uint64_t)s_lds[wm + 58u] << 32)) + 1ULL;
                        s_lds[wm + 57u] = (uint32_t)hh; s_lds[wm + 58u] = (uint32_t)(hh >> 32);

                        // 100% capture of EVERY rank drop strictly below global best (or WR!)
                        uint32_t should_emit = 0u;
                        if (is_pinned == 0u && r < s_lds[wm + 21u]) {
                            if (r < wr_z) {
                                should_emit = 1u;
                            } else if (r == wr_z) {
                                if (pgb > wr_z || s_lds[wm + 54u] != 0u || (slo & 1023ULL) == 0ULL) should_emit = 1u;
                            } else if (r < pgb) {
                                should_emit = 1u;
                            }
                        }

                        if (should_emit != 0u) {
                            s_lds[wm + 21u] = r;
                            if (r < s_lds[wm + 43u]) {
                                s_lds[wm + 42u] = 1u;
                                s_lds[wm + 43u] = r;
                                s_lds[wm + 44u] = s_lds[wm + 14u];
                                s_lds[wm + 45u] = ep_step;
                                s_lds[wm + 46u] = s_lds[wm + 37u];
                                s_lds[wm + 47u] = walker_mode;
                                s_lds[wm + 48u] = (uint32_t)slo; s_lds[wm + 49u] = (uint32_t)(slo >> 32);
                                s_lds[wm + 50u] = (uint32_t)shi; s_lds[wm + 51u] = (uint32_t)(shi >> 32);
                                s_lds[wm + 60u] = (r < wr_z ? 1u : 0u) | (r == wr_z ? 4u : 0u);
                                should_save = 1u;
                            }
                        }
                        s_lds[wm + 53u] = should_save;
                        if (should_save != 0u) {
                            s_lds[wm + 22u] = r;
                            s_lds[wm + 52u] = 1u;
                        }
                    }
                    wave_lds_fence();

                    if (s_lds[wm + 53u] != 0u && is_pinned == 0u) {
                        uint64_t widx_s = (uint64_t)s_lds[wm + 35u] | ((uint64_t)s_lds[wm + 36u] << 32);
                        R3ZWalkerSlot* sl_s = &slots[widx_s];
                        store_lds_to_packed(sl_s->best_U, sl_s->best_V, sl_s->best_W, s_lds, wbase, r, lane);
                    }
                } else if (r == best_rank && s_lds[wm + 62u] != 0u) {
                    // ---- Sideways Equal-Rank Basin Capture after Returning from +1/+2 Tunnel ----
                    if (lane == 0u) {
                        s_lds[wm + 62u] = 0u;
                        uint32_t save_side = 0u;
                        uint32_t cur_stored = s_lds[wm + 22u];
                        if (is_pinned == 0u && (cur_stored == 0u || r <= cur_stored)) {
                            uint64_t slo = 0ULL, shi = 0ULL;
                            uint32_t pop = compute_scheme_digest_lane0(s_lds, wbase, r, mode, slo, shi);
                            uint32_t old_pop = s_lds[wm + 63u];
                            uint64_t old_slo = (uint64_t)s_lds[wm + 38u] | ((uint64_t)s_lds[wm + 39u] << 32);
                            if (old_pop == 0u || pop < old_pop || (pop <= old_pop + 48u && slo != old_slo)) {
                                s_lds[wm + 63u] = pop;
                                s_lds[wm + 38u] = (uint32_t)slo; s_lds[wm + 39u] = (uint32_t)(slo >> 32);
                                s_lds[wm + 40u] = (uint32_t)shi; s_lds[wm + 41u] = (uint32_t)(shi >> 32);
                                s_lds[wm + 22u] = r;
                                s_lds[wm + 52u] = 1u;
                                if (s_lds[wm + 42u] != 0u && s_lds[wm + 43u] == r) {
                                    s_lds[wm + 45u] = ep_step;
                                    s_lds[wm + 48u] = (uint32_t)slo; s_lds[wm + 49u] = (uint32_t)(slo >> 32);
                                    s_lds[wm + 50u] = (uint32_t)shi; s_lds[wm + 51u] = (uint32_t)(shi >> 32);
                                }
                                save_side = 1u;
                            }
                        }
                        s_lds[wm + 53u] = save_side;
                    }
                    wave_lds_fence();
                    if (s_lds[wm + 53u] != 0u && is_pinned == 0u) {
                        uint64_t widx_s = (uint64_t)s_lds[wm + 35u] | ((uint64_t)s_lds[wm + 36u] << 32);
                        R3ZWalkerSlot* sl_s = &slots[widx_s];
                        store_lds_to_packed(sl_s->best_U, sl_s->best_V, sl_s->best_W, s_lds, wbase, r, lane);
                    }
                }

                if (ep_step >= s_lds[wm + 17u]) {
                    uint32_t next_ep = s_lds[wm + 37u] + 1u;
                    uint64_t widx_s = (uint64_t)s_lds[wm + 35u] | ((uint64_t)s_lds[wm + 36u] << 32);
                    uint32_t sm = (tidx << 1) | mode;
                    uint64_t next_ts = sm64_mix(
                        cfg->seed_u64
                        ^ sm64_mix((uint64_t)next_ep ^ ((uint64_t)sm << 56))
                        ^ sm64_mix(widx_s ^ 0x52335A3252455354ULL)
                    );
                    rng = next_ts;
                    walker_mode = (uint32_t)((next_ts >> 40) & 0xFFULL);
                    uint32_t next_ep_len = 2048u << ((walker_mode >> 6) & 3u);
                    uint32_t use_champ = (s_lds[wm + 24u] < 255u && (((widx_s ^ (uint64_t)next_ep) & 7ULL) != 0ULL)) ? 1u : 0u;

                    if (use_champ != 0u) {
                        uint32_t crk = s_lds[wm + 24u];
                        uint64_t cidx = (uint64_t)s_lds[wm + 25u] | ((uint64_t)s_lds[wm + 26u] << 32);
                        const R3ZWalkerSlot* csl = &slots[cidx];
                        r = crk;
                        best_rank = crk;
                        ep_step = 0u;
                        stagnation = 0u;
                        if (lane == 0u) {
                            s_lds[wm + 14u] = 4u;
                            s_lds[wm + 16u] = 0u;
                            s_lds[wm + 17u] = next_ep_len;
                            s_lds[wm + 18u] = 0u;
                            s_lds[wm + 19u] = 0u;
                            s_lds[wm + 21u] = crk;
                            s_lds[wm + 37u] = next_ep;
                            s_lds[wm + 61u] = 0u;
                            s_lds[wm + 62u] = 0u;
                        }
                        wave_lds_fence();
                        if (s_it + 1u < steps_this_batch) {
                            load_packed_to_lds(s_lds, wbase, csl->best_U, csl->best_V, csl->best_W, r, lane);
                        }
                    } else {
                        uint32_t next_sidx = choose_seed_for_epoch(widx_s, (uint64_t)next_ep, cfg->aux_flags);
                        const R3ZSeedScheme* nsd = &cb->seeds[sm * R3Z_SEEDS_PER_SHAPE + next_sidx];
                        r = nsd->seed_rank;
                        best_rank = r;
                        ep_step = 0u;
                        stagnation = 0u;
                        if (lane == 0u) {
                            s_lds[wm + 14u] = next_sidx;
                            s_lds[wm + 15u] = r;
                            s_lds[wm + 16u] = 0u;
                            s_lds[wm + 17u] = next_ep_len;
                            s_lds[wm + 18u] = 0u;
                            s_lds[wm + 19u] = 0u;
                            s_lds[wm + 21u] = r;
                            s_lds[wm + 37u] = next_ep;
                            s_lds[wm + 61u] = 0u;
                            s_lds[wm + 62u] = 0u;
                            s_lds[wm + 38u] = (uint32_t)nsd->seed_sig_lo; s_lds[wm + 39u] = (uint32_t)(nsd->seed_sig_lo >> 32);
                            s_lds[wm + 40u] = (uint32_t)nsd->seed_sig_hi; s_lds[wm + 41u] = (uint32_t)(nsd->seed_sig_hi >> 32);
                        }
                        wave_lds_fence();
                        if (s_it + 1u < steps_this_batch) {
                            load_packed_to_lds(s_lds, wbase, nsd->U, nsd->V, nsd->W, r, lane);
                        }
                    }
                }
            }

            uint64_t widx_out = (uint64_t)s_lds[wm + 35u] | ((uint64_t)s_lds[wm + 36u] << 32);
            R3ZWalkerSlot* sl_out = &slots[widx_out];
            if (ep_step > 0u) {
                store_lds_to_packed(sl_out->U, sl_out->V, sl_out->W, s_lds, wbase, r, lane);
            }

            if (lane == 0u) {
                uint64_t bsl = (uint64_t)s_lds[wm + 38u] | ((uint64_t)s_lds[wm + 39u] << 32);
                uint64_t bsh = (uint64_t)s_lds[wm + 40u] | ((uint64_t)s_lds[wm + 41u] << 32);
                w_hits = (uint64_t)s_lds[wm + 57u] | ((uint64_t)s_lds[wm + 58u] << 32);

                sl_out->rng_state   = rng;
                sl_out->best_sig_lo = bsl;
                sl_out->best_sig_hi = bsh;
                sl_out->meta0 = ((uint64_t)tidx)
                              | ((uint64_t)mode << 4)
                              | ((uint64_t)(s_lds[wm + 14u] & 7u) << 5)
                              | ((uint64_t)(r & 255u) << 8)
                              | ((uint64_t)(best_rank & 255u) << 16)
                              | ((uint64_t)(s_lds[wm + 22u] & 255u) << 24)
                              | ((uint64_t)(s_lds[wm + 20u] & 255u) << 32)
                              | ((uint64_t)(s_lds[wm + 21u] & 255u) << 40)
                              | ((uint64_t)(walker_mode & 255u) << 48)
                              | ((uint64_t)(s_lds[wm + 15u] & 255u) << 56);
                sl_out->meta1 = ((uint64_t)(ep_step & 65535u))
                              | ((uint64_t)(s_lds[wm + 17u] & 65535u) << 16)
                              | ((uint64_t)(stagnation & 65535u) << 32)
                              | ((uint64_t)(s_lds[wm + 16u] & 65535u) << 48);
                sl_out->meta2 = ((uint64_t)s_lds[wm + 37u])
                              | ((uint64_t)(s_lds[wm + 19u] & 65535u) << 32)
                              | ((uint64_t)(s_lds[wm + 18u] & 65535u) << 48);
                sl_out->pad0  = ((uint64_t)(s_lds[wm + 61u] & 255u))
                              | ((uint64_t)(s_lds[wm + 62u] & 255u) << 8)
                              | ((uint64_t)(s_lds[wm + 63u] & 65535u) << 16);

                uint32_t sm = (tidx << 1) | mode;
                uint32_t wr_bank = s_lds[wm + 59u];
                uint32_t* wr_best = (wr_bank == 0u) ? ghdr->best_even : ghdr->best_odd;
                uint64_t* wr_ch   = (wr_bank == 0u) ? ghdr->champ_even : ghdr->champ_odd;
                if (gwarp == 0ULL) {
                    __atomic_store_n(&ghdr->bank_seq[wr_bank], cfg->batch_seq + 1ULL, __ATOMIC_RELAXED);
                }

                uint32_t stored_rk = s_lds[wm + 22u];
                if (stored_rk > 0u && stored_rk <= R3Z_MAX_RANK && s_lds[wm + 52u] != 0u) {
                    uint32_t my_b_out = (uint32_t)((widx_out >> 5) & (uint64_t)(R3Z_BEAM_BUCKETS - 1u));
                    uint64_t new_ckey = (((uint64_t)stored_rk) << 40) | (widx_out & 0xFFFFFFFFFFULL);
                    __atomic_fetch_min(&wr_ch[sm * R3Z_BEAM_BUCKETS + my_b_out], new_ckey, __ATOMIC_RELAXED);
                    __atomic_fetch_min(&wr_best[sm], stored_rk, __ATOMIC_RELAXED);
                }

                uint32_t emit_flag = s_lds[wm + 42u];
                uint32_t emit_best_rk = s_lds[wm + 43u];
                const R3ZShapeSpec* sp = &cb->shapes[tidx];
                if (emit_flag != 0u) {
                    __atomic_fetch_min(&wr_best[sm], emit_best_rk, __ATOMIC_RELAXED);
                }
                if (emit_flag != 0u && w_err == 0ULL && stored_rk == emit_best_rk
                    && emit_best_rk >= 1u && emit_best_rk <= R3Z_MAX_RANK) {
                    uint64_t e_slo = (uint64_t)s_lds[wm + 48u] | ((uint64_t)s_lds[wm + 49u] << 32);
                    uint64_t e_shi = (uint64_t)s_lds[wm + 50u] | ((uint64_t)s_lds[wm + 51u] << 32);
                    emit_packed_chunks_lane0(
                        cfg, stats, out_records, sp,
                        widx_out, tidx, mode, emit_best_rk, s_lds[wm + 44u], s_lds[wm + 15u], s_lds[wm + 47u],
                        s_lds[wm + 45u], s_lds[wm + 46u], s_lds[wm + 19u], s_lds[wm + 60u], e_slo, e_shi,
                        sl_out->best_U, sl_out->best_V, sl_out->best_W
                    );
                }

                uint32_t seb = s_lds[wm + 20u];
                uint32_t gain = (sp->schoolbook_rank > seb) ? (sp->schoolbook_rank - seb) : 0u;
                uint32_t wr_flag = (seb < sp->world_record_z) ? 1u : 0u;
                w_ma = (((uint64_t)wr_flag) << 40) | (((uint64_t)gain) << 16) | ((uint64_t)sm << 8) | (uint64_t)(255u - seb);
                w_mb = ((uint64_t)wr_flag << 32) | (uint64_t)gain;
                w_xlo = bsl ^ ((uint64_t)r << 48) ^ ((uint64_t)ep_step << 32);
                w_xhi = sm64_mix(rng ^ widx_out ^ bsh);
            }
        }
    }

    reduce_block_warps(warp_id, lane, s_lds, w_evals, w_hits, w_xlo, w_xhi, w_ma, w_mb, w_err, stats);
}
